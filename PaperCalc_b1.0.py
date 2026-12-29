"""PaperCalc(取都合計算機) b1.0: finished-product grain selection."""
import tkinter as tk
from tkinter import ttk, simpledialog, messagebox
from pathlib import Path
import json, math, unicodedata

VERSION='b1.0'
PRODUCT_GRAINS=('たて','よこ','どちらでも')
THUMB_RATIO=26/36  # サムネイル描画領域の 高さ/幅
DATA=Path.home()/'.paper_yield_sizes_v2.json'
SETTINGS=Path.home()/'.paper_yield_last_inputs.json'
WEST=[('4/6判',788,1091),('菊判',636,939),('B列本判',765,1085),('A列本判',625,880),('ハトロン判',900,1200),('L判',800,1100),('K判',640,950),('柾判',393,530),('中杉判',303,424),('中杉倍判',424,606)]
JIS=[('A1',594,841),('A2',420,594),('A3',297,420),('A4',210,297),('A5',148,210),('A6',105,148),('B1',728,1030),('B2',515,728),('B3',364,515),('B4',257,364),('B5',182,257),('B6',128,182)]
PRESETS=[('4/6判 廻5切',453,333),('4/6判 廻11切',325,218),('4/6判 A4 11面取',210,297)]
CUTS={'全判':(1,1),'3切':(1,3),'4切':(2,2),'廻5切':(1,5),'角6切':(2,3),'長6切':(3,2),'8切':(2,4),'9切':(3,3),'10切':(2,5),'廻11切':(1,11),'12切':(3,4),'16切':(4,4)}

def read_json(p):
    try:return json.loads(p.read_text(encoding='utf-8'))
    except (OSError,ValueError,TypeError):return {}

def load_papers():
    raw=read_json(DATA)
    for old,new in [('印刷用紙全判','全判'),('JIS規格用紙','JIS規格')]:
        if new not in raw and old in raw:raw[new]=raw[old]
    data={'全判':[list(x) for x in WEST],'ユーザー定義':[],'JIS規格':[list(x) for x in JIS]}
    for key in data:
        if isinstance(raw.get(key),list):
            rows=[]
            for item in raw[key]:
                try:
                    n,w,h=item;w=float(w);h=float(h)
                    if w>0 and h>0:rows.append([str(n),w,h])
                except (ValueError,TypeError):pass
            data[key]=rows
    if not raw.get('_b005_seeded'):
        names={x[0] for x in data['ユーザー定義']}
        data['ユーザー定義']=[list(x) for x in PRESETS if x[0] not in names]+data['ユーザー定義']
    return data

def special_cut(w,h,n,rx,ry):
    """Band-layout approximation for special 5/11 cuts."""
    def fits(a,b):
        for W,H in ((w,h),(h,w)):
            for x,y,u,v in ((a,b,b,a),(b,a,a,b)):
                for r in range(min(n,int(H/y))+1):
                    rest=H-r*y
                    if rest>=-1e-8 and r*int((W+1e-8)//x)+int((rest+1e-8)//v)*int((W+1e-8)//u)>=n:return True
        return False
    lo=0.;hi=math.sqrt(w*h/(n*rx*ry))*1.00001
    for _ in range(45):
        mid=(lo+hi)/2
        if fits(rx*mid,ry*mid):lo=mid
        else:hi=mid
    return max(1,int(rx*lo+1e-7)),max(1,int(ry*lo+1e-7))

def grip_exclusion(margin,grip,mode,trim,bleed):
    """Total excluded length on selected edge, including its tombow margin.
    add: margin+grip; overlap: max(margin,grip)+trim correction;
    ignore: margin only. The result is never smaller than the margin.
    """
    if mode in ('加算する','トンボしろに加算する'):return margin+grip
    if mode in ('加算しない','トンボしろに加算しない'):
        correction=3 if trim=='1本裁' else bleed-3
        return max(margin,max(margin,grip)+correction)
    return margin

def cut_grain(source_grain,sw,sh,special=False):
    """Classify cut-sheet grain without changing the physical fiber axis.
    Original source T is parallel to original long side (Y axis);
    source Y is parallel to original short side (X axis).
    """
    if special:return '混在'
    fiber_long_axis=(source_grain=='縦目')
    if sw==sh:return '判定不能（正方形）'
    cut_long_y=(sh>sw)
    is_t=(fiber_long_axis==cut_long_y)
    return '縦目（T目）' if is_t else '横目（Y目）'

def grain_cases(source_grain,product_grain):
    """Return independent uniform-grain cases, never mixing orientations."""
    sources=('縦目','横目') if source_grain=='指定なし' else (source_grain,)
    products=PRODUCT_GRAINS[:2] if product_grain=='どちらでも' else (product_grain,)
    return [(s,p) for s in sources for p in products]


def product_layout(grain,product_grain,pw,ph,ew,eh):
    """T product: fibers along long edge; Y product: along short edge.
    Source coordinate frame is fixed: T fibers along Y, Y fibers along X.
    """
    fiber_y=(grain=='縦目')
    long_piece_y=(fiber_y==(product_grain=='たて'))
    long,short=max(pw,ph),min(pw,ph)
    rw,rh=(short,long) if long_piece_y else (long,short)
    cols=int((ew+1e-9)//rw);rows=int((eh+1e-9)//rh)
    return rw,rh,cols,rows,cols*rows


def source_side_for_display(side,rotate):
    """When the drawing rotates clockwise, keep the chosen grip on its
    requested DISPLAY edge by choosing the corresponding source edge.
    """
    if not rotate:return side
    return {'上':'左','下':'右','左':'下','右':'上'}[side]

class App:
    def __init__(self,root):
        self.root=root;root.title('PaperCalc(取都合計算機) '+VERSION)
        root.geometry('+100+0');root.resizable(False,False)  # 大きさは中身に合わせて自動
        self.papers=load_papers();self.active=('全判',0);self.lists={};self.calculated=False
        self.vars={
            'cut':tk.StringVar(value='全判'),'grain':tk.StringVar(value='指定なし'),
            'product_grain':tk.StringVar(value='どちらでも'),
            'trim':tk.StringVar(value='2本裁'),'fw':tk.StringVar(value='210'),
            'fh':tk.StringVar(value='297'),'bleed':tk.StringVar(value='3'),
            'use_margin':tk.BooleanVar(value=False),
            'top':tk.StringVar(value='9'),'bottom':tk.StringVar(value='9'),
            'left':tk.StringVar(value='9'),'right':tk.StringVar(value='9'),
            'grip':tk.StringVar(value='12'),'side':tk.StringVar(value='下'),
            'grip_mode':tk.StringVar(value='計算しない')}
        self.restore()
        root.grid_columnconfigure(0,weight=1)
        top=ttk.Frame(root,padding=(5,3));top.grid(row=0,column=0,sticky='ew')
        for c,(key,width) in enumerate([('全判',28),('ユーザー定義',31),('JIS規格',13)]):
            group=ttk.LabelFrame(top,text=key+'(mm)',padding=2)
            group.grid(row=0,column=c,sticky='nw',padx=2)
            holder=ttk.Frame(group);holder.pack()
            lb=tk.Listbox(holder,width=width,height=10,font=('Yu Gothic UI',12),exportselection=False,selectbackground='#397cae')
            lb.pack(side='left')
            scroll=ttk.Scrollbar(holder,command=lb.yview);scroll.pack(side='left',fill='y')
            lb.configure(yscrollcommand=scroll.set)
            lb.bind('<<ListboxSelect>>',lambda event,k=key:self.select(k))
            self.lists[key]=lb
        root.update_idletasks()
        self.base_width=top.winfo_reqwidth()
        root.grid_columnconfigure(0,minsize=self.base_width)
        actions=ttk.Frame(root,padding=(4,2));actions.grid(row=1,column=0,sticky='ew')
        for text,fn in [('追加',self.add),('編集',self.edit),('削除',self.delete),('↑',lambda:self.move(-1)),('↓',lambda:self.move(1)),('保存',self.save_papers)]:
            ttk.Button(actions,text=text,command=fn,width=6).pack(side='left',fill='x',expand=True,padx=3)
        controls=ttk.LabelFrame(root,text='計算条件(mm)',padding=9);controls.grid(row=2,column=0,sticky='ew',padx=7,pady=3)
        # Three fixed-width control groups. Third line has its own compact subrows.
        for c in range(3):controls.grid_columnconfigure(c,weight=1,uniform='c')
        for c,(label,key,opts) in enumerate([('切り方','cut',list(CUTS)),('原紙 紙目','grain',['縦目','横目','指定なし']),('仕上裁','trim',['1本裁','2本裁'])]):
            cell=ttk.Frame(controls);cell.grid(row=0,column=c,sticky='w',pady=4)
            ttk.Label(cell,text=label).pack(side='left')
            cb=ttk.Combobox(cell,textvariable=self.vars[key],values=opts,state='readonly',width=12,font=('Yu Gothic UI',11))
            cb.pack(side='left',padx=3)
            if key=='cut':self.cutbox=cb
        for c,(label,key) in enumerate([('仕上幅(W)','fw'),('仕上高(H)','fh'),('塗足','bleed')]):
            cell=ttk.Frame(controls);cell.grid(row=1,column=c,sticky='w',pady=4)
            ttk.Label(cell,text=label).pack(side='left')
            ttk.Entry(cell,textvariable=self.vars[key],width=12,font=('Yu Gothic UI',11)).pack(side='left',padx=3)
        productrow=ttk.Frame(controls);productrow.grid(row=2,column=0,columnspan=3,sticky='w',pady=3)
        ttk.Label(productrow,text='製品 紙目').pack(side='left',padx=(0,10))
        for choice in PRODUCT_GRAINS:
            ttk.Radiobutton(productrow,text=choice,value=choice,variable=self.vars['product_grain']).pack(side='left',padx=(0,12))
        third=ttk.Frame(controls);third.grid(row=3,column=0,columnspan=3,sticky='w',pady=3)
        ttk.Checkbutton(third,text='トンボしろ',variable=self.vars['use_margin']).pack(side='left')
        for label,key in [('上','top'),('下','bottom'),('左','left'),('右','right')]:
            ttk.Label(third,text=label).pack(side='left')
            ttk.Entry(third,textvariable=self.vars[key],width=7).pack(side='left',padx=(1,7))
        griprow=ttk.Frame(controls);griprow.grid(row=4,column=0,columnspan=2,sticky='w',pady=2)
        ttk.Label(griprow,text='咥え寸法').pack(side='left')
        ttk.Entry(griprow,textvariable=self.vars['grip'],width=9).pack(side='left',padx=5)
        ttk.Label(griprow,text='位置').pack(side='left')
        ttk.Combobox(griprow,textvariable=self.vars['side'],values=['上','下','左','右'],state='readonly',width=5).pack(side='left',padx=5)
        ttk.Label(griprow,text='計算方法').pack(side='left')
        ttk.Combobox(griprow,textvariable=self.vars['grip_mode'],values=['トンボしろに加算しない','トンボしろに加算する','計算しない'],state='readonly',width=23).pack(side='left',padx=5)
        ttk.Button(controls,text='取都合を計算',style='Calc.TButton',command=self.calculate).grid(row=4,column=2,sticky='e',padx=(8,2),pady=2,ipadx=8,ipady=3)
        self.info=ttk.Label(root,text='',style='Paper.TLabel',padding=9,justify='left',wraplength=self.base_width-34)
        self.info.grid(row=3,column=0,sticky='ew',padx=7,pady=3)
        self.panels=ttk.Frame(root,height=1);self.panels.grid(row=4,column=0,sticky='ew',padx=7,pady=0)
        self.show_empty_panels()
        self.legend=ttk.Label(root,text='面付け：水色  /  トンボしろ：白（境界は破線）  /  咥え：オレンジ  /  紙目：青矢印',padding=4)
        self.legend.grid(row=5,column=0,sticky='ew')
        self.vars['trim'].trace_add('write',self.trim_changed)
        for key in ('grain','product_grain'):
            self.vars[key].trace_add('write',self.grain_changed)
        for var in self.vars.values():var.trace_add('write',lambda *_:self.save_settings())
        root.protocol('WM_DELETE_WINDOW',self.close)
        self.refresh();key,i=self.active;self.save_papers()
        if self.chosen():self.lists[key].selection_set(i);self.lists[key].see(i)
        # JIS and custom sheets start with full-sheet cutting, but remain editable.
        if key in ('ユーザー定義','JIS規格'):
            self.vars['cut'].set('全判')
        self.cutbox.configure(state='readonly')

    def current_grain_cases(self):
        return grain_cases(self.vars['grain'].get(),self.vars['product_grain'].get())

    def prepare_panels(self,cases):
        for child in self.panels.winfo_children():child.destroy()
        count=len(cases)
        # Four thumbnails in one row, without increasing the window width.
        # Keep the original two-panel width for one or two results.
        columns=max(2,count)
        self.panel_width=(self.base_width-14)//columns
        for col in range(4):
            self.panels.grid_columnconfigure(col,minsize=0,weight=0,uniform='')
        for col in range(columns):
            self.panels.grid_columnconfigure(col,minsize=self.panel_width,weight=1,uniform='thumb')

    def make_panel(self,col,grain,product_grain):
        panel=ttk.LabelFrame(self.panels,text=f'原紙：{grain}（{"T" if grain=="縦目" else "Y"}目）',padding=4)
        panel.grid(row=0,column=col,sticky='nsew',padx=2)
        return panel

    def show_empty_panels(self):
        """Keep the thumbnail area visible without calculating results."""
        cases=self.current_grain_cases()
        self.prepare_panels(cases)
        cw=self.panel_width-16;ch=round(cw*THUMB_RATIO)
        for col,(grain,product_grain) in enumerate(cases):
            panel=self.make_panel(col,grain,product_grain)
            ttk.Label(panel,text=f'仕上がり：{product_grain}').pack()
            canvas=tk.Canvas(panel,width=cw,height=ch,bg='white',highlightthickness=0)
            canvas.pack(pady=1)

    def grain_changed(self,*_):
        if self.calculated:self.calculate()
        else:self.show_empty_panels()

    def trim_changed(self,*_):
        self.vars['bleed'].set('0' if self.vars['trim'].get()=='1本裁' else '3')
    def restore(self):
        saved=read_json(SETTINGS)
        for key,var in self.vars.items():
            if key in saved:
                try:var.set(saved[key])
                except tk.TclError:pass
        a=saved.get('_active')
        if isinstance(a,list) and len(a)==2 and a[0] in self.papers and isinstance(a[1],int) and 0<=a[1]<len(self.papers[a[0]]):self.active=tuple(a)
        if self.vars['cut'].get() in ('回5切','回11切'):self.vars['cut'].set(self.vars['cut'].get().replace('回','廻'))
        if self.vars['cut'].get() not in CUTS:self.vars['cut'].set('全判')
        modes={'加算しない':'トンボしろに加算しない','加算する':'トンボしろに加算する'}
        if self.vars['grip_mode'].get() in modes:self.vars['grip_mode'].set(modes[self.vars['grip_mode'].get()])
        if 'grip_mode' not in saved:
            self.vars['grip_mode'].set('トンボしろに加算する' if saved.get('add_grip') else '計算しない')
        if self.vars['side'].get() not in ('上','下','左','右'):self.vars['side'].set('下')
        if self.vars['product_grain'].get() not in PRODUCT_GRAINS:self.vars['product_grain'].set('どちらでも')
        if self.vars['grain'].get() not in ('縦目','横目','指定なし'):self.vars['grain'].set('指定なし')
    def save_settings(self):
        try:SETTINGS.write_text(json.dumps({**{k:v.get() for k,v in self.vars.items()},'_active':list(self.active)},ensure_ascii=False,indent=2),encoding='utf-8')
        except OSError:pass
    def save_papers(self):
        try:DATA.write_text(json.dumps({**self.papers,'_b005_seeded':True},ensure_ascii=False,indent=2),encoding='utf-8')
        except OSError as e:messagebox.showerror('保存失敗',str(e))
    def close(self):self.save_settings();self.root.destroy()
    def refresh(self):
        for key,items in self.papers.items():
            lb=self.lists[key];lb.delete(0,'end')
            for name,w,h in items:lb.insert('end',f'{name} {w:g} × {h:g}')
    def select(self,key):
        chosen=self.lists[key].curselection()
        if not chosen:return
        self.active=(key,chosen[0])
        for k,lb in self.lists.items():
            if k!=key:lb.selection_clear(0,'end')
        if key in ('ユーザー定義','JIS規格'):
            self.vars['cut'].set('全判')
        self.cutbox.configure(state='readonly')
        self.save_settings()
        if self.calculated:self.calculate()
    def chosen(self):
        key,i=self.active
        return (key,i) if 0<=i<len(self.papers[key]) else None
    @staticmethod
    def normalize_name(name):
        return unicodedata.normalize('NFKC',name.strip()).casefold()

    def paper_dialog(self,destination,editing=None):
        """Single modal editor: failed validation or a declined confirmation
        keeps the entered name and dimensions in the same open dialog.
        """
        original=self.papers[editing[0]][editing[1]] if editing else None
        dlg=tk.Toplevel(self.root)
        dlg.title('用紙の編集' if editing else '用紙の追加')
        dlg.transient(self.root);dlg.resizable(False,False)
        body=ttk.Frame(dlg,padding=14);body.pack()
        fields=[]
        for row,(label,initial) in enumerate([
            ('用紙名',original[0] if original else ''),
            ('幅 (mm)',f'{original[1]:g}' if original else '500'),
            ('高さ (mm)',f'{original[2]:g}' if original else '700')]):
            ttk.Label(body,text=label).grid(row=row,column=0,sticky='e',padx=7,pady=7)
            entry=ttk.Entry(body,width=30)
            entry.insert(0,initial);entry.grid(row=row,column=1,pady=7)
            fields.append(entry)
        status=ttk.Label(body,text='',foreground='#a33')
        status.grid(row=3,column=0,columnspan=2,sticky='w')
        def submit():
            name=fields[0].get().strip()
            try:
                w=float(fields[1].get());h=float(fields[2].get())
                if not name or not math.isfinite(w) or not math.isfinite(h) or min(w,h)<=0:raise ValueError()
            except ValueError:
                status.configure(text='名称と0より大きい有限の寸法を入力してください。');return
            current=editing
            existing=[]
            for category,items in self.papers.items():
                for index,item in enumerate(items):
                    if current==(category,index):continue
                    existing.append((category,index,item))
            normalized=self.normalize_name(name)
            duplicate=next(((k,i,item) for k,i,item in existing if self.normalize_name(item[0])==normalized),None)
            if duplicate:
                k,i,old=duplicate
                if not messagebox.askyesno('用紙名の重複',
                    f'同じ名称の用紙が登録されています。\n登録済み：{old[0]} {old[1]:g}×{old[2]:g}mm\n'
                    f'新しい寸法：{name} {w:g}×{h:g}mm\n既存の用紙を上書きしますか？',parent=dlg):return
                # Keep the existing entry's category and order. If editing another
                # entry, remove the edited source to avoid duplicate names.
                if current:
                    ck,ci=current
                    self.papers[ck].pop(ci)
                    if ck==k and ci<i:i-=1
                self.papers[k][i]=[name,w,h]
                self.choose(k,i);self.save_papers();dlg.destroy();return
            # Size checks apply to all categories, ignoring the edited item.
            target=tuple(sorted((w,h)))
            size_match=next(((k,i,item) for k,i,item in existing
                             if tuple(sorted((item[1],item[2])))==target),None)
            if size_match:
                k,i,old=size_match
                if not messagebox.askyesno('サイズの重複',
                    f'同じサイズの用紙が登録されています。\n登録済み：{old[0]} {old[1]:g}×{old[2]:g}mm\n'
                    '同じサイズですが、登録しますか？',parent=dlg):return
            if current:
                k,i=current;self.papers[k][i]=[name,w,h]
            else:
                k=destination;self.papers[k].append([name,w,h]);i=len(self.papers[k])-1
            self.choose(k,i);self.save_papers();dlg.destroy()
        buttons=ttk.Frame(body);buttons.grid(row=4,column=0,columnspan=2,pady=8)
        ttk.Button(buttons,text='登録',command=submit).pack(side='left',padx=8)
        ttk.Button(buttons,text='キャンセル',command=dlg.destroy).pack(side='left',padx=8)
        dlg.bind('<Return>',lambda event:submit())
        dlg.grab_set();fields[0].focus_set()
        self.root.wait_window(dlg)

    def choose(self,key,i):
        self.refresh();self.lists[key].selection_set(i);self.lists[key].see(i);self.select(key)
    def add(self):
        dest=simpledialog.askstring('追加先','1: ユーザー定義（標準）\n2: 全判\n3: JIS規格',initialvalue='1',parent=self.root)
        if dest is None:return
        key={'1':'ユーザー定義','2':'全判','3':'JIS規格'}.get(dest.strip())
        if key is None:messagebox.showerror('入力エラー','1～3を指定してください');return
        self.paper_dialog(key)
    def edit(self):
        selected=self.chosen()
        if selected:self.paper_dialog(selected[0],editing=selected)
    def delete(self):
        selected=self.chosen()
        if selected and messagebox.askyesno('確認','選択した用紙を削除しますか？'):
            key,i=selected;self.papers[key].pop(i);self.refresh();self.save_papers();self.info.configure(text='用紙を選択してください')
    def move(self,d):
        selected=self.chosen()
        if not selected:return
        key,i=selected;items=self.papers[key]
        if 0<=i+d<len(items):items[i],items[i+d]=items[i+d],items[i];self.choose(key,i+d);self.save_papers()

    def calculate(self):
        self.calculated=True
        try:
            v=self.vars;fw=float(v['fw'].get());fh=float(v['fh'].get());bleed=float(v['bleed'].get());grip=float(v['grip'].get())
            margins=[float(v[k].get()) for k in ('top','bottom','left','right')]
            if not all(math.isfinite(n) for n in (fw,fh,bleed,grip,*margins)) or min(fw,fh)<=0 or bleed<0 or grip<0 or min(margins)<0:raise ValueError()
            key,index=self.active;name,w,h=self.papers[key][index]
        except (ValueError,IndexError,KeyError):
            self.info.configure(text='数値を確認してください。寸法は正、余白は0以上で指定してください。');self.show_empty_panels();return
        cut=v['cut'].get()
        if cut not in CUTS:cut='全判'
        nx,ny=CUTS[cut];short,long=sorted((w,h))
        if cut=='廻5切':sw,sh=special_cut(short,long,5,453,333)
        elif cut=='廻11切':sw,sh=special_cut(short,long,11,220,312)
        else:sw,sh=math.floor(short/nx),math.floor(long/ny)
        actual=margins if v['use_margin'].get() else [0.,0.,0.,0.]
        t,b,l,r=actual
        side=v['side'].get();mode=v['grip_mode'].get()
        # b0.12 displays portrait sheets rotated clockwise.
        calc_side=source_side_for_display(side,sh>sw)
        original={'上':t,'下':b,'左':l,'右':r}[calc_side]
        total=grip_exclusion(original,grip,mode,v['trim'].get(),bleed)
        extras=max(0,total-original)
        if calc_side=='上':t+=extras
        elif calc_side=='下':b+=extras
        elif calc_side=='左':l+=extras
        else:r+=extras
        x0,y0,x1,y1=l,t,sw-r,sh-b
        ew=x1-x0;eh=y1-y0
        if ew<=0 or eh<=0:
            self.info.configure(text='エラー：余白・咥え寸法が断裁後寸法以上です。')
            for child in self.panels.winfo_children():child.destroy()
            return
        pw=fw+(2*bleed if v['trim'].get()=='2本裁' else 0)
        ph=fh+(2*bleed if v['trim'].get()=='2本裁' else 0)
        self.info.configure(text=f'紙サイズ表示 | {name} {w:g}×{h:g} | {cut} ({nx}×{ny}) | 断裁後 {sw}×{sh}\n'
                                 f'トンボ 上{actual[0]:g} 下{actual[1]:g} 左{actual[2]:g} 右{actual[3]:g} | 咥え {mode} {side}{grip:g}\n'
                                 f'有効寸法 {ew:g}×{eh:g} mm | 仕上げ寸法 {fw:g}×{fh:g} mm | 面付け使用寸法 {pw:g}×{ph:g} mm')
        if fw==fh:
            self.info.configure(text=self.info.cget('text')+'\n※ 正方形の仕上げは長辺・短辺が同じため、たて／よこの判定はできません。')
        grain_pairs=self.current_grain_cases()
        self.prepare_panels(grain_pairs)
        compact=len(grain_pairs)>2
        for col,(grain,product_grain) in enumerate(grain_pairs):
            rw,rh,cols,rows,count=product_layout(grain,product_grain,pw,ph,ew,eh)
            panel=self.make_panel(col,grain,product_grain)
            result_grain=cut_grain(grain,sw,sh,'廻' in cut)
            ttk.Label(panel,text=f'断裁後：{result_grain}',foreground='#17446b',font=('Yu Gothic UI',10 if compact else 14)).pack()
            product_label=product_grain+'（'+('T目' if product_grain=='たて' else 'Y目')+'）'
            if fw==fh:product_label=product_grain+'（正方形）'
            ttk.Label(panel,text=f'仕上がり：{product_label}',foreground='#17446b',font=('Yu Gothic UI',10 if compact else 12,'bold')).pack()
            ttk.Label(panel,text=f'{count} 面',foreground='#155e9a',font=('Yu Gothic UI',16 if compact else 18,'bold')).pack()
            conversion_label='全判換算（参考）' if '廻' in cut else '全判換算'
            ttk.Label(panel,text=f'{conversion_label} {count*nx*ny} 面',font=('Yu Gothic UI',10 if compact else 11)).pack()
            cw=self.panel_width-16;ch=round(cw*THUMB_RATIO)
            canvas=tk.Canvas(panel,width=cw,height=ch,bg='white',highlightthickness=0)
            canvas.pack(pady=1)
            rotate=sh>sw
            display_w,display_h=(sh,sw) if rotate else (sw,sh)
            pad=18
            scale=max(0.01,min((cw-2*pad)/display_w,(ch-2*pad)/display_h))
            ox=(cw-display_w*scale)/2;oy=(ch-display_h*scale)/2
            def point(x,y):
                X,Y=(sh-y,x) if rotate else (x,y)
                return ox+X*scale,oy+Y*scale
            def rect(xa,ya,xb,yb,fill,outline=''):
                p1=point(xa,ya);p2=point(xb,yb)
                canvas.create_rectangle(min(p1[0],p2[0]),min(p1[1],p2[1]),
                                        max(p1[0],p2[0]),max(p1[1],p2[1]),fill=fill,outline=outline)
            def line(xa,ya,xb,yb,**kw):
                canvas.create_line(*point(xa,ya),*point(xb,yb),**kw)
            rect(0,0,sw,sh,'white','#222222')
            if mode!='計算しない' and grip>0:
                gw=min(grip,sh if side in ('上','下') else sw)
                band={'上':(0,0,sw,gw),'下':(0,sh-gw,sw,sh),
                      '左':(0,0,gw,sh),'右':(sw-gw,0,sw,sh)}[calc_side]
                rect(*band,'#E69F00')
            px=x0+(ew-cols*rw)/2;py=y0+(eh-rows*rh)/2
            for j in range(min(rows,1000)):
                for i in range(min(cols,1000)):
                    if i+j*cols>=3000:break
                    rect(px+i*rw,py+j*rh,px+(i+1)*rw,py+(j+1)*rh,'#56B4E9','#222222')
            inset=dict(zip(('上','下','左','右'),actual))
            if mode in ('加算する','トンボしろに加算する') and inset[calc_side]>0:inset[calc_side]+=grip
            xa,xb=inset['左'],sw-inset['右']
            ya,yb=inset['上'],sh-inset['下']
            for margin,coords in zip(actual,((xa,ya,xb,ya),(xa,yb,xb,yb),
                                             (xa,ya,xa,yb),(xb,ya,xb,yb))):
                if margin>0:line(*coords,fill='#0072B2',dash=(4,3))
            # The grain sign follows the same rotation as the entire paper.
            # Source T follows Y; source Y follows X. Arrow transforms with sheet.
            if grain=='縦目':line(-9,0,-9,sh,fill='#0072B2',width=2,arrow=tk.BOTH)
            else:line(0,sh+9,sw,sh+9,fill='#0072B2',width=2,arrow=tk.BOTH)
            # Draw the physical fiber axis in one representative product too.
            if rows and cols and min(rw,rh)*scale>=12:
                cx=px+rw/2;cy=py+rh/2
                if grain=='縦目':line(cx,cy-rh*.32,cx,cy+rh*.32,fill='#005588',width=1,arrow=tk.BOTH,arrowshape=(4,5,2))
                else:line(cx-rw*.32,cy,cx+rw*.32,cy,fill='#005588',width=1,arrow=tk.BOTH,arrowshape=(4,5,2))
            ttk.Label(panel,text=f'有効寸法 {ew:g}×{eh:g} mm',foreground='#0072B2',font=('Yu Gothic UI',10 if compact else 15,'bold'),wraplength=cw).pack()
            if '廻' in cut:
                ttk.Label(panel,text='⚠ 廻切：紙目混在\n図示した方向での参考値',wraplength=cw).pack()

if __name__=='__main__':
    root=tk.Tk();style=ttk.Style(root)
    if 'clam' in style.theme_names():style.theme_use('clam')
    style.configure('TFrame',background='#eef3f9')
    style.configure('TLabelframe',background='#eef3f9')
    style.configure('TLabelframe.Label',background='#eef3f9',foreground='#17446b',font=('Yu Gothic UI',10,'bold'))
    style.configure('TLabel',background='#eef3f9',foreground='#25364a',font=('Yu Gothic UI',9))
    style.configure('TButton',padding=(5,3),font=('Yu Gothic UI',9))
    style.configure('Calc.TButton',background='#ffddb4',foreground='#603a18',font=('Yu Gothic UI',11,'bold'))
    style.map('Calc.TButton',background=[('active','#ffc68b')])
    style.configure('Paper.TLabel',background='#dcecf9',foreground='#153f65',font=('Yu Gothic UI',11,'bold'))
    App(root);root.mainloop()
