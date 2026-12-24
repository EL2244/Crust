from planemap import *
W=540; RR=45; xs={3:131,2:241,1:351,0:461}; YR=dict(state=186,l1=318,F=441,l2=584,new=758); H_=836
s=SVG(W,H_,'Five rows of discs, one column per lane (e, σ, w, t). Each disc is the slope plane, whose points are curves with a point ±P; lines show where the value in the lane is zero, gray where it is positive. The zero set of a product is the union of those of its factors. The three subtractions give a new conic, cubic and quartic, marked 8, 10 and 12, the order of P there. The last row is the state of 2P.')
COL=dict(eta=C['eta'],e=C['e'],s=C['sigma'],w=C['w'],t=C['t'],e2=C['e'],G=C['sigma'],u=C['w'],t2=C['t'],F=P['ink'],H=P['ink'],tp=C['t'],sp=C['sigma'],wp=C['w'],ep=C['e'],etap=C['eta'])
# program, in registers; wires and zero multiplicities are derived from it
PROG=[('e2','*','e','e'),('G','*','s','e'),('u','*','w','w'),('t2','*','t','t'),('F','-','G','u'),
      ('sp','*','e2','G'),('etap','*','eta','F'),('tp','*','F','F'),('H','*','t2','F'),('wp','-','H','sp'),('ep','-','wp','tp')]
assert check(PROG,dict(sp=lambda v:v['s']*v['e']**3,wp=lambda v:v['t']**2*(v['s']*v['e']-v['w']**2)-v['s']*v['e']**3,tp=lambda v:(v['s']*v['e']-v['w']**2)**2,
   ep=lambda v:(v['t']**2-(v['s']*v['e']-v['w']**2))*(v['s']*v['e']-v['w']**2)-v['s']*v['e']**3, etap=lambda v:v['eta']*(v['s']*v['e']-v['w']**2)),['w','t','e','s','eta'])
DIV=dict(e={'e':1},s={'rim':1},w={'w':1},t={'t':1},eta={})            # zero divisor of each register value
DEG=dict(e=1,s=1,w=1,t=1); CURVEDEG=dict(e=1,w=1,t=1,rim=1,F=2,c10=3,c12=4)
NEW=dict(F={'F':1},wp={'w':1,'c10':1},ep={'c12':1})
for o,op,a,b in PROG:
    if op=='*': DIV[o]={k:DIV[a].get(k,0)+DIV[b].get(k,0) for k in {**DIV[a],**DIV[b]}}; 
    else: DIV[o]=NEW[o]
    if a!='eta' and b!='eta':
        DEG[o]=DEG[a]+DEG[b] if op=='*' else DEG[a]; 
        if op=='-': assert DEG[a]==DEG[b]
        assert sum(CURVEDEG[k]*m for k,m in DIV[o].items())==DEG[o],o
claims.append('strokes times degree of their curve add up to the degree in the gutter, in every disc; divisors of products derived from the program')
LINECOL=dict(eta=C['eta'],e=C['e'],rim=C['sigma'],w=C['w'],t=C['t'],F=P['ink'],c10=C['w'],c12=C['e'])
# zero curves in disc coordinates
def seg(deg): a=r3(deg); return [[(-np.cos(a)*1.05,-np.sin(a)*1.05),(np.cos(a)*1.05,np.sin(a)*1.05)]]
def split(pts,maxd=.25):
    out=[];cur=[pts[0]]
    for p in pts[1:]:
        if np.hypot(p[0]-cur[-1][0],p[1]-cur[-1][1])>maxd: out.append(cur);cur=[p]
        else: cur.append(p)
    out.append(cur); return [thin(q) for q in out if len(q)>2]
def thin(q,d=.012):
    o=[q[0]]
    for p in q[1:-1]:
        if np.hypot(p[0]-o[-1][0],p[1]-o[-1][1])>d: o.append(p)
    return o+[q[-1]]
mm=np.tan(np.linspace(-np.pi/2+1e-6,np.pi/2-1e-6,40001))
def crv(f):
    X,Y=disc(*f); return split(list(zip(X,Y)))
def p12c():
    th=np.linspace(1e-5,np.pi/2-1e-5,9001); out=[]
    tt=3+4*np.tan(th)**2; k=np.sqrt((tt-3)*(tt+1)); lo=[p12(tt,-1,k),p12(tt,1,k)]
    ta=-1-4*np.tan(th)**2; ka=np.sqrt((ta-3)*(ta+1)); lo2=[p12(ta,-1,ka),p12(ta,1,ka)]
    for a,b in (lo,lo2):
        A=list(zip(*disc(*a)));B=list(zip(*disc(*b))); out+=split(A[::-1]+B)
    return out
ZL=dict(w=seg(0),t=seg(60),e=seg(120),F=crv(pF(mm)),c10=crv(p10(mm)),c12=p12c())
# check the lines' directions and that every drawn point is a zero
for k in ('w','t','e'):
    for q in ZL[k]:
        X,Y=(np.array(v)*.9/1.05 for v in zip(*q)); assert abs(V(*inv(X,Y))[k]).max()<1e-12
for k,kk in (('F','F'),('c10','c10'),('c12','ep')):
    for q in ZL[k]:
        X,Y=map(np.array,zip(*q)); n=X*X+Y*Y; assert abs(V(*inv(X,Y))[kk]).max()<1e-6*(1 if kk!='x' else 1),(k,abs(V(*inv(X,Y))[kk]).max())
TINT='#e3e8ed'; FULL=('s','e2','u','t2','tp')
s.add('<defs><clipPath id="c2"><circle cx="0" cy="0" r="%.2f"/></clipPath><clipPath id="c"><circle cx="0" cy="0" r="%.2f"/></clipPath><clipPath id="cc"><circle cx="0" cy="0" r="%.2f"/></clipPath></defs>'%(RR+2.8,RR+.4,RR+.95))
def pd(p,close=False): return " ".join(('M' if i==0 else 'L')+f'{RR*x:.2f},{-RR*y:.2f}' for i,(x,y) in enumerate(p))+('Z' if close else '')
LW,GAP=1.8,1.9
def strokes(d,col,m):
    o='';w=m*LW+(m-1)*GAP
    while m>0:
        o+=f'<path d="{d}" fill="none" stroke="{col}" stroke-width="{w:.2f}" stroke-linejoin="round"/>'
        if m>1: o+=f'<path d="{d}" fill="none" stroke="white" stroke-width="{w-2*LW:.2f}" stroke-linejoin="round"/>'
        m-=2; w-=2*(LW+GAP)
    return o
EX=(6,-2,5); px,py=map(float,disc(*EX)); qx,qy=map(float,disc(*[float(z) for z in ring(*EX,0)]))
# the same fact in two maps: the new lane at the dot has the sign of the old lane at the ring
z1=V(*[float(v) for v in EX]); rg=[float(v) for v in ring(*EX,0)]; z2=V(*rg)
assert rg[0]>0 and all(abs(z1[a]-z2[b])<1e-9 for a,b in (('ep','e'),('sp','s'),('wp','w'),('tp','t')))
claims.append('dot = (6:-2:5), ring = its double; last-row map at the dot = first-row map at the ring')
s.add('<defs><clipPath id="ov"><path d="%s"/></clipPath></defs>'%' '.join(pd(q,True) for q in ZL['F']))
def dbl(Q_,col):   # double curve: true line, second line just inside
    p=' '.join(pd(q,True) for q in Q_); return f'<g clip-path="url(#ov)"><path d="{p}" fill="none" stroke="{col}" stroke-width="{2*(LW*1.5+GAP):.2f}"/><path d="{p}" fill="none" stroke="white" stroke-width="{2*(LW*.5+GAP):.2f}"/></g><g clip-path="url(#cc)"><path d="{p}" fill="none" stroke="{col}" stroke-width="{LW}"/></g>'
def mapdisc(k,cx,cy,dot=True,ringd=False):
    o=f'<g transform="translate({cx},{cy})"><g clip-path="url(#c)">'
    if k in FULL: assert all((V(*inv(np.random.uniform(-.7,.7,200),np.random.uniform(-.7,.7,200)))[k]>=0)); o+=f'<circle r="{RR}" fill="{TINT}"/>'
    elif k!='etap':
        (P_,)=terrain(k,n=700,levels=(0,)); o+=f'<path d="{" ".join(pd(thin([tuple(v) for v in q],.006),True) for q in P_)}" fill="{TINT}" fill-rule="evenodd"/>'
    o+='</g>'; d=DIV[k]; CV=('F','c10','c12')
    def dr(sel): return ''.join(dbl(ZL[c_],LINECOL[c_]) if c_ in CV and d[c_]==2 else '<g clip-path="url(#%s)">'%('c' if c_ not in CV else 'cc' if d[c_]==1 else 'c2')+strokes(' '.join(pd(q) for q in ZL[c_]),LINECOL[c_],d[c_])+'</g>' for c_ in sorted((c_ for c_ in d if c_!='rim' and (c_ in CV)==sel),key=lambda c_:-d[c_]))
    o+=dr(False)
    if 'rim' in d: o+=f'<circle r="{RR}" fill="none" stroke="{C["sigma"]}" stroke-width="1.9"/>'
    elif k=='etap': o+=f'<circle r="{RR}" fill="none" stroke="{P["outline"]}" stroke-width="1.3" stroke-dasharray="3 3.4"/>'
    else: o+=f'<circle r="{RR}" fill="none" stroke="{P["outline"]}" stroke-width="1"/>'
    o+=dr(True)
    o+='</g>'; s.add(o)
    if dot and k!='etap': s.dot(cx+RR*px,cy-RR*py,r=2.7,ring=1.1)
    if ringd: s.circle(cx+RR*qx,cy-RR*qy,2.3,fill='white',stroke=P['ink'],sw=1.3)
POS={}
for l,k in zip((3,2,1,0),('e','s','w','t')): POS[k]=(xs[l],YR['state'])
for l,k in zip((3,2,1,0),('e2','G','u','t2')): POS[k]=(xs[l],YR['l1'])
POS['F']=((xs[1]+xs[2])/2,YR['F'])
for l,k in zip((3,2,1,0),('sp','etap','tp','H')): POS[k]=(xs[l],YR['l2'])
NP={k:(xs[l],YR['new']) for l,k in zip((3,2,1,0),('ep','sp','wp','tp'))}
D=5
def top(k,i,pos=POS): x,y=pos[k]; return x+(-D,D)[i],y-RR
SEG=[]   # every drawn wire: (x1,y1,x2,y2,colour,sign)
WW=1.3
def minus(x,y,col,r=6.2):
    s.circle(x,y,r,fill='white',stroke=col,sw=1.3); s.line(x-3,y,x+3,y,color=col,w=1.5)
def bez(x1,y1,x2,y2,u,bend=.5):
    h=(y2-y1)*bend; q=[(x1,y1),(x1,y1+h),(x2,y2-h),(x2,y2)]; b=[(1-u)**3,3*u*(1-u)**2,3*u*u*(1-u),u**3]; return tuple(sum(bb*p[j] for bb,p in zip(b,q)) for j in (0,1))
def W_(x1,y1,x2,y2,col,sign='+',bend=.5): SEG.append((x1,y1,x2,y2,col,sign)); s.wire(x1,y1,x2,y2,color=col,w=WW,bend=bend)
# round 1
for o,op,a,b in PROG[:4]:
    for i,v in enumerate((a,b)):
        x,y=POS[v]; tx,ty=top(o,i); own=(x==POS[o][0]); j=i if a==b else (1 if own else 0); W_(x+((-D,D)[j] if own else D),y+RR,POS[o][0]+(-D,D)[j],ty,COL[v])
gx,gy=POS['G']; ux,uy=POS['u']; fx,fy=POS['F']
W_(gx+D,gy+RR,fx-D,fy-RR,COL['G']); W_(ux-D,uy+RR,fx+D,fy-RR,COL['u'],'-')
minus(*bez(ux-D,uy+RR,fx+D,fy-RR,.5),COL['u'])
# round 2
W_(POS['e2'][0]-D,POS['e2'][1]+RR,*top('sp',0),COL['e2'])
W_(gx-D,gy+RR,*top('sp',1),COL['G'])
W_(POS['t2'][0]+D,POS['t2'][1]+RR,*top('H',1),COL['t2'])
for k,i,dx in (('etap',1,-9),('tp',0,-3),('tp',1,3),('H',0,9)): W_(fx+dx,fy+RR,*top(k,i),COL['F'])
ex_,ey_=top('etap',0); SEG.append((ex_,ey_-24,ex_,ey_,COL['etap'],'+')); s.line(ex_,ey_-24,ex_,ey_,color=COL['etap'],w=WW)
s.math(ex_-3,ey_-31,'η',color=COL['etap'],anchor='middle',size=20,bold=True)
# new state: w′ = H − σ′ meets at the dot above w′; e′ = w′ − t′ meets on the e′ disc. Right-angled wires; verticals pass over, horizontals are cut.
yo=YR['l2']+RR; yn=YR['new']-RR; yT,yA,yB=yo+24,yo+45,yo+65; R_=10; DD=11; DF=14; RD=7
X3,X2,X1,X0=(xs[k] for k in (3,2,1,0))
foot=YR['l2']+(RR**2-DF**2)**.5; brow=YR['new']-(RR**2-DD**2)**.5
JOIN=[]
def route(a,b,pts,col,sign='+',r=R_,draw=0):
    """polyline with rounded corners; only horizontal and vertical runs"""
    assert all(p[0]==q[0] or p[1]==q[1] for p,q in zip(pts,pts[1:]))
    JOIN.append((a,b,sign,col,pts))
    if draw: x_,y_=pts[draw]; s.path(f'M{x_-r},{y_} Q{x_},{y_} {x_},{y_+r} V{pts[-1][1]}',color=col,w=WW,cap='butt'); return   # shares the first runs of the wire before it
    d=f'M{pts[0][0]:.2f},{pts[0][1]:.2f}'
    for p,c_,n in zip(pts,pts[1:],pts[2:]):
        u=lambda z:(c_[0]+r*np.sign(z[0]-c_[0]),c_[1]+r*np.sign(z[1]-c_[1])); i,o=u(p),u(n)
        d+=f' L{i[0]:.2f},{i[1]:.2f} Q{c_[0]:.2f},{c_[1]:.2f} {o[0]:.2f},{o[1]:.2f}'
    s.path(d+f' L{pts[-1][0]:.2f},{pts[-1][1]:.2f}',color=col,w=WW,cap='butt')
route('H','wp',[(X0,yo),(X0,yA),(X1,yA)],COL['H'])
route('wp','ep',[(X1,yA),(X1,yB),(X3+DD,yB),(X3+DD,brow)],COL['wp'])
DOTLINE=(X1,yA,X1,yn); s.line(*DOTLINE,color=COL['wp'],w=WW)
route('tp','ep',[(X1-DF,foot),(X1-DF,yT),(X3-DD,yT),(X3-DD,brow)],COL['tp'],'-',r=RD)
CUT=[(X3,yT),(X2,yB),(X1+DF,yA)]
for x,y in CUT: s.line(x-3.3,y,x+3.3,y,color='white',w=WW+2)
route('sp','wp',[(X3,yo),(X3,yA),(X1,yA)],COL['sp'],'-')
route('sp','sp!',[(X3,yo),(X3,yA),(X2,yA),(X2,yn)],COL['sp'],draw=2)
route('tp','tp!',[(X1+DF,foot),(X1+DF,yB),(X0,yB),(X0,yn)],COL['tp'])
# every crossing of two different wires, found from the drawn polylines: square, cut with a gap, clear of corners, dot and minus
segs=[(p,q,col,(a_,b_),r_) for a_,b_,sg,col,pts in JOIN for r_ in [pts] for p,q in zip(pts,pts[1:])]
CR={}
for p,q,col,nm,r1 in segs:
    if p[0]!=q[0]: continue
    for m,n,c2,nm2,r2 in segs:
        if m[1]!=n[1]: continue
        x,y=p[0],m[1]; lo,hi=sorted((m[0],n[0])); ylo,yhi=sorted((p[1],q[1]))
        if lo<x<hi and ylo<y<yhi and col!=c2 and (x,y)!=(X1,yA): CR[(x,y)]=(col,c2,nm,nm2)
CR.pop((X1,yB),None)
assert sorted(CR)==sorted(CUT),CR
corners=[p for *_,pts in JOIN for p in pts[1:-1]]
assert X3-DD+RD<=X3-3.3 and X1+DF-3.3>X1+4+5
claims.append('3 crossings, all square with a gap: '+str(sorted(CR)))
s.circle(X1,yA,4,fill=COL['wp']); minus(X1-26,yA,COL['sp'])
minus(X3-DD,yB+1,COL['tp'])
# ends of the last stage read from the geometry: starts on the rim of the named disc of round 2 (or at the dot), ends on the rim of the named disc of the last row
for a_,b_,sg,col,pts in JOIN:
    def on(p,d,k): return k in d and abs(np.hypot(p[0]-d[k][0],p[1]-d[k][1])-RR)<1e-6
    assert (on(pts[0],POS,a_) and pts[0][1]>POS[a_][1]) or (a_=='wp' and pts[0]==(X1,yA)),a_
    if b_=='wp': assert pts[-1]==DOTLINE[:2] and on(DOTLINE[2:],NP,'wp') and DOTLINE[3]<NP['wp'][1]; continue
    assert on(pts[-1],NP,b_.strip('!')) and pts[-1][1]<NP[b_.strip('!')][1],b_
claims.append('last stage wires checked by geometry')
def src_(x,y):
    for d_ in (POS,NP):
        for k,(a,b) in d_.items():
            if abs(x-a)<=10 and abs(y-(b+RR))<1: return k
    return 'eta'
def dst(x,y):
    for k,(a,b) in POS.items():
        if abs(x-a)<=10 and abs(y-(b-RR))<1: return k
drawn=sorted([(dst(x2,y2),src_(x1,y1),sg) for x1,y1,x2,y2,col,sg in SEG]+[(b,a,sg) for a,b,sg,col,_ in JOIN])
want=sorted([(o,a,'+') for o,op,a,b in PROG]+[(o,b,'-' if op=='-' else '+') for o,op,a,b in PROG]+[('sp!','sp','+'),('tp!','tp','+')])
assert drawn==want,(drawn,want)
for x1,y1,x2,y2,col,sg in SEG: assert col==COL[src_(x1,y1)]
for a,b,sg,col,_ in JOIN: assert col==COL[a]
claims.append('%d wires = operands of the program'%len(drawn))
# discs
for k,(x,y) in POS.items(): mapdisc(k,x,y,ringd=k in 'eswt' and len(k)==1)
for k,(x,y) in NP.items(): mapdisc(k,x,y)
LBL=dict(e='e',s='σ',w='w',t='t',e2='e^2',G='σe',u='w^2',t2='t^2',F='F = {%s|σe} − {%s|w^2}'%(C['sigma'],C['w']),sp='σ′',etap='η′',tp='t′',H='H',wp='w′',ep='e′')
def lab(k,x,y):
    s.math(x+RR*.7071+4,y+RR*.7071+17,LBL[k],color=COL[k],size=20,bold=True)
for k,(x,y) in POS.items():
    if k!='w': lab(k,x,y)
wx,wy=POS['w']; s.math(wx+14,wy+RR+19,'{%s|w} = {%s|e} + {%s|t}'%(C['w'],C['e'],C['t']),size=20,bold=True)
for k,(x,y) in NP.items(): lab(k,x,y)
def digit(x,y,deg,t,col,dr=10,anchor='middle'): s.text(x+(RR+dr)*np.cos(r3(deg)),y-(RR+dr)*np.sin(r3(deg))+5.5,t,size=15.5,bold=True,color=col,anchor=anchor)
digit(*POS['w'],0,'5',C['w']); digit(*POS['e'],120,'6',C['e']); digit(*POS['F'],35,'8',P['ink'])
digit(*NP['wp'],0,'5',C['w']); digit(*NP['wp'],-122,'10',C['w'],dr=13); digit(*NP['ep'],-22,'12',C['e'],dr=13)
digit(*POS['t'],60,'∗',C['t']); sx,sy=POS['s']
digit(sx,sy,60,'∗',C['sigma'])
# gutter
for r,d in (('l1','2'),('F','2'),('l2','4'),('new','4')): s.text(24,YR[r]+6,d,size=15.5,color=P['sub'])
s.text(24,YR['state']+6,'1',size=15.5,color=P['sub']); s.text(24,YR['state']-15,'degree',size=15.5,color=P['sub'])
def cap(y,t): s.text(24,y,t,size=15.5,color=P['faint'],bold=True,caps=True)
cap((YR['state']+YR['l1'])/2+5,'Round 1'); cap(YR['l2']-RR-24,'Round 2'); cap(YR['new']-RR-24,'State'); s.rich(24,YR['new']-RR-4,'of $2P$',size=15.5,color=P['faint'])
s.math(sx+RR*px-8,sy-RR*py+6,'P',size=18,anchor='end'); s.math(sx+RR*qx+8,sy-RR*qy+3,'2P',size=18)
s.title("Zero sets of the lane values\nin a slope-plane doubling","Disc: slope plane (curves with $±P$). Line or colored rim: zero set.\nGray: positive at $σ$ > 0. Bold number: order of $P$; ∗: singular curve.")
if __name__=='__main__':
    s.save('02-map'); print(claims)
