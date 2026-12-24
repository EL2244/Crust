# Two four-lane doublings as vector kernels. The wiring below is evaluated first, then drawn.
from kit import *
import random
K=P['ink']; SUB=P['sub']; G1=P['g1']; OUT=P['outline']
O,T_,E_,W_,H_=C['sigma'],C['t'],C['e'],C['w'],C['eta']
# A kernel: state lanes; sums (name, [(coefficient, source)]); round 1 lanes (factors, result); sums; round 2 lanes.
ED=dict(state=['X','Y','Z','T'],
  sum1=[('X+Y',[(1,'X'),(1,'Y')])],
  r1=[(('X','X'),'S1'),(('Y','Y'),'S2'),(('Z','Z'),'S3'),(('X+Y','X+Y'),'S4')],
  sum2=[('S5',[(1,'S1'),(1,'S2')]),('S6',[(1,'S1'),(-1,'S2')]),('S8',[(1,'S6'),(2,'S3')]),('S9',[(1,'S5'),(-1,'S4')])],
  r2=[(('S8','S9'),'X'),(('S5','S6'),'Y'),(('S6','S8'),'Z'),(('S5','S9'),'T')])
PL=dict(state=['s','eta','t','H'],
  sum1=[('w',[(-1,'s'),(1,'H')]),('e',[(-1,'t'),(1,'w')])],
  r1=[(('e','e'),'e2'),(('s','e'),'G'),(('w','w'),'u'),(('t','t'),'t2')],
  sum2=[('F',[(1,'G'),(-1,'u')])],
  r2=[(('e2','G'),'s'),(('eta','F'),'eta'),(('F','F'),'t'),(('F','t2'),'H')])
def step(k,v,p):
    v=dict(v)
    for part in ('1','2'):
        for n,ts in k['sum'+part]: v[n]=sum(c*v[a] for c,a in ts)%p
        new={o:v[a]*v[b]%p for (a,b),o in k['r'+part]}
        v.update(new)
    assert [o for _,o in k['r2']]==k['state']
    return {n:v[n] for n in k['state']}
p=2**127-1; R=lambda:random.randrange(2,p); inv=lambda a:pow(a,-1,p)
for _ in range(50):
    # -x^2 + y^2 = 1 + d x^2 y^2
    x,y,z=R(),R(),R(); d=(y*y-x*x-1)*inv(x*x*y*y)%p; k=d*x*x*y*y
    x2,y2=2*x*y*inv(1+k)%p,(y*y+x*x)*inv(1-k)%p
    o=step(ED,dict(X=x*z,Y=y*z,Z=z,T=x*y*z),p)
    assert o['X']==x2*o['Z']%p and o['Y']==y2*o['Z']%p and o['T']==x2*y2*o['Z']%p
    # y^2 = x^3 + a x + b
    a=R(); pt=[(R(),R())]; lam=[]
    for i in range(3):
        X,Y=pt[-1]; l=(3*X*X+a)*inv(2*Y)%p; X2=(l*l-2*X)%p; pt.append((X2,(l*(X-X2)-Y)%p)); lam.append(l)
    def true(i): sg=(lam[i]+lam[i+1])%p; return sg,(pt[i][0]-pt[i+1][0])*inv(sg)%p,(pt[i+1][0]-pt[i+2][0])*inv(sg)%p
    (s0,t0,e0),(s1,t1,e1)=true(0),true(1)
    eta=R()
    c=R(); o=step(PL,dict(s=c*s0,eta=eta,t=c*t0,H=c*(s0+t0+e0)),p)
    c1=o['s']*inv(s1)%p
    assert o['t']==c1*t1%p and o['H']==c1*(s1+t1+e1)%p
    assert pow(c1,3,p)*inv(pow(o['eta'],3,p)*o['s'])%p==pow(c,3,p)*inv(pow(eta,3,p)*c*s0)%p   # kappa^3 / (eta^3 sigma) is kept
assert sum(len(PL[q]) for q in('sum1','sum2'))==3 and sum(len(ED[q]) for q in('sum1','sum2'))==5

s=SVG(540,800,"Two doublings drawn as four-lane kernels, Edwards and slope plane, top to bottom: state, additions and subtractions, round 1, additions and subtractions, round 2, new state.")
s.title("Edwards and slope-plane doublings\nas four-lane kernels","Column: lane. A wire that changes column is a move across lanes.\nCircle: addition, or subtraction of the input marked −.")
LW=55; GAP=4; CW=LW-GAP; XL,XR=24,296
Y0=178; RH=30; Y1=352; Y2=688; EH=32        # state, round 1, round 2
LAB={'s':'σ','eta':'η','e2':'e_2','t2':'t_2',**{'S%d'%i:'S_%d'%i for i in range(1,10)}}
COL={'s':O,'eta':H_,'t':T_,'e':E_,'w':W_,'e2':E_,'t2':T_,'G':O,'u':W_,'F':K,'H':K}
lab=lambda n:LAB.get(n,n); col=lambda n:COL.get(n,G1); tcol=lambda n:COL.get(n,K)
cx=lambda x0,i:x0+LW*i+CW/2
def wire(a,b,n,bend=.55,dash=None):
    s.wire(*a,*b,color="white",w=5.5,bend=bend); s.wire(*a,*b,color=col(n),w=1.7,bend=bend,dash=dash)
def cells(x0,y,names,prime=False):
    for i,n in enumerate(names):
        s.rect(x0+LW*i,y,CW,RH,fill="white",stroke=OUT,sw=1)
        s.math(cx(x0,i),y+RH/2+6.5,lab(n)+("′" if prime and n!='H' else ""),size=19,color=tcol(n),anchor="middle",bold=n in COL and col(n)!=K)
def rnd(x0,y,r,prime):
    for i,((a,b),o) in enumerate(r):
        s.rect(x0+LW*i,y,CW,EH,fill=P['g6'],stroke=OUT,sw=1)
        if a==b: s.math(cx(x0,i),y+EH/2+6,("(%s)^2" if '+' in a else "%s^2")%lab(a),size=16 if '+' in a else 18,color=tcol(a),anchor="middle")
        else:
            s.math(cx(x0,i)-13,y+EH/2+6,lab(a),size=17.5,color=tcol(a),anchor="middle"); s.math(cx(x0,i)+13,y+EH/2+6,lab(b),size=17.5,color=tcol(b),anchor="middle")
            s.circle(cx(x0,i)+.5,y+EH/2+1,1.3,fill=K)
    cells(x0,y+EH,[o for _,o in r],prime)
def route(pts,n,dash=None,r=7):
    """vertical and horizontal runs with rounded corners; a slanted step is an S-curve"""
    d="M%.2f,%.2f"%pts[0]
    for i in range(1,len(pts)):
        (x0,y0),(x1,y1)=pts[i-1],pts[i]
        if abs(x0-x1)>.01 and abs(y0-y1)>.01: h=(y1-y0)*.5; d+=" C%.2f,%.2f %.2f,%.2f %.2f,%.2f"%(x0,y0+h,x1,y1-h,x1,y1); continue
        nx=pts[i+1] if i+1<len(pts) else None
        sg=lambda v:(v>.01)-(v<-.01)
        if nx and (sg(nx[0]-x1)==0)!=(sg(x1-x0)==0) and (sg(nx[0]-x1)==0 or sg(nx[1]-y1)==0):
            d+=" L%.2f,%.2f Q%.2f,%.2f %.2f,%.2f"%(x1-r*sg(x1-x0),y1-r*sg(y1-y0),x1,y1,x1+r*sg(nx[0]-x1),y1+r*sg(nx[1]-y1))
        else: d+=" L%.2f,%.2f"%(x1,y1)
    return d,col(n),dash
def stage(x0,src,ytop,sums,pos,r,ybot,via={},late={},mark={},name={},dots=()):
    """wires from the cells src (bottom edge ytop) through the sums at pos into the factors of round r (top edge ybot)"""
    at={n:(cx(x0,i),ytop) for i,n in enumerate(src)}; at.update(late)
    for n,_ in sums: at[n]=pos[n]
    todo=[]
    for n,ts in sums:
        for c,a in ts: todo.append((at[a],at[n],a,n))
    for i,((a,b),o) in enumerate(r):
        if a==b: todo.append((at[a],(cx(x0,i),ybot),a,o))
        else: todo+= [(at[a],(cx(x0,i)-13,ybot),a,o),(at[b],(cx(x0,i)+13,ybot),b,o)]
    assert set(via)<={(a,n) for _,_,a,n in todo}
    paths={}
    for A,B,a,n in todo: paths.setdefault(a,[]).append(route([A]+via.get((a,n),[])+[B],a,"4 3" if a in late else None))
    for a,ps in paths.items():                                      # all wires of one value together, so that only strangers are cut at a crossing
        for d,c_,da in ps: s.path(d,color="white",w=6,cap="butt")
        for d,c_,da in ps: s.path(d,color=c_,w=1.7,dash=da)
    for a,X,Y in dots: s.circle(X,Y,2.8,fill=col(a))
    for n,ts in sums:
        X,Y=at[n]; s.circle(X,Y,9.5,fill="white",stroke=col(n),sw=1.7); s.line(X-4.5,Y,X+4.5,Y,color=col(n),w=1.7)
        if all(c>0 for c,_ in ts): s.line(X,Y-4.5,X,Y+4.5,color=col(n),w=1.7)
        for c,a in ts:
            if c!=1: dx,dy=mark[(n,a)]; s.math(X+dx,Y+dy,"−" if c==-1 else "×2",size=17,color=col(a),anchor="middle",bold=True)
        if n in name: dx,dy,an=name[n]; s.math(X+dx,Y+dy,lab(n),size=18,color=tcol(n),anchor=an,bold=n in COL and col(n)!=K)
s.text(XL,140,"Edwards",size=16,bold=True); s.text(XL,161,"as in curve25519-dalek",size=15.5,color=SUB)
s.text(XR,140,"slope plane",size=16,bold=True); s.text(XR,161,"as in the backend ifma",size=15.5,color=SUB)
yb0,yb1=Y0+RH,Y1+EH+RH; L=lambda i:cx(XL,i); Rr=lambda i:cx(XR,i)
# Edwards
stage(XL,ED['state'],yb0,ED['sum1'],{'X+Y':(L(.5),256)},ED['r1'],Y1,via={('X+Y','S4'):[(L(.5),304),(L(3),304)]})
YM=550; mid=[n for n,_ in ED['sum2']]
stage(XL,[o for _,o in ED['r1']],yb1,ED['sum2'],{'S5':(L(0),462),'S6':(L(1),462),'S8':(L(2),520),'S9':(L(3),492)},[((n,n),n+'.') for n in mid],YM,
      via={('S5','S9'):[(L(0),492)],('S6','S8'):[(L(1),520)]},dots=[('S5',L(0),492),('S6',L(1),520)],
      mark={('S6','S2'):(10,-15),('S8','S3'):(15,-12),('S9','S4'):(10,-13)})
stage(XL,mid,YM+RH,[],{},ED['r2'],Y2); cells(XL,YM,mid)
# slope plane; the scale waits beside round 1
gx=XR+LW-GAP/2; d,c_,da=route([(Rr(1),yb0),(gx,yb0+26),(gx,Y2-44)],'eta',"4 3"); s.path(d,color=c_,w=1.7,dash=da)
yw,ye=244,300; yb=ye+31; xw,xe=Rr(2.5),Rr(1)+13          # e leaves its circle at the bottom and branches at yb
stage(XR,PL['state'],yb0,PL['sum1'],{'w':(xw,yw),'e':(xe,ye)},PL['r1'],Y1,
      via={('s','w'):[(Rr(0),yw)],('s','G'):[(Rr(0),yw+12),(Rr(1)-13,ye-16)],('t','e'):[(Rr(2),yw+16)],('t','t2'):[(Rr(2),yw+16),(Rr(3),ye-12)],
           ('w','e'):[(xw,ye)],('w','u'):[(xw,ye),(Rr(2),ye)],('e','e2'):[(xe,yb),(Rr(0),yb)]},
      dots=[('s',Rr(0),yw),('t',Rr(2),yw+16),('w',Rr(2),ye),('e',xe,yb)],
      mark={('w','s'):(-17,-3),('e','t'):(-8,-14)},name={'w':(13,8,'start'),'e':(9,27,'start')})
yf,ybus=492,YM+RH/2
stage(XR,[o for _,o in PL['r1']],yb1,PL['sum2'],{'F':(Rr(1.5),yf)},PL['r2'],Y2,late={'eta':(gx,Y2-44)},
      via={('G','F'):[(Rr(1),yb1+22)],('u','F'):[(Rr(2),yb1+22)],('G','s'):[(Rr(1),yb1+22),(Rr(0)+13,yf)],('e2','s'):[(Rr(0),yb1+14),(Rr(0)-13,yb1+44)],('t2','H'):[(Rr(3),yb1+14),(Rr(3)+13,yb1+44)],
           ('F','eta'):[(Rr(1.5),ybus),(Rr(1)+13,ybus+40)],('F','t'):[(Rr(1.5),ybus),(Rr(2),ybus+40)],('F','H'):[(Rr(1.5),ybus),(Rr(3)-13,ybus+40)]},
      dots=[('G',Rr(1),yb1+22),('F',Rr(1.5),ybus)],mark={('F','u'):(16,-10)},name={'F':(9,30,'start')})
for x0,k in ((XL,ED),(XR,PL)):
    cells(x0,Y0,k['state']); rnd(x0,Y1,k['r1'],False); rnd(x0,Y2,k['r2'],True)
gm=(XL+4*LW-GAP+XR)/2
for y,t in ((Y0+RH/2+5,"state"),(Y1+EH/2+5,"round"),(Y1+EH/2+25,"1"),(Y2+EH/2+5,"round"),(Y2+EH/2+25,"2")): s.text(gm,y,t,size=15.5,color=P['faint'],anchor="middle")
s.text(XL,Y2+EH+RH+30,"five additions or subtractions",size=15.5,color=SUB); s.text(XR,Y2+EH+RH+30,"three subtractions",size=15.5,color=SUB)
s.save('02-kernel')
