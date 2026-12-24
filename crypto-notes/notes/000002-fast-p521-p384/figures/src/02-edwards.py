from kit import *; from curve import *
import math as M, random
K=P['ink']; SUB=P['sub']; G1,G2,G3=P['g1'],P['g2'],P['g3']; O,T_,E_,W_,H_=C['sigma'],C['t'],C['e'],C['w'],C['eta']
claims=[]
# ---------- facts, modulo a prime ----------
pp=2**127-1; R=lambda:random.randrange(2,pp); inv=lambda v:pow(v,pp-2,pp)
RING=[('TL','TR','X′'),('TR','BR','Z′'),('BR','BL','Y′'),('BL','TL','T′')]
corner=dict(TL=lambda X,Y,Z:2*X*Y, TR=lambda X,Y,Z:2*Z*Z-X*X-Y*Y, BR=lambda X,Y,Z:X*X+Y*Y, BL=lambda X,Y,Z:Y*Y-X*X)
for _ in range(20):
    x,y,Z=R(),R(),R(); X,Y=x*Z%pp,y*Z%pp
    d=(x*x+y*y-1)*inv(x*x*y*y)%pp; k=d*x*x*y*y%pp                        # a = 1, any point
    x2=2*x*y*inv(1+k)%pp; y2=(y*y-x*x)*inv(1-k)%pp
    o={n:corner[a](X,Y,Z)*corner[b](X,Y,Z)%pp for a,b,n in RING}
    assert o['X′']==x2*o['Z′']%pp and o['Y′']==y2*o['Z′']%pp and o['X′']*o['Y′']%pp==o['T′']*o['Z′']%pp
    S=[X*X,Y*Y,Z*Z,(X+Y)**2]                                                # the corners are signed sums of the four round-1 squares
    assert (S[3]-S[0]-S[1]-corner['TL'](X,Y,Z))%pp==0
    t=(-Y,X,Z)                                                              # quarter turn P - T
    for c,sg in (('TL',-1),('BL',-1),('TR',1),('BR',1)): assert (corner[c](*t)-sg*corner[c](X,Y,Z))%pp==0
    # addition (a = 1): E,F,G,H in the same corners
    x1,y1=x,y; 
    def add(p,q,d):
        m=d*p[0]*q[0]*p[1]*q[1]; return ((p[0]*q[1]+p[1]*q[0])*inv(1+m)%pp,(p[1]*q[1]-p[0]*q[0])*inv(1-m)%pp)
    q=add(add((x,y),(x,y),d),(x,y),d); z1,z2=R(),R(); A=(x*z1,y*z1,z1,x*y*z1); B=(q[0]*z2,q[1]*z2,z2,q[0]*q[1]*z2)
    def EFGH(A,B): return dict(TL=A[0]*B[1]+A[1]*B[0],TR=A[2]*B[2]-d*A[3]*B[3],BR=A[2]*B[2]+d*A[3]*B[3],BL=A[1]*B[1]-A[0]*B[0])
    v=EFGH(A,B); o={n:v[a]*v[b]%pp for a,b,n in RING}; s_=add((x,y),q,d)
    assert o['X′']==s_[0]*o['Z′']%pp and o['Y′']==s_[1]*o['Z′']%pp
    v=EFGH(A,A); 
    for c in corner: assert (v[c]-corner[c](x*z1,y*z1,z1))%pp==0           # at P = Q: the doubling's corners, place by place
    assert add((x,y),(pp-1,0),d)==((-y)%pp,x)                               # -T=(-1,0)
    # caption: a = -1 is the same ring with X²+Y² and Y²−X² exchanged (also inside the top right corner); dalek's S5, S6, S8, S9 up to signs
    dm=(y*y-x*x-1)*inv(x*x*y*y)%pp; km=dm*x*x*y*y%pp; xm=2*x*y*inv(1+km)%pp; ym=(y*y+x*x)*inv(1-km)%pp
    m={'TL':2*X*Y,'TR':2*Z*Z+X*X-Y*Y,'BR':Y*Y-X*X,'BL':X*X+Y*Y}; om={n:m[a]*m[b]%pp for a,b,n in RING}
    assert om['X′']==xm*om['Z′']%pp and om['Y′']==ym*om['Z′']%pp and om['X′']*om['Y′']%pp==om['T′']*om['Z′']%pp
    S5,S6,S7=X*X+Y*Y,X*X-Y*Y,2*Z*Z; S8,S9=S7+S6,S5-(X+Y)**2
    assert all((m[c_]-v_)%pp==0 for c_,v_ in (('TL',-S9),('TR',S8),('BR',-S6),('BL',S5)))
claims+=["a=−1: same ring, X²+Y² and Y²−X² exchanged, 2Z²+X²−Y² at top right = dalek's −S9, S8, −S6, S5","ring: a=1 doubling, four corners and four edges mod p","ring corners are sums of the round-1 squares","turn negates 2XY and Y²−X², fixes the other two","addition ends in the same ring, equal corner by corner at P=Q (a=1)","P−T = (−y, x)"]
STAR=[('F','t2','H'),('F','F','tp'),('F','eta','etap'),('e2','G','sp')]
prod=[(o,a,b) for o,op,a,b in DBL2[4:] if op=='*']
assert sorted((o,*sorted((a,b))) for a,b,o in STAR)==sorted((o,*sorted((a,b))) for o,a,b in prod)
check(DBL2,dict(F=lambda v:v['s']*v['e']-v['w']**2,H=lambda v:v['t']**2*(v['s']*v['e']-v['w']**2)),['s','t','e','w','eta'])
claims.append("star edges = the round-2 products of the program")


s=SVG(540,890,"Two doublings side by side. Left, the Edwards curve x² + y² = 1 − 30x²y² with P and P − T₄, which is P rotated by 90°; below, bars Y and X, their sum X+Y, and Z; four lanes hold (X+Y)², Z², Y², X²; then a cycle on four vertices, 2XY, 2Z² − X² − Y², X² + Y², Y² − X², whose edges are the multiplications X′, Z′, Y′, T′. 2XY and Y² − X² change sign from P to P − T₄. Addition has the same round 2. Right, y² = x³ + ax + b with P, −2P and 4P joined by tangents, vertical chords of lengths t² and F, slope sum σ; bars e and t and their sum w; four lanes hold e², σe, w², t²; then a graph with edges from F = σe − w² to t² (H), to itself (t′) and to η (η′), and one separate edge from e² to σe (σ′). w′ = H − σ′, e′ = w′ − t′. No addition formula in the slope plane is known.")
s.title("Two-round doublings: Edwards model\nand slope plane","Bars: inputs. Lanes: round 1. Graph: round 2, each edge the\nproduct of its ends. Right: both axes are divided by $σ$.")
OUT=P['outline']
# ---------- vertical plan ----------
r1,r2,r3=500,512,524; DG=573; RT=582; RH=30; TY,BY=662,790; HY=(TY+BY)/2
# ---------- left: x²+y²=1−30x²y² ----------
d=-30; R0=101; cx,cy=125,296
f=lambda th:(lambda q:1 if q<1e-12 else (-1+M.sqrt(1+4*q))/(2*q))(-d*(M.sin(th)*M.cos(th))**2)
cur=[(M.sqrt(f(2*M.pi*i/720))*M.sin(2*M.pi*i/720),M.sqrt(f(2*M.pi*i/720))*M.cos(2*M.pi*i/720)) for i in range(721)]
for a,b in cur: assert abs(a*a+b*b-1-d*a*a*b*b)<1e-9
x=.28; y=M.sqrt((1-x*x)/(1-d*x*x)); assert abs(x*x+y*y-1-d*x*x*y*y)<1e-12
at=lambda p:(cx+R0*p[0],cy-R0*p[1]); orb=[(x,y),(-y,x),(-x,-y),(y,-x)]
s.math(24,152,"x^2 + y^2 = 1 − 30x^2y^2",size=18,color=SUB); s.math(302,152,"y^2 = x^3 + ax + b",size=18,color=SUB)
for p,yy in ((orb[0],r2),(orb[1],r2),((0,0),r3),((1,0),r3)): X0,Y0=at(p); s.line(X0,Y0,X0,yy,color=P['line'],w=.7)
s.poly([at(p) for p in cur],color=G2,w=1.4,closed=True)
s.poly([at(p) for p in orb],color=OUT,w=.8,closed=True)
o=at((0,0))
a0=M.atan2(y,x)
ra=15; ux,uy=M.cos(a0),-M.sin(a0); vx,vy=-M.sin(a0),-M.cos(a0)
s.poly([(cx+ra*ux,cy+ra*uy),(cx+ra*(ux+vx),cy+ra*(uy+vy)),(cx+ra*vx,cy+ra*vy)],color=SUB,w=1.2)
s.poly([at(orb[0]),o,at(orb[1])],color=K,w=2)
for p in orb[2:]+[(1,0)]: s.dot(*at(p),color=G2,r=3.4,ring=1.6)
for p in orb[:2]: s.dot(*at(p),color=K,r=4.2)
s.math(at(orb[0])[0]+10,at(orb[0])[1]-5,"P",size=20); s.math(24,at(orb[1])[1]-15,"P − T_4",size=20); s.math(at((1,0))[0]+4,at((1,0))[1]-12,"T_4",anchor="middle",size=20)
# ---------- right: state (18,3,2) ----------
S=state(18,3,2); sg,t,e,w=18,3,2,5; Fv=sg*e-w*w; (X0_,Y0_),(X1_,Y1_),(X2_,Y2_)=S['P'],S['P2'],S['P4']
u=37.5; v=5.6; x2p=320; oy=348
qx=lambda xx:x2p+u*(xx-X2_)/sg; q=lambda a,b:(qx(a),oy-v*b/sg)
assert abs(qx(X1_)-x2p-u*e)<1e-9 and abs(qx(X0_)-qx(X1_)-u*t)<1e-9
assert abs(2*Y1_/sg-t*t)<1e-9 and abs(2*Y2_/sg-Fv)<1e-9
x1p,x0p=qx(X1_),qx(X0_)
l=lambda a:Y0_+S['l0']*(a-X0_); m=lambda a:-Y1_-S['l1']*(a-X1_)
assert abs(l(X1_)+Y1_)<1e-6 and abs(m(X2_)-Y2_)<1e-6 and abs(m(X1_-sg)-l(X1_-sg)-sg*sg)<1e-6
claims+=["e and t bars = abscissa distances over σ, to scale; w = e + t","2P chord = t², 4P chord = F, σ upright, one height scale, units of σ","P tangent passes −2P, −2P tangent passes 4P"]
for xx,yy,end in ((x2p,q(X2_,-Y2_)[1],r2),(x1p,q(X1_,-Y1_)[1],r1),(x0p,q(X0_,Y0_)[1],r2)): s.line(xx,yy,xx,end,color=P['line'],w=.7)
xu=X1_-sg
pa,pb,pc=q(X1_,-Y1_),q(xu,m(xu)),q(xu,l(xu))
s.path(f"M{pa[0]:.2f},{pa[1]:.2f} L{pb[0]:.2f},{pb[1]:.2f} L{pc[0]:.2f},{pc[1]:.2f} Z",color="none",w=0,fill=P['orangeWash'])
for seg in branch(S['a'],S['b'],-200,X0_):
    s.poly([q(a,b) for a,b in seg],color=G2,w=1.4); s.poly([q(a,-b) for a,b in seg if -b>-17.2*sg],color=G2,w=1.4)
s.line(*pa,*pc,color=K,w=1.1,dash="4 3")
s.line(*q(X1_,Y1_),*pa,color=T_,w=4); s.line(*q(X2_,Y2_),*q(X2_,-Y2_),color=K,w=4); s.line(*pb,*pc,color=O,w=4)
s.poly([q(X0_,Y0_),pa,q(X2_,Y2_)],color=K,w=2)
for a,b in ((X1_,Y1_),(X2_,-Y2_)): s.dot(*q(a,b),color=G2,r=3.4,ring=1.6)
for a,b in ((X0_,Y0_),(X1_,-Y1_),(X2_,Y2_)): s.dot(*q(a,b),color=K,r=4.2)
s.math(q(X0_,Y0_)[0]-11,q(X0_,Y0_)[1]+5,"P",anchor="end",size=20)
s.math(q(X2_,Y2_)[0]-2,q(X2_,Y2_)[1]-13,"4P",anchor="middle",size=20); s.math(pa[0]+13,pa[1]+4,"−2P",size=20)
s.math(pb[0]-10,(pb[1]+pc[1])/2+22,"σ",anchor="end",color=O,size=22,bold=True); s.math(x1p-8,oy+1,"t^2",color=T_,anchor="end",size=20,bold=True); s.math(x2p+8,oy+16,"F",size=20)
s.bracket(qx(xu),x1p,pc[1]+6); s.math((qx(xu)+x1p)/2,pc[1]+26,'1',size=17,color=SUB,anchor='middle')
assert abs(x1p-qx(xu)-u)<1e-9
# ---------- rulers ----------
XX=lambda a:cx+R0*a
def bar(xa,xb,yy,col,lab,up,lc=K,lx=None,bold=False): s.line(xa,yy,xb,yy,color=col,w=5.5); s.math(lx or (xa+xb)/2,yy+(-10 if up else 22),lab,color=lc,anchor="middle",size=20,bold=bold)
bar(XX(-y),cx-.8,r1,G1,"Y",1); bar(cx+.8,XX(x),r1,G1,"X",1); s.line(XX(-y),r2,XX(x),r2,color=G1,w=5.5); s.math(XX(-y)-8,r2+6.5,"X+Y",anchor="end",size=20); bar(cx,XX(1),r3,G1,"Z",0)
bar(x2p,x1p,r1,E_,"e",1,E_,bold=True); bar(x1p,x0p,r1,T_,"t",1,T_,bold=True); bar(x2p,x0p,r2,W_,"w",0,W_,bold=True)
# ---------- registers ----------
def reg(xa,ws,labs,cols,size,bold):
    xx=xa
    for i,(a,cc,cw) in enumerate(zip(labs,cols,ws)):
        s.math(xx+cw/2,RT+RH/2+size*.33,a,size=size,color=cc,anchor="middle",bold=bold)
        if i: s.line(xx,RT,xx,RT+RH,color=OUT,w=1)
        xx+=cw
    s.rect(xa,RT,sum(ws),RH,stroke=OUT,sw=1)
reg(24,[58,48,48,48],["(X+Y)^2","Z^2","Y^2","X^2"],[K]*4,16.5,False)
reg(x1p-3.5*u,[u]*4,["e^2","σe","w^2","t^2"],[E_,O,W_,T_],20,True)
s.text(24,DG,"four lanes",size=15.5,color=P['faint']); s.text(x1p-3.5*u,DG,"four lanes",size=15.5,color=P['faint'])
# ---------- ring ----------
c=dict(TL=(61,TY),TR=(189,TY),BR=(189,BY),BL=(61,BY)); EW=2.8
def edge(a,b,lab,col=K,dx=0,dy=6.5,an='middle',bold=False):
    s.line(*a,*b,color=G1,w=EW); s.math((a[0]+b[0])/2+dx,(a[1]+b[1])/2+dy,lab,anchor=an,size=20,color=col,bold=bold)
off={'X′':(2,23,'middle'),'Z′':(-10,6.5,'end'),'Y′':(2,-10,'middle'),'T′':(11,6.5,'start')}
for a,b,n in RING: edge(c[a],c[b],n,K,*off[n])
for k in c:
    X_,Y_=c[k]; s.circle(X_,Y_,9,fill="white"); s.circle(X_,Y_,6,fill=G1 if k in('TR','BR') else "white",stroke=G1,sw=2)
    if k in ('TL','BL'): s.path(f"M{X_},{Y_-6} A6,6 0 0 0 {X_},{Y_+6} Z",color="none",w=0,fill=G1)
s.math(61,TY-17,"2XY",anchor="middle",size=18); s.math(189,TY-17,"2Z^2 − X^2 − Y^2",anchor="middle",size=18); s.math(189,BY+28,"X^2 + Y^2",anchor="middle",size=18); s.math(61,BY+28,"Y^2 − X^2",anchor="middle",size=18)
# ---------- star ----------
ex=x1p-3.5*u+u/2
n=dict(F=(x2p,HY),t2=(x1p,TY),eta=(x1p,BY),e2=(ex,TY),G=(ex,BY))
for a,b,o_ in STAR:
    if a==b: L_=66; al,hb=M.radians(93),M.radians(28); X_,Y_=n[a]; s.path("M%.2f,%.2f C%.2f,%.2f %.2f,%.2f %.2f,%.2f"%(X_,Y_,X_+L_*M.cos(al+hb),Y_+L_*M.sin(al+hb),X_+L_*M.cos(al-hb),Y_+L_*M.sin(al-hb),X_,Y_),color=G1,w=EW); s.math(X_+1,Y_+92-28+0,"t′",anchor="middle",size=20,color=T_,bold=True)
    else: edge(n[a],n[b],dict(H="H",etap="η′",sp="σ′")[o_],dict(H=K,etap=H_,sp=O)[o_],*dict(H=(9,-21,'middle'),etap=(11,-2,'start'),sp=(-10,6.5,'end'))[o_],bold=o_!='H')
for k,col in dict(F=K,t2=T_,e2=E_,G=O).items(): s.circle(*n[k],9,fill="white"); s.circle(*n[k],6,fill=col)
s.circle(*n['eta'],9,fill="white"); s.circle(*n['eta'],6,fill="white",stroke=H_,sw=2)
s.math(x1p+13,TY+6,"t^2",color=T_,size=20,bold=True); s.math(x1p,BY+28,"η",color=H_,anchor="middle",size=21,bold=True)
s.math(ex-12,TY+6,"e^2",color=E_,anchor="end",size=20,bold=True); s.math(ex,BY+28,"σe",color=O,anchor="middle",size=20,bold=True)
s.math(x2p+19,HY+6,"F = {%s|σe} − {%s|w^2}"%(O,W_),size=19)
for col in (O,W_): s.parts[-1]=s.parts[-1].replace('fill="%s"'%col,'fill="%s" font-weight="600"'%col)
s.math(429,BY-18,"{%s|w′} = H − {%s|σ′}"%(W_,O),size=19); s.math(429,BY+8,"{%s|e′} = {%s|w′} − {%s|t′}"%(E_,W_,T_),size=19)
for k in (-1,-2):
    for col in (O,W_,E_,T_): s.parts[k]=s.parts[k].replace('fill="%s"'%col,'fill="%s" font-weight="600"'%col)
# ---------- feet ----------
s.text(24,BY+60,"addition: same round 2",size=15.5,color=SUB); s.text(x1p-3.5*u,BY+60,"addition: no formula known",size=15.5,color=SUB)
s.rich(24,BY+84,"half disc: changes sign from $P$ to $P − T_4$",size=15.5,color=SUB)
s.save('02-edwards'); print(claims)
