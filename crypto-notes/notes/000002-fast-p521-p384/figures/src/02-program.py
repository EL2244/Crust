from kit import *; from curve import *
sg,t,e=18,3,2; w=t+e; S=state(sg,t,e); F=S['F']; G=S['G']
near=lambda a,b:abs(a-b)<1e-9*(1+abs(a)+abs(b))
# ---------- the program: one list, columns 3..0 = e s w t; drawn AND executed
# an instruction: row, lane -> (op, [(source row, source lane or name), ...])
PROG={
 'L1':{3:('*',[('S0',3),('S0',3)]), 2:('*',[('S0',2),('S0',3)]), 1:('*',[('S0',1),('S0',1)]), 0:('*',[('S0',0),('S0',0)])},
 'F' :{1:('-',[('L1',2),('L1',1)])},
 'L2':{3:('*',[('L1',3),('L1',2)]), 2:('*',[('eta',2),('F',1)]), 1:('*',[('F',1),('F',1)]), 0:('*',[('L1',0),('F',1)])},
 'W' :{1:('-',[('L2',0),('L2',3)])},
 'S1':{3:('-',[('W',1),('L2',1)]), 2:('=',[('L2',3)]), 1:('=',[('W',1)]), 0:('=',[('L2',1)])}}
def run(E,Sg,Wv,T,eta,mod=None):
    v={('S0',3):E,('S0',2):Sg,('S0',1):Wv,('S0',0):T,('eta',2):eta}
    for row in ('L1','F','L2','W','S1'):
        for ln,(op,src) in PROG[row].items():
            a=[v[x] for x in src]; r=a[0]*a[1] if op=='*' else a[0]-a[1] if op=='-' else a[0]
            v[(row,ln)]=r%mod if mod else r
    return v
V=run(e,sg,w,t,1)
assert [V['L1',i] for i in (3,2,1,0)]==[4,36,25,9] and V['F',1]==11 and [V['L2',i] for i in (3,1,0)]==[144,121,99]
assert [V['S1',i] for i in (3,2,1,0)]==[-166,144,-45,121]
# against the reference program of the kit, mod p, random
import random
p=2**127-1
for _ in range(50):
    T,E,Sg,H=[random.randrange(p) for _ in range(4)]; env=dict(w=(T+E)%p,t=T,e=E,s=Sg,eta=H)
    for o,op,a,b in DBL2: A,B=env[a],env[b]; env[o]=(A*B if op=='*' else A-B)%p
    r=run(E,Sg,(T+E)%p,T,H,p)
    assert (r['S1',3],r['S1',2],r['S1',1],r['S1',0],r['L2',2])==(env['ep'],env['sp'],env['wp'],env['tp'],env['etap'])
# multiplications: 4M + 4S
assert sum(op=='*' for R in PROG.values() for op,_ in R.values())==8 and sum(op=='*' and s[0]==s[1] for R in PROG.values() for op,s in R.values())==4
# ---------- the drawing, in units x/sigma, y/sigma
A,B=S['a'],S['b']; x0,x1,x2=[S[k][0]/sg for k in ('P','P2','P4')]; y0,y1,y2=[S[k][1]/sg for k in ('P','P2','P4')]
assert near(x0-x1,t) and near(x1-x2,e) and near(2*y1,t*t) and near(2*y2,F)
l0=S['l0']; m1=-S['l1']                        # slope of the leg P -> -2P; of the curve at -2P
ell=lambda x:-y1+l0*(x-x1); tan2=lambda x:-y1+m1*(x-x1); par=lambda x:ell(x)+(x-x0)**2
assert near(ell(x0),y0) and near(tan2(x2),y2) and near(par(x1),y1) and near(par(x2),-y2) and near(par(x0),y0)
slp=l0+2*(x1-x0); tp=lambda x:y1+slp*(x-x1)    # the parabola's own tangent at 2P
assert near(-y2-ell(x2),w*w) and near(y2-ell(x2),sg*e) and near(-y2-tp(x2),e*e) and near(y1-ell(x1),t*t)
s1,t1,e1=step(sg,t,e); S1=state(s1,t1,e1); k=sg/1.0
for a,b in ((S1['P'][0],S['P2'][0]),(S1['P2'][0],S['P4'][0]),(S1['a'],A),(S1['b'],B)): assert near(a,b)
x3=S1['P4'][0]/sg; l2=s1-S['l1']; y3=y2+l2*(x3-x2)     # unmirrored -8P, on the tangent at 4P
assert near(abs(y3),abs(S1['P4'][1]/sg)) and near((l2*1.0),(3*(x2*sg)**2+A)/(2*y2*sg))
ell2=lambda x:y2+m1*(x-x2); tan4=lambda x:y2+l2*(x-x2)
r=(s1*s1 and V['S1',2]/s1)                       # register numbers = r * true numbers
assert near(V['S1',0],r*t1) and near(V['S1',3],r*e1) and near(V['S1',1],r*(t1+e1))
assert near((x1-x2)/(x2-x3),V['S1',0]/V['S1',3]) # bars of the last row are in the ratio of the register
for k_,d_ in ((0,x1-x2),(3,x2-x3),(1,x1-x3)): assert near(V['S1',k_],60.5*d_)   # last row: widths to the register by one factor,
assert near(V['S1',2],22*s1) and near(l2-m1,s1) and near(l0-m1,sg)                   # the upright by another; slope out minus slope in there
assert near(abs(ell2(x2-1)-tan4(x2-1)),s1) and near(tan2(x1-1)-ell(x1-1),sg)


# ---------- page
ux,uy=15.6,2.4; CW=106; L0=92; LX={3:L0,2:L0+CW,1:L0+2*CW,0:L0+3*CW}; COL={3:C['e'],2:C['sigma'],1:C['w'],0:C['t']}
CX={k:v+CW/2 for k,v in LX.items()}; xm=(x0+(x2-1.1))/2-.1
GX=lambda lane,x: CX[lane]+(x-xm)*ux
PX={k:GX(k,x2) for k in LX}
BW=5.5; WW=1.6                                    # lit marks, wires
A0=137+y0*uy; RUL=23.5*uy; R0=A0+RUL                    # axis and ruler of the first row
XN=R0+42                                          # the four x of round 1
A1=XN+22+y0*uy; foot=A1-ell(x2)*uy
by=foot+56; h3=G*uy; hF=F*uy
yW=by+h3+21; yE=yW+38; HD=yE+50                   # w' node, e' node, names of the last row
A2=HD-16+y0*uy; R2=A2+RUL
s=SVG(540,960,'A doubling in the slope plane drawn as a grid: each column is a lane and each row a register. The first row is the state of P, the next two are the results of rounds 1 and 2, and the last is the state of −2P.')
s.title('One doubling in the slope plane,\nby lane and round','Columns are lanes, rows are registers. Both axes are divided\nby the $σ$ of $P$; bars below the line are negative.')
LT,LB=120,R2+22
DV=2                                               # dividers clear the ring of P
assert LX[2]+DV-.5>=GX(3,x0)+5
for i in (2,1,0): s.line(LX[i]+DV,LT,LX[i]+DV,LB,color=P['rule'],w=1)
def gut(y,t_): s.text(24,y,t_,size=15.5,color=P['faint'],bold=True,caps=True)
pts_=[(x/sg,y/sg) for seg in branch(A,B,-40*sg,x0*sg,500) for x,y in seg]
P0,P1,P2,P3=(x0,y0),(x1,-y1),(x2,y2),(x3,y3); CH=[P0,P1,P2,P3]
def XY(lane,ay): return (lambda x:GX(lane,x)),(lambda y:ay-y*uy)
DSH='4 3'
def base(lane,ay,k,dashes,pw=2.0,pc=P['ink']):
    X,Y=XY(lane,ay)
    pu=[(X(x),Y(y)) for x,y in pts_]; pd=[(X(x),Y(-y)) for x,y in pts_ if y<9.3]
    s.poly(pd[::-1]+pu,color=P['g3'],w=1.25)
    for (a,b),(c,d) in dashes: s.line(X(a),Y(b),X(c),Y(d),color=P['ink'],w=1.1,dash=DSH)
    for i in range(k+2):
        on=i>=k; s.line(X(CH[i][0]),Y(CH[i][1]),X(CH[i+1][0]),Y(CH[i+1][1]),color=pc if on else P['g4'],w=pw if on else 1.25)
    return X,Y
def rings(X,Y,k,mirror=()):
    for a,b in mirror: s.circle(X(a),Y(b),4.6,fill='white')
    for i,(a,b) in enumerate(CH):
        if k<=i<k+3: s.circle(X(a),Y(b),5,fill='white')
def dots(X,Y,k,mirror=()):
    for a,b in mirror: s.circle(X(a),Y(b),3.1,fill='#7d8896')
    for i,(a,b) in enumerate(CH):
        if k<=i<k+3: s.circle(X(a),Y(b),3.5,fill=P['ink'])
def up(X,Y,x,a,b,col,off=0,wd=BW): s.line(X(x)+off,Y(a),X(x)+off,Y(b),color=col,w=wd)
def nm(x,y,t_,col,size=22,anchor='middle'): s.math(x,y,t_,size,color=col,anchor=anchor,bold=True)
def state_row(lane,ay,k,dashes,Wd,neg,tri,u):
    X,Y=XY(lane,ay); yr=ay+RUL
    if lane==2: s.poly([(X(a),Y(b)) for a,b in tri],color='none',w=0,fill=P['orangeWash'],closed=True)
    s.line(LX[lane]+DV+5,yr,LX[lane]+CW+DV-5,yr,color=P['g3'],w=1)
    if lane!=2:
        for xx in Wd[lane]:
            yy=[b for a,b in CH if near(a,xx)][0]; s.line(X(xx),Y(yy),X(xx),yr,color=P['g3'],w=.8)
    else:
        s.line(X(u[0]),Y(u[1]),X(u[0]),yr,color=P['g3'],w=.8); s.line(X(u[0]+1),Y(tri[0][1]),X(u[0]+1),yr,color=P['g3'],w=.8)
    base(lane,ay,k,dashes); rings(X,Y,k)
    if lane!=2:
        xa,xb=Wd[lane]; s.rect(X(min(xa,xb)),yr if neg[lane] else yr-BW,abs(xb-xa)*ux,BW,fill=COL[lane])
    else:
        a=X(u[0]); up(X,Y,*u,C['sigma']); s.path(f"M{a:.2f},{yr-5:.2f} v5 h{ux:.2f} v-5",color=P['sub'],w=1.2); s.math(a+ux/2+1,yr+17,'1',16,color=P['sub'],anchor='middle')
    dots(X,Y,k)
W0={3:(x2,x1),1:(x2,x0),0:(x1,x0)}; W1={3:(x2,x3),1:(x1,x3),0:(x2,x1)}
N0={3:'e',2:'σ',1:'w',0:'t'}; N1={3:'e^2',2:'σe',1:'w^2',0:'t^2'}; N2={3:'e′',2:'σ′',1:'w′',0:'t′'}
for ln in (3,2,1,0):
    state_row(ln,A0,0,[((x1,-y1),(x1-1,ell(x1-1)))],W0,{3:0,1:0,0:0},[(x1,-y1),(x1-1,tan2(x1-1)),(x1-1,ell(x1-1))],(x1-1,ell(x1-1),tan2(x1-1)))
    nm(PX[ln]+8,A0-y0*uy+16,N0[ln],COL[ln])
# ---------- round 1
MID={3:GX(3,(x1+x2)/2),2:GX(2,x1-1),1:GX(1,(x0+x2)/2),0:GX(0,(x0+x1)/2)}      # bar middles; in lane 2 the upright
assert near(MID[3]-PX[3],MID[2]-PX[2])
xF=(GX(2,x0)+PX[1])/2-1.5                          # F stands between lane 2 and lane 1
for yv,xa,xb in ((y2,PX[2],xF),(-y2,xF,PX[1]),(ell(x2),PX[2],PX[1])): s.line(xa,A1-yv*uy,xb,A1-yv*uy,color=P['sub'],w=1.1)
for ln in (3,2,1,0):
    X,Y=XY(ln,A1)
    if ln==2: s.poly([(X(x1),Y(-y1)),(X(x2),Y(y2)),(X(x2),Y(ell(x2)))],color='none',w=0,fill=P['orangeWash'],closed=True)
    base(ln,A1,0,[((x1,-y1),(x2,ell(x2)))]*(ln in(2,1)),*((2.0,P['ink']) if ln==2 else (1.3,P['g2'])))
    if ln!=2: s.poly([(X(x2+(x0-x2)*i/60),Y(par(x2+(x0-x2)*i/60))) for i in range(61)],color=P['ink'],w=1.8)
    rings(X,Y,0,[(x2,-y2),(x1,y1)]*(ln!=2))
    if ln==3: s.line(X(x1),Y(y1),X(x2),Y(tp(x2)),color=P['ink'],w=1.1); up(X,Y,x2,-y2,tp(x2),C['e'])
    if ln==2: up(X,Y,x2,ell(x2),y2,C['sigma'])
    if ln==1: up(X,Y,x2,ell(x2),-y2,C['w'])
    if ln==0: up(X,Y,x1,-y1,y1,C['t'])
    dots(X,Y,0,[(x2,-y2)]*(ln!=2)+[(x1,y1)]*(ln!=2))
    nm(MID[ln]-11,XN+7,N1[ln],COL[ln],21,'end')
s.line(xF,A1-y2*uy,xF,A1+y2*uy,color=P['ink'],w=BW)
# ---------- round 2: sides are the uprights, at their own size
etaw=34; w3=V['L1',3]*uy; w0=V['L1',0]*uy; xt=PX[1]+45
BX={3:(PX[3]-w3/2,w3,h3),2:(GX(2,x1)-etaw+2,etaw,hF),1:(xt-hF/2,hF,hF),0:(GX(0,x1)-w0/2,w0,hF)}
sideR={3:True,2:True,1:False,0:False}
for yy in (by,by+hF): s.line(BX[2][0]+BX[2][1],yy,BX[0][0],yy,color=P['g4'],w=.9)
for ln,(x,wd,h) in BX.items():
    s.rect(x,by,wd,h,fill={3:P['orangeWash'],2:'#f9ecf3',1:P['blueWash'],0:P['g5']}[ln])
    sx=x+wd if sideR[ln] else x
    if ln==2:
        s.rect(x-10,by,3.5,h,fill='#f9ecf3'); s.rect(x-4,by,4,h,fill='#f9ecf3')
        s.rect(x-4,by-BW/2+.6,wd+4,BW-1.2,fill='white'); s.rect(x-10,by-BW/2+.6,3.5,BW-1.2,fill='white')
        for a_,b_ in ((x-4,wd+4),(x-10,3.5)): s.path(f'M{a_:.2f},{by-BW/2+.6:.2f} h{b_} M{a_:.2f},{by+BW/2-.6:.2f} h{b_}',color=C['eta'],w=1.3,cap='butt')
    else: s.line(x,by,x+wd,by,color={3:C['e'],1:P['ink'],0:C['t']}[ln],w=BW-1)
    s.line(sx,by-(BW-1)/2,sx,by+h+(.45 if ln!=3 else 0),color=C['sigma'] if ln==3 else P['ink'],w=BW-1)
for l_,k_ in ((3,'σ′'),(1,'t′'),(0,'H')): assert near(BX[l_][1]*BX[l_][2]/uy**2,V['L2',l_])
assert near(GX(3,x1)-GX(3,x2),e*ux) and near(GX(1,x0)-GX(1,x2),w*ux) and near(hF,2*y2*uy) and near(h3,(y2-ell(x2))*uy) and near(w0,2*y1*uy) and near(w3,(-y2-tp(x2))*uy)
s.math(BX[3][0]+w3+9,by+h3-22,'σ′',20,color=C['sigma'],bold=True)
s.math(xt+hF/2+7,by+18,'t′',20,color=C['t'],bold=True)
s.math(BX[0][0]+w0+8,by+18,'H',20,color=P['ink'])
# ---------- last row
for ln in (3,2,1,0):
    dd=[((x2,y2),(x2-1,ell2(x2-1)))]+([((x2,y2),(x2-1,tan4(x2-1)))] if ln==2 else [])
    state_row(ln,A2,1,dd,W1,{l:V['S1',l]<0 for l in (3,1,0)},[(x2,y2),(x2-1,ell2(x2-1)),(x2-1,tan4(x2-1))],(x2-1,tan4(x2-1),ell2(x2-1)))
    nm(PX[ln]+8,HD,N2[ln],COL[ln])
# ---------- wires, from the program
HUE={('S0',3):C['e'],('S0',2):C['sigma'],('S0',1):C['w'],('S0',0):C['t'],('L1',3):C['e'],('L1',2):C['sigma'],('L1',1):C['w'],('L1',0):C['t'],('F',1):P['ink'],('eta',2):C['eta'],('L2',3):C['sigma'],('L2',2):C['eta'],('L2',1):C['t'],('L2',0):P['sub'],('W',1):C['w']}
drawn=[]
def mark(row,l,k,sr): drawn.append((row,l,k,sr))
r0=R0+2
for l,(op,srcs) in PROG['L1'].items():
    for k,sr in enumerate(srcs):
        if sr[1]==l and l!=2:
            o=-2.6 if k==0 else 2.6
            s.path(f"M{MID[l]+o:.2f},{r0:.2f} V{XN-9:.2f}",color=HUE[sr],w=WW,cap='butt')
        elif l==2 and sr[1]==2: s.path(f"M{MID[2]:.2f},{A0-ell(x1-1)*uy:.2f} V{XN-9:.2f}",color=HUE[sr],w=WW,cap='butt')
        else:
            a=GX(3,x1)-5; s.wire(a,r0,MID[2]-5.2,XN-9,color=HUE[sr],w=WW,cap='butt')
        mark('L1',l,k,sr)
    s.path(f"M{MID[l]-4.5:.2f},{XN-4.5:.2f} l9,9 m0,-9 l-9,9",color=P['ink'],w=1.6)
mark('F',1,0,('L1',2)); mark('F',1,1,('L1',1))       # the horizontals
fan=foot+8
s.line(xF,A1+y2*uy,xF,fan,color=P['ink'],w=WW)
TOPX={3:PX[3],2:BX[2][0]+13,1:xt,0:GX(0,x1)}
START={('L1',3):(PX[3],A1-tp(x2)*uy),('L1',2):(PX[2],foot),('L1',0):(GX(0,x1),A1+y1*uy+6),('F',1):(xF,fan),('eta',2):(TOPX[2],by-28)}
for l,(op,srcs) in PROG['L2'].items():
    x,wd,h=BX[l]; sx=x+wd if sideR[l] else x; seen=set()
    for k,sr in enumerate(srcs):
        isside=sr==('L1',2) or (sr==('F',1) and not(l==1 and k==1))
        if sr[0]=='eta': mark('L2',l,k,sr); continue
        a=START[sr]; X_=sx if isside else TOPX[l]
        s.wire(a[0],a[1],X_,by-BW/2,color=HUE[sr],w=WW,bend=.56) if abs(a[0]-X_)>.01 else s.line(a[0],a[1],X_,by-BW/2,color=HUE[sr],w=WW)
        mark('L2',l,k,sr)
s.math(TOPX[2],by-10,'η',20,color=C['eta'],anchor='middle',bold=True)
s.math(TOPX[2],by+19,'η′',20,color=C['eta'],anchor='middle',bold=True)
s.math(LX[1]+DV-4,A1+7,'F',20,anchor='end')
xw=PX[1]+8; tS=HD-20; r=16
def casing(d): s.path(d,color='#ffffff',w=WW+5,cap='butt')
# t': from its square down, right to lane 0, left to the second node
s.path(f"M{xt:.2f},{by+hF:.2f} V{yE-10:.2f} Q{xt:.2f},{yE:.2f} {xt-10:.2f},{yE:.2f} H{xw:.2f}",color=C['t'],w=WW); mark('S1',3,1,('L2',1))
s.wire(xt,yE-r-4,PX[0]+8,tS,color=C['t'],w=WW,bend=.55); mark('S1',0,0,('L2',1))
# H from the right, sigma' from the left
xh=GX(0,x1)
d=f"M{xh:.2f},{by+hF:.2f} V{yW-r:.2f} Q{xh:.2f},{yW:.2f} {xh-r:.2f},{yW:.2f} H{xw:.2f}"
casing(f"M{xt+12:.2f},{yW:.2f} H{xt-12:.2f}"); s.path(d,color=HUE[('L2',0)],w=WW); mark('W',1,0,('L2',0))
# w' down through the second node
s.line(xw,yW,xw,tS,color=C['w'],w=WW); mark('S1',1,0,('W',1)); mark('S1',3,0,('W',1))
# e' leaves left
xe=PX[3]+8
s.path(f"M{xw:.2f},{yE:.2f} H{xe+r:.2f} Q{xe:.2f},{yE:.2f} {xe:.2f},{yE+r:.2f} V{tS:.2f}",color=C['e'],w=WW)
xs_=PX[2]+8
casing(f"M{xs_:.2f},{yE-10:.2f} V{yE+10:.2f}")
s.path(f"M{xs_-r:.2f},{yW:.2f} Q{xs_:.2f},{yW:.2f} {xs_:.2f},{yW+r:.2f} V{tS:.2f}",color=C['sigma'],w=WW); mark('S1',2,0,('L2',3))
x3b=PX[3]
s.path(f"M{x3b:.2f},{by+h3:.2f} V{yW-r:.2f} Q{x3b:.2f},{yW:.2f} {x3b+r:.2f},{yW:.2f} H{xw:.2f}",color=C['sigma'],w=WW); mark('W',1,1,('L2',3))
for yy,c_ in ((yW,C['w']),(yE,C['e'])): s.circle(xw,yy,5.4,fill='white'); s.circle(xw,yy,3.8,fill=P['ink'])
s.line(xw,yE-6,xw,yE+6,color=C['w'],w=WW)      # w' passes the second node unbroken
s.circle(xw,yE,3.8,fill=P['ink'])
def minus(x,y,d): s.line(x+d*8,y-8,x+d*17,y-8,color=P['ink'],w=2.2)
minus(xw,yW,-1); minus(xw,yE,1)
# ---------- point names, gutter
def pl(lane,ay,pt,t_,dx,dy,anchor): X,Y=XY(lane,ay); s.math(X(pt[0])+dx,Y(pt[1])+dy,t_,16.5,color=P['ink'],anchor=anchor,halo=True)
pl(3,A0,P0,'P',-9,4,'end'); pl(3,A0,P1,'−2P',10,7,'start'); pl(3,A0,P2,'4P',-10,5,'end')
pl(0,A1,(x2,-y2),'−4P',-1,21,'middle'); pl(0,A1,(x1,y1),'2P',-7,-4,'end')
pl(3,A2,P1,'−2P',-9,21,'middle'); pl(3,A2,P2,'4P',-13,11,'end'); pl(3,A2,P3,'−8P',2,-9,'end')
for y,n in ((A0-y0*uy+16,'P'),(HD,'−2P')): s.math(24,y+22,'"of "'+n,17.5,color=P['faint'])
for y,n in ((A0-y0*uy+16,'state'),(XN+6,'round 1'),(by+12,'round 2'),(HD,'state')): gut(y,n)
assert sorted(drawn,key=str)==sorted([(row,l,k,sr) for row,R in PROG.items() for l,(op,src) in R.items() for k,sr in enumerate(src)],key=str)
s.h=int(R2+32)
print(dict(A0=A0,XN=XN,A1=A1,foot=foot,by=by,yW=yW,HD=HD,h=s.h))
s.save('02-program')
