from kit import *; from curve import *
import curve, numpy as np
ARG={}
a,b,x0=ARG.get('abx',(-3,2.5,4.18))
NR=4
# ---------- the orbit, by the group law: Q_k = (-2)^k P, unmirrored ----------
x=x0;y=(x**3+a*x+b)**.5
Q=[];L=[]
for k in range(7):
    Q.append((x,y)); l=(3*x*x+a)/(2*y); L.append(l); X=l*l-2*x; y=y+l*(X-x); x=X
NM=["P","−2P","4P","−8P","16P","−32P"]
ST=[]
for k in range(NR):
    sg=(L[k]-L[k+1])*(-1)**k
    t=(Q[k][0]-Q[k+1][0])/sg; e=(Q[k+1][0]-Q[k+2][0])/sg; w=t+e
    y1=Q[k+1][1]*(-1)**(k+1); y2=Q[k+2][1]*(-1)**(k+2)
    assert abs(2*y1-sg*t*t)<1e-7 and abs(2*y2-sg*(sg*e-w*w))<1e-6
    for i in (k,k+1,k+2): assert abs(Q[i][1]**2-(Q[i][0]**3+a*Q[i][0]+b))<1e-6
    ST.append((e,sg,w,t))
for k in range(NR-1):
    n=curve.step(ST[k][1],ST[k][3],ST[k][0]); m=ST[k+1]
    assert max(abs(n[0]-m[1]),abs(n[1]-m[3]),abs(n[2]-m[0]))<1e-6       # the doubling program gives the next state
    assert abs(ST[k][1]*ST[k][0]-m[1]*m[3])<1e-8                       # sigma e = sigma' t': the shared width
# ---------- scales: U is the unit run in x; heights in units so that slopes over run U are the sigma lengths ----------
XL,XR=ARG.get('XL',34),ARG.get('XR',358)
xs=[q[0] for q in Q[:6]]; xmax=max(xs)
ROOT=[z.real for z in np.roots([1,0,a,b]) if abs(z.imag)<1e-9][0]
kx=(XR-XL)/(xmax-ROOT); fx=lambda u: XL+(u-ROOT)*kx
ky=ARG.get('ky',14.3); U=1.0; Rpx=U*kx   # the two marks 1 are one unit: run 1 in x, 1 in y
assert abs(U-1)<1e-9
RH=ARG.get('RH',[234,159,159,159]); TOP=ARG.get('TOP',164)
SEAM=[TOP+sum(RH[:i]) for i in range(NR+1)]
AX=ARG.get('ax',[143,73,73,72])
ax=lambda r: SEAM[r]+AX[r]
fy=lambda r,v: ax(r)-v*ky
BW=5.5; HALF=BW/2+.5
yT=lambda r: SEAM[r]+HALF          # blue under the seam
yE=lambda r: SEAM[r+1]-HALF        # green over the next seam
yW=lambda r: SEAM[r+1]-ARG.get('wy',22)
H=SEAM[NR]+24; W=540
s=SVG(W,H,"Four rows on one curve, the states of P, −2P, 4P and −8P, in exact values up to sign. In each, two tangent segments join three consecutive points of the sequence P, −2P, 4P, −8P, 16P, −32P and differ in slope by σ, drawn as a vertical bar at horizontal distance 1. Horizontal bars give the differences of x-coordinates σt, σw and σe. The bar σe at the end of a row is the bar σt at the start of the next. At right, four signed lanes per row: e, σ, w, t.")
s.title("Slope-plane states along\nconsecutive doublings", ARG.get('sub',"The two tangent segments of a row differ in slope by $"+"{"+C["sigma"]+"|σ}$.\nRight: the lanes of each state, exact values up to sign."))
LX=[412,444,476,508]; LW=12; COL=[C['e'],C['sigma'],C['w'],C['t']]; SY=['e','σ','w','t']
for i in range(4):
    s.math(LX[i],TOP-13,SY[i],size=21,color=COL[i],anchor="middle",bold=True)
s.text(LX[0]-18,TOP-13,"lanes",size=15.5,color=P['faint'],anchor="end")
# seams
for r in range(NR+1): s.line(24,SEAM[r],516,SEAM[r],color=P['rule'],w=1)
UP=[]
for r in range(NR):
    p0,p1,p2=Q[r],Q[r+1],Q[r+2]; d=1 if p2[0]>p1[0] else -1
    yin=p1[1]+L[r]*d*U; yout=p1[1]+L[r+1]*d*U
    UP.append((fx(p1[0]+d*U),fy(r,yin),fy(r,yout)))
    assert abs(abs(yin-yout)-abs(ST[r][1])*U)<1e-8                     # the upright at run U is sigma (times U)
    assert abs(L[r+1]-(p2[1]-p1[1])/(p2[0]-p1[0]))<1e-8
REG=[]
for r in range(NR):
    # register lengths in px: sigma = upright; widths over |sigma|, positive to the left
    sg=abs(ST[r][1]); f=ky*U
    v=(( Q[r+1][0]-Q[r+2][0])/sg*f, sg*f, (Q[r][0]-Q[r+2][0])/sg*f, (Q[r][0]-Q[r+1][0])/sg*f)
    n=[q*(1 if ST[r][1]>0 else -1)*f for q in ST[r]]
    assert max(abs(p-q) for p,q in zip(v,n))<1e-7 and abs(v[1]-abs(UP[r][1]-UP[r][2]))<1e-7 and abs(v[0]+v[3]-v[2])<1e-7
    REG.append(v)
print('reg',[[round(q) for q in v] for v in REG],'shadow px',[round(fx(q)) for q in xs],'H',H)
for r in range(NR):
    p1,p2=Q[r+1],Q[r+2]
    ux,ya,yb=UP[r]
    s.path(f"M{fx(p1[0]):.2f},{fy(r,p1[1]):.2f} L{ux:.2f},{ya:.2f} L{ux:.2f},{yb:.2f} Z",color=P['orangeWash'],w=.3,fill=P['orangeWash'])
    for seg in branch(a,b,ROOT-.5,xmax+.05):
        for sgn in (1,-1):
            pts=[(fx(u),fy(r,sgn*v)) for u,v in seg]; run=[]
            lim=[p for p in pts if abs(p[1]-ax(r))<=ARG.get('cl',50) or (r==0 and sgn==1)]
            s.poly(lim,color='#8f99a6',w=1.3)
# guides: each shadow through its three states
for j in range(6):
    xx=fx(Q[j][0]); r1=max(0,j-2); r2=min(NR-1,j)
    ya=SEAM[0] if j<2 else fy(r1,Q[j][1])
    yb=yW(r2) if j<=NR-1 else yE(r2)
    s.line(xx,ya,xx,yb,color=P['g3'],w=.9)
for r in range(NR):
    ux,ya,yb=UP[r]; lo,hi=max(ya,yb),min(ya,yb)
    if ARG.get('hair',1):
        s.line(ux,hi,LX[1]-LW/2,hi,color=P['line'],w=.7)
    s.line(ux if ARG.get('hair',1) else LX[0]-12,lo,516,lo,color=P['line'] if ARG.get('hair',1) else P['outline'],w=.7)
    s.line(LX[0]-LW/2-2,lo,LX[3]+LW/2+2,lo,color=P['g2'],w=1)
    for i in range(4):
        h=REG[r][i]; s.rect(LX[i]-LW/2,min(lo,lo-h),LW,abs(h),fill=COL[i])
for r in range(NR):
    p0,p1,p2=Q[r],Q[r+1],Q[r+2]; d=1 if p2[0]>p1[0] else -1
    ux,ya,yb=UP[r]; vx,vy=fx(p1[0]),fy(r,p1[1])
    if (p0[0]-p1[0])*d<0: s.line(vx,vy,ux,ya,color=P['ink'],w=1.1,dash="4 3")
    s.poly([(fx(u),fy(r,v)) for u,v in (p0,p1,p2)],color=P['ink'],w=2)
    s.line(ux,ya,ux,yb,color=C['sigma'],w=4.5)
    for (u,v,c,yy) in ((p0,p1,C['t'],yT(r)),(p0,p2,C['w'],yW(r)),(p1,p2,C['e'],yE(r))):
        A,B=sorted((fx(u[0]),fx(v[0]))); s.line(A-.45,yy,B+.45,yy,color=c,w=BW)
    for k in (r,r+1,r+2): s.dot(fx(Q[k][0]),fy(r,Q[k][1]),r=4.2,ring=1.6)
# the seam inside a shared bar is white
for r in range(1,NR):
    A,B=sorted((fx(Q[r][0]),fx(Q[r+1][0]))); s.line(A,SEAM[r],B,SEAM[r],color='white',w=1)
off={(0,0):(10,8,'start'),(0,1):(12,1,'start'),(0,2):(-8,-9,'end'),(1,1):(12,1,'start'),(1,2):(-8,-9,'end'),(1,3):(8,20,'start'),(2,2):(-8,-9,'end'),(2,3):(8,21,'start'),(2,4):(-11,-4,'end'),(3,3):(8,20,'start'),(3,4):(-9,-9,'end'),(3,5):(-8,-8,'end')}
off.update({tuple(map(int,k.split(','))):v for k,v in ARG.get('off',{}).items()})
for r in range(NR):
    for k in (r,r+1,r+2):
        dx,dy,an=off.get((r,k),(8,-8,'start')); q=Q[k]
        s.math(fx(q[0])+dx,fy(r,q[1])+dy,NM[k],size=18,anchor=an,color=P['ink'],halo=True)
SS='{'+C['sigma']+'|σ}'
for r in range(NR):
    A,B=sorted((fx(Q[r+1][0]),fx(Q[r+2][0])))
    s.math(A-7,SEAM[r+1]-4,SS+'e',size=20,color=C['e'],anchor='end',bold=True,halo=True)
    A,B=sorted((fx(Q[r][0]),fx(Q[r+1][0])))
    s.math(B+7,SEAM[r]+14.5,SS+'t',size=20,color=C['t'],bold=True)
    A,B=sorted((fx(Q[r][0]),fx(Q[r+2][0])))
    s.math(B+7,yW(r)+5,SS+'w',size=20,color=C['w'],bold=True)
    ux,ya,yb=UP[r]; so=ARG.get('so',{}).get(str(r),[(-7,11,'end'),(1,24,'end'),(-7,6,'end'),(-1,0,'end')][r])
    s.math(ux+so[0],(ya+yb)/2+so[1] if r!=3 else max(ya,yb)+14,'σ',size=20,color=C['sigma'],anchor=so[2],bold=True,halo=True)
    nm=NM[r]
    s.rich(516,SEAM[r]+21,"state of "+f"${nm}$",size=15.5,color=P['sub'],anchor='end')
# the unit run, once: on the zero line from the upright to the guide of -2P
ux,ya,yb=UP[0]; lo=max(ya,yb); gx=fx(Q[1][0])
s.path(f"M{ux:.2f},{lo:.2f} H{gx:.2f}",color=P['sub'],w=1,cap='butt'); s.line(gx,lo,gx,lo+4.5,color=P['sub'],w=1); s.line(ux,lo,ux,lo+4.5,color=P['sub'],w=1)
# the vertical unit of the same row, beside its register
vu=ky*U; X=LX[0]-LW/2-9; s.path(f"M{X-3:.2f},{lo:.2f} h6 M{X-3:.2f},{lo-vu:.2f} h6 M{X:.2f},{lo:.2f} v{-vu:.2f}",color=P['sub'],w=1,cap='butt'); s.math(X-6,lo-vu/2+5.5,'1',size=17,color=P['sub'],anchor='end')
s.math(ux+Rpx*.68,lo-5,'1',size=17,color=P['sub'],anchor='middle')
s.save('02-window')
