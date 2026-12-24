
# the map: hemisphere chart of the plane (sigma:t:e); exact parametrisations of every zero curve; orders checked by the group law over Q
from kit import *
import numpy as np, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
from fractions import Fraction as Q
c=.8
r3=np.radians
NT=np.array([np.cos(r3(150)),.5]); NE=np.array([np.cos(r3(30)),.5]); MI=np.linalg.inv(np.array([NT,NE]))
def disc(s,t,e):
    s,t,e=(np.asarray(v,float) for v in (s,t,e)); zx=MI[0,0]*t+MI[0,1]*e; zy=MI[1,0]*t+MI[1,1]*e
    n=np.sqrt(zx**2+zy**2+(c*s)**2); sg=np.where(s<0,-1,1); return sg*zx/n, sg*zy/n
def inv(X,Y): return np.sqrt(np.maximum(1-X*X-Y*Y,0))/c, X*NT[0]+Y*NT[1], X*NE[0]+Y*NE[1]
def V(s,t,e):
    w=e+t; u=w*w; e2=e*e; t2=t*t; G=s*e; F=G-u; H=t2*F; tp=F*F; sp=e2*G; wp=H-sp; ep=wp-tp
    return dict(s=s,t=t,e=e,w=w,u=u,e2=e2,t2=t2,G=G,F=F,H=H,tp=tp,sp=sp,wp=wp,ep=ep,c10=s*e*(t-e)-t*t*w)
# parametrised zero curves, (s,t,e) with a rational parameter
def pF(m): return m*m, m-1, 1+0*m                        # e=1, w=m
def p10(m): return m*m*(m+1), m*(m-1), m-1               # e=1,t=m scaled by (t-e)
def p12(t,sg,root): F=(t+1)*((t-1)+sg*root)/2; return F+(t+1)**2, t, 1+0*t
# ---- exact checks
def curve(s,t,e):
    L=(e+s+2*t)/Q(2); x1=(L*L-2*s*t)/3; y1=s*t*t/Q(2); a=(3*s*t*t*(s-L)-9*x1*x1)/3; b=y1*y1-x1**3-a*x1
    return a,b,(x1+s*t, s*t*(s+e+t)/Q(2))
def add(P,R,a):
    if P is None: return R
    if R is None: return P
    if P[0]==R[0]:
        if P[1]+R[1]==0: return None
        l=(3*P[0]**2+a)/(2*P[1])
    else: l=(R[1]-P[1])/(R[0]-P[0])
    x=l*l-P[0]-R[0]; return x,l*(P[0]-x)-P[1]
def order(s,t,e,n=30):
    a,b,P=curve(Q(s),Q(t),Q(e)); assert P[1]**2==P[0]**3+a*P[0]+b and 4*a**3+27*b*b!=0
    R=P;k=1
    while R is not None and k<n: R=add(R,P,a);k+=1
    return k
claims=[]
for m in (Q(7,2),Q(5),Q(-2),Q(-9,4),Q(1,3)):
    z=V(*pF(m)); assert z['F']==0; assert order(*pF(m))==8
    z=V(*p10(m)); assert z['c10']==0 and z['wp']==0; assert order(*p10(m))==10
    assert V(m,m+1,-m-1)['w']==0 and order(m,m+1,-m-1)==5
    assert order(m,m+3,0)==6
for k in (Q(2),Q(3),Q(5,2),Q(-3),Q(-4)):
    for sg in (1,-1):
        t=1+k+1/k; z=p12(t,sg,k-1/k); assert V(*z)['ep']==0; assert order(*z)==12
claims.append('orders 5, 6, 8, 10, 12: exact group law over Q at 5 to 10 points of each zero curve')
import random
for _ in range(200):
    s,t,e=(Q(random.randrange(-50,50)) for _ in range(3)); z=V(s,t,e); assert z['wp']==z['w']*z['c10']
    assert z['sp']==z['s']*z['e']**3 and z['H']==z['t']**2*z['F']
claims.append("w′ = w·(σe(t−e) − t²w): line and cubic")
def ring(s,t,e,k):  # place of 2P
    z=V(Q(s),Q(t),Q(e)); return z['sp'],z['tp'],z['ep']
def terrain(key,n=260,levels=(0,.2,.4,.6,.8)):
    """nested regions {Z>=lev*max}, as svg path data in disc coordinates (scaled later)"""
    x=np.linspace(-1.03,1.03,n); X,Y=np.meshgrid(x,x); R=np.hypot(X,Y); k=np.minimum(1,.99999/np.maximum(R,1e-9)); 
    Z=V(*inv(X*k,Y*k))[key]; M=Z[R<=1].max(); Z=Z/M; out=[]
    for lv in levels:
        fig=plt.figure(); cs=plt.contourf(x,x,Z,levels=[lv if lv>0 else 0,1e9]); P=[]
        for pth in cs.get_paths(): P+= [q for q in pth.to_polygons(closed_only=True) if len(q)>3]
        plt.close(fig); out.append(P)
    return out
