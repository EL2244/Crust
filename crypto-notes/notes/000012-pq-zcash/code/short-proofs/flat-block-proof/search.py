#!/usr/bin/env python3
# search.py LAM places slots T [NBY] : shapes that pass rounds.py, least bytes at model time T (Lagrange, level by level). Computed.
import sys; from rounds import *; from functools import lru_cache
lam,pl,sl=map(int,sys.argv[1:4]);TT=float(sys.argv[4]);NBY=float(sys.argv[5]) if len(sys.argv)>5 else 32
ln=8;k0=sl//16*(-(-pl>>10))<<9
while k0>>9>2<<ln: ln+=1
G0=1<<ln+6
@lru_cache(None)
def leastn(w,lm,H,t,gq,gf,t3,gz,G):
    k=H<<lm;f=lambda n:inner(lam,w,lm,H,n*G,t,gq,gf,t3,gz);lo=max(1,int((k+(4<<lm))*4**((lam-gq)/t))//G-1);hi=lo+1
    while not f(hi):
        lo=hi;hi+=max(1,hi//40)
        if hi*G>1.6*(k+(4<<lm))*4**((lam-gq)/t)+G: return None
    while hi-lo>1:
        m=(lo+hi)//2
        if f(m): hi=m
        else: lo=m
    return hi*G
def lev(l,w,lm,H,LM,cells):
    k=H<<lm;R=cl(w);G=G0 if not l else 1<<cl(k);np_=R+3+3*(l==0);best=None
    def cost(s):
        t,gq,gf,t3,gz=s;n=leastn(w,lm,H,t,gq,gf,t3,gz,G)
        if not n or n>1<<28: return 1e18,0,0,0
        sb,u=sib(t,n);by=32+u*16*w+NBY*sb+nb(gq)+32*(R+lm)+16*H+(32 if l else 0)+16*np_*(R+1)+64*t3+(R+1)*nb(gf)+nb(gz)
        tm=n*tcol(w,k,l)+33e-9*(2**gq+(R+1)*2**gf+2**gz+(l==0)*1100*2**(lam-128))+np_*cells*.2e-9*(3 if l else 1)+k*(4*t3*1e-9+8*log2(k)*.6e-9);return by+LM*tm,by,tm,n
    g=max(14,min(26,round(log2(500/LM/33e-9))));t=min(range(14,90),key=lambda t:t*(16*w+600)+LM*k*1.07*4**((lam-g)/t)*tcol(w,k,l));s=(t,g,lam-116,9,lam-119);c=cost(s)
    while 1:
        o=[(cost(x),x) for x in [tuple(a+b for a,b in zip(s,d)) for d in ((1,0,0,0,0),(-1,0,0,0,0),(0,1,0,0,0),(0,-1,0,0,0),(-1,1,0,0,0),(1,-1,0,0,0),(0,0,1,0,0),(0,0,-1,0,0),(0,0,0,0,1),(0,0,0,0,-1),(0,0,0,-1,0),(0,0,0,-1,2),(0,0,0,-1,4),(0,0,0,1,-2))] if x[1]<=26 and x[4]<22]
        m=min(o)
        if m[0][0]>=c[0]-.5: return c[:3]+(((w,lm,H,c[3])+s,),)
        c,s=m
@lru_cache(None)
def lastp(w,lm,H,n,t,gq):
    x=last(lam,w,lm,H,n,t,gq);return x and (x['p'],x['gz'])
def lst(cells,LM):
    def cost(s):
        lm,H,t,gq,a=s;k=H<<lm;w=-(-cells//(4*k));G=1<<cl(k);n=-(-int(a*k/20*2**((lam-gq)/t))//G)*G
        if w>64 or w<3 or n>1<<26 or k>3000: return 1e18,0,0,0
        x=lastp(w,lm,H,n,t,gq)
        if not x: return 1e18,0,0,0
        sb,u=sib(t,n);by=64+u*16*w+NBY*sb+nb(gq)+32*(cl(w)+lm)+16*(H+x[0]+(1<<lm))+4*(k-1)+nb(x[1]);tm=n*tcol(w,k,1)+33e-9*2**gq+w*x[0]*(k+G)*1e-9;return by+LM*tm,by,tm,(w,lm,H,n,t,gq)
    k=(cells*6.5)**.5;lm=4 if k<800 else 5;g=max(14,round(log2(120/LM/33e-9)));c,s=min((cost(x),x) for x in [(lm,round(k/2**lm),t,g,a) for t in range(9,20) for a in (34,40,46)])
    while 1:
        o=[(cost(x),x) for x in [tuple(a+b for a,b in zip(s,d)) for d in ((0,1,0,0,0),(0,-1,0,0,0),(0,2,0,0,0),(0,-2,0,0,0),(0,4,0,0,0),(0,-4,0,0,0),(0,0,1,0,-2),(0,0,-1,0,2),(0,0,1,0,0),(0,0,-1,0,0),(0,0,0,1,0),(0,0,0,-1,0),(0,0,0,0,1),(0,0,0,0,-1),(0,0,-1,1,1))]]
        m=min(o)
        if m[0][0]>=c[0]-.5: return c[:3]+((c[3],),)
        c,s=m
add=lambda a,b:(a[0]+b[0],a[1]+b[1],a[2]+b[2],a[3]+b[3])
def up(cells,LM):
    o=[lst(cells,LM)] if cells<450000 else []
    if cells>150000:
        for w in (11,16):
            for H0 in (32,64):
                lm=max(3,int(log2(cells/(4*w*H0))));H=-(-cells//(4*w<<lm));o.append(add(lev(1,w,lm,H,LM,cells),lst((H+4<<lm)+E-1,LM)))
    return min(o)
def best(LM):
    o=[]
    for H0 in (40,80):
        lm=max(9,int(log2(k0/H0)));H=-(-k0>>lm);o.append(add(lev(0,16,lm,H,LM,64*k0),up((H+4<<lm)+E-1,LM)))
    return min(o)
lo,hi=3500/TT,36000/TT;b=a=None
for i in range(5):
    LM=(lo*hi)**.5;r=best(LM)
    if r[2]>TT: lo=LM;a=r
    else: hi=LM;b=r
ib=b[1]+(a[1]-b[1])*(TT-b[2])/(a[2]-b[2]) if a else b[1]
from itertools import product      # fill: best listed shape at or under T among neighbours
def near(l,s,la):
    if la:
        w,lm,H,n,t,gq=s;G=1<<cl(H<<lm);A=n*2**((gq-lam)/t)
        return [x for x in {(w,lm,H,-(-int(A*f*2**((lam-g)/u))//G)*G,u,g) for u in (t-1,t,t+1) for g in (gq,gq+1) for f in (1,1.05 if u<t else .95)} if lastp(*x)]
    w,lm,H,n,t,gq,gf,t3,gz=s;G=G0 if not l else 1<<cl(H<<lm)-4
    return [(w,lm,H,m,u,g,f,t3,gz) for u in range(t-2,t+2) for g in (gq-1,gq,gq+1) for f in (gf-1,gf,gf+1) for m in [leastn(w,lm,H,u,g,f,t3,gz,G)] if m]
def one(S,l,x): y=tower(lam,k0,S[:l]+(x,)+S[l+1:],None,0,NBY,l);return y[0],y[1],x
best_=None
for S in {b[3],(a or b)[3]}:
    for c in product(*[[one(S,l,x) for x in near(l,s,l==len(S)-1)+[s]] for l,s in enumerate(S)]):
        B,T=sum(x[0] for x in c),sum(x[1] for x in c)
        if T<=TT and (not best_ or B<best_[0]): best_=(B,T,tuple(x[2] for x in c))
B,T,nd=tower(lam,k0,best_[2],None,0,NBY);print(*sys.argv[1:],'k0',k0,'B %d s %.3f interp %d nodes %d'%(B,T,ib,nd),' '.join(','.join(map(str,x)) for x in best_[2]),flush=True)
