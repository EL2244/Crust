#!/usr/bin/env python3
"""Upper bounds, in log2, on the mean over a uniform A of the distance between the view of one attempt with band opening
and its key-free simulation, for masks of a and b bits, a cap K0 on the band and a cap K1 in the analysis of stopped attempts.
The last line is a control: the envelopes of the form with secret tests, whose known figure is -395.4.

Use: python3 ladder-band-distance.py
"""
import numpy as np, math, sys
from math import lgamma, log, log2
q=8380417; n=256
x=np.arange(1,(q-1)//2+1,dtype=np.float64); th=np.pi*x/q; sth=np.sin(th)
def dirich(W): return np.minimum(1.0,np.abs(np.sin(W*th))/(W*sth)*(1+1e-9)+1e-15)
def env(W,j): return np.minimum(1.0,j*np.sin(np.minimum(W*th/j,np.pi/2))/(W*sth)*(1+1e-9))
STEP=1e-3
def hist(phi):  # bins of log phi, upper edges
    k=np.floor(-np.log(phi)/STEP).astype(np.int64); c=np.bincount(k); idx=np.nonzero(c)[0]; return np.exp(-idx*STEP), c[idx].astype(np.float64)
def envat(W,j,r): t=math.pi*r/q; return min(1.0,j*math.sin(min(W*t/j,math.pi/2))/(W*math.sin(t))*(1+1e-9))
lC=lambda a,b:(lgamma(a+1)-lgamma(b+1)-lgamma(a-b+1))/log(2)
def ladd(a,b):
    if a<b:a,b=b,a
    return a if b==-math.inf else a+log2(1+2**(b-a))
def grow(k, e):      # log2 of (1 + 2^e)^k - 1, with no rounding of 1 + 2^e
    if e < -60: return log2(k) + e + 1e-9
    t = k * math.log1p(2.0**e) if e < 60 else k * e * log(2) + 1e-9
    return t / log(2) if t > 600 else log2(math.expm1(t))
class Phi:  # phi(x) = (1-rho) base(x)^pw + rho, optionally mixed with a two-interval part of weight chi0
    def __init__(s,W,pw,rho,H1,H2=None,chi0=0.0): s.W,s.pw,s.rho,s.H1,s.H2,s.chi0=W,pw,rho,H1,H2,chi0
    def S(s,m):
        def one(H): v,c=H; return 1+2*float(np.dot(c,((1-s.rho)*v**s.pw+s.rho)**m))
        pars=(1-s.rho)*q/s.W+s.rho*q if s.pw==2 else math.inf   # Parseval, m>=1, any set of W values
        a=one(s.H1); a=min(a,pars) if m>=1 else a
        if s.chi0==0: return a
        b=one(s.H2); b=min(b,pars) if m>=1 else b
        return (1-s.chi0)*a+s.chi0*b if m>=1 else max(a,b)
    def excess(s,m):  # log2 of S(m)-1; near 1 both parts lie under Parseval's bound, so their sums are mixed as in S, with no cap
        S=s.S(m)
        if S>1+1e-6: return log2(S-1)
        def one(H): v=np.log2(H[1])+m*np.log2((1-s.rho)*H[0]**s.pw+s.rho); return 1+v.max()+log2(np.sum(2**(v-v.max())))
        if s.chi0==0: return one(s.H1)
        return ladd(log2(1-s.chi0)+one(s.H1),log2(s.chi0)+one(s.H2)) if m>=1 and s.chi0<1 else max(one(s.H1),one(s.H2))
    def top(s,r):
        e=(1-s.chi0)*envat(s.W,1,r)**s.pw+s.chi0*envat(s.W,2,r)**s.pw
        return (1-s.rho)*e+s.rho
    def logU(s,k,fine=True):  # log2 of a bound on T(J)-1 for |J| = k
        best=grow(k,s.excess(n/k))
        if fine and k<=24:
            d=2
            while d<=128:
                if k<d:
                    b=-(-(n//d)//k); r=math.floor(q**(1-k/d)/math.sqrt(d)); 
                    if r>=1:
                        r=min(r,(q-1)//2); mt=s.top(r)
                        for lam in (0.25,0.4,0.5,0.6,0.7,0.8,0.875,0.93):
                            mm=n*(1-lam)/k
                            if mm>=1: best=min(best,lam*b*log2(mt)+k*log2(s.S(mm)))
                d*=2
        return best
def term(s,g,f,fine=True):
    ug,uf=g.logU(s,fine),f.logU(s,fine)
    tg=ladd(0,ug); tf=ladd(0,uf)
    six=6*tf+log2(1-2**(-6*tf)) if tf>1e-6 else uf+log2(6.0001)
    return lC(n,s)-5*s*log2(q)+5*tg+six
def binom_logpmf(N,p,K): k=np.arange(K+1); return np.array([lC(N,i) for i in k])+k*log2(p)+(N-k)*log2(1-p)
def first(chz,chr_,rz,rr,K0,nz=1280,nr=1536,top=700):
    # log2 E[1_cap/omega] <= sup over chi_j <= chi_max, by the monotone majorant; returns also log2 P[K>K0]
    lz=binom_logpmf(nz,chz,top) if chz>0 else np.array([0.0]); lr=binom_logpmf(nr,chr_,top)
    Xz=log2((1-rz)/rz) if chz>0 else 0; Xr=log2((1-rr)/rr)
    kz=np.arange(len(lz))[:,None]; kr=np.arange(len(lr))[None,:]
    P=lz[:,None]+lr[None,:]
    w=np.minimum(kz,K0)*Xz+np.minimum(kr,np.maximum(K0-kz,0))*Xr if Xz>=Xr else np.minimum(kr,K0)*Xr+np.minimum(kz,np.maximum(K0-kr,0))*Xz
    A=P+w; M=A.max(); c=M+log2(np.sum(2**(A-M)))
    B=np.where(kz+kr>K0,P,-1e9); M=B.max(); tail=M+log2(np.sum(2**(B-M)))
    base=-(nz*log2(1-rz) if chz>0 else 0)-nr*log2(1-rr)
    return c+base+1e-6,tail   # mass beyond 'top' is under 2^-1000 of the capped weight at our sizes
def packing(s,W,Wp,cz,cr,K,two,crmin):
    # a box of side L = q^(1-s/256)/16 holds at most one point of I_J; an opened coefficient costs the count of intervals
    L=math.ceil(q**(1-s/n)/16*(1-1e-12)); c=(L-1)//2
    if c<1: return math.inf
    st=np.arange(c+1,(q-1)//2+1,L); Mi=1+2*len(st)
    bg=2*sum((1-two)*envat(W,1,r)+two*envat(W,2,r) for r in st); bf=2*sum(envat(Wp,1,r) for r in st)
    top=700; lz=binom_logpmf(1280,cz,top) if cz>0 else np.array([0.0]); lr=binom_logpmf(1536,cr,top)
    kk=np.arange(len(lz))[:,None]+np.arange(len(lr))[None,:]; A=lz[:,None]+lr[None,:]+np.minimum(kk,K)*log2(Mi); M=A.max()
    return lC(n,s)-5*s*log2(q)+1280*log2(1+bg)+1536*log2(1+bf)+M+log2(np.sum(2**(A-M)))+1536*log2((1-crmin)/(1-cr))+1e-6
def bound(a,b,K0,K1,verbose=True,Wz=None,Wr=None):
    W=Wz or 2**a; Wp=Wr or 2**b
    Hg,Hf,Hg2=hist(dirich(W)),hist(dirich(Wp)),hist(env(W,2))
    chz=(8*(W-1)+16*196)/q; chr_=(32*(Wp-1)+6416)/q; ch0=16*(Wp-1)/q; chz0=8*(W-1)/q
    out={}
    for name,cz,cr,K,two in (("main",chz,chr_,K0,0.0),("void",0.0,ch0,K1,chz0)):
        g1=Phi(W,1,cz,Hg,Hg2,two); f1=Phi(Wp,1,cr,Hf)
        grid=[]
        for t in [2.0**(e/2) for e in range(-12,19,2)]:
            rz=min(t/W,cz) if cz>0 else 0.0; rr=min(t/Wp,cr)
            c,tail=first(cz,cr,rz if cz>0 else 0.5,rr,K); grid.append((rz,rr,c))
        c,tail=first(cz,cr,cz if cz>0 else 0.5,cr,K); grid.append((cz,cr,c))
        L1={s:min(term(s,g1,f1),packing(s,W,Wp,cz,cr,K,two,(16*(Wp-1)+6272)/q if name=='main' else cr)) for s in range(1,161)}
        L2={}
        for s in range(1,n+1):
            L2[s]=min(0.5*(c+term(s,Phi(W,2,rz,Hg,Hg2,two),Phi(Wp,2,rr,Hf),fine=False)) for rz,rr,c in grid) if s>=24 else math.inf
        per={s:min(L1.get(s,math.inf),L2[s]) for s in L2}   # each s may take either bound
        tot=-math.inf
        for s in per: tot=ladd(tot,per[s])
        worst=sorted(per,key=lambda s:-per[s])[:5]
        out[name]=(tot,tail,[(s,float(round(per[s],1)),'L1' if per[s]==L1.get(s) else 'L2') for s in worst],round(per[256],1))
    eta=ladd(ladd(out["main"][0]-1,out["void"][0]),out["void"][1])
    if verbose: print("a %d b %d K0 %d K1 %d: eta %.0f; opened views %.0f (s = %d decides, s = 256 gives %.0f); stopped views %.0f, tail %.0f; stop at most %.0f"%(a,b,K0,K1,math.ceil(eta),math.ceil(out['main'][0]),out['main'][2][0][0],math.ceil(out['main'][3]),math.ceil(out['void'][0]),math.ceil(out['void'][1]),math.ceil(out['main'][1])),flush=True)
    return eta
if __name__=="__main__":
    for row in ((15,13,120,145),(15,12,90,105),(14,13,105,132),(13,13,80,100),(15,12,130,110)): bound(*row)
    # the envelopes of the form with all tests secret must return its known figure, -395.4
    E=lambda W,j: np.minimum(W,j*np.sin(np.minimum(W*th/j,np.pi/2))/sth)
    g=np.minimum(1,(E(1048183,1)+E(393,3))/2**20); f=np.minimum(1,(E(523383,2)+E(394,4))/523776)
    Hg,Hf=hist(g),hist(f); S=lambda H,m:1+2*float(np.dot(H[1],H[0]**m)); tot=-math.inf
    for s in range(1,n+1):
        U=[]
        for H,a in ((Hg,g),(Hf,f)):
            v=S(H,n/s); u=s*log2(v)+log2(1-v**(-s)) if v>1+1e-12 else -math.inf
            if s<=4:
                bb,r=[(128,2047),(32,1448),(11,7508),(8,1024)][s-1]; u2=7*bb/8*log2(a[r-1])+s*log2(S(H,32/s)); u=min(u,u2) if u>-math.inf else u2
            U.append(u)
        tf=ladd(0,U[1]); tot=ladd(tot,lC(n,s)-5*s*log2(q)+5*ladd(0,U[0])+(6*tf+log2(1-2**(-6*tf)) if tf>1e-6 else U[1]+log2(6.0001)))
    print("control %.1f"%tot)
