#!/usr/bin/env python3
# list_test_bound.py : errors of the projected-quotient test (sample round: pairs and split terms; projection round; last round), rounded upward
# usage: list_test_bound.py n k a L D eta wp l_pin l_proj pack=0|1 [iid=0|1|2] [Dp=D] [p=least] [t0=least] [strata=n1,n2,..]
#   iid: 0 samples in trace classes; 1 independent in K, V rejects Tr=0; 2 independent, one trace bit fixed
#   Q=2^L, |K|=2^(LD), wp = w' (number of exponents), l_pin, l_proj = bits wanted BEFORE grinding (lam - ground bits)
#   classes A_j: b=ceil lg(p+1) trace bits, b-1 bits for j<2^(b-1) with j+2^(b-1)>p
import sys
from decimal import Decimal as Dc, Context, ROUND_CEILING, ROUND_FLOOR, MAX_EMAX, MIN_EMIN
U=Context(prec=40,rounding=ROUND_CEILING,Emax=MAX_EMAX,Emin=MIN_EMIN); Lo=Context(prec=40,rounding=ROUND_FLOOR,Emax=MAX_EMAX,Emin=MIN_EMIN)
def pw(c,x,e):
    r=Dc(1)
    while e:
        if e&1: r=c.multiply(r,x)
        x=c.multiply(x,x); e>>=1
    return r
def bits(x): return float(-(x.ln(Context(prec=30,Emax=MAX_EMAX,Emin=MIN_EMIN)))/Dc(2).ln(Context(prec=30))) if x>0 else float('inf')
def two(c,e): return pw(c,Dc(2),e) if e>=0 else c.divide(Dc(1),pw(Lo if c is U else U,Dc(2),-e))
def classes(p,kap):
    b=p.bit_length(); h=1<<(b-1); big=sum(1 for j in range(1,h) if j+h>p)
    return [(big,kap-b+1),(p-big,kap-b)]          # (count, lg size)
class Cert:
    def __init__(s,n,k,a,L,D,eta,wp,l1,Dp=None,t0=None,pack=0,iid=0):
        s.iid=iid; s.pack=pack; th=2*D*D-D-1 if pack else 2*D-2
        s.n,s.k,s.a,s.L,s.D,s.eta,s.wp=n,k,a,L,D,eta,wp; d=s.d=k-1; m=a-d; Q=1<<L; Dp=Dp or D
        assert n<=Q**eta and m>=1 and a<=n
        fu=[Dc(1)];fl=[Dc(1)];Cn=[Dc(1)]
        for i in range(1,a+2): fu.append(U.multiply(fu[-1],i)); fl.append(Lo.multiply(fl[-1],i)); Cn.append(U.divide(U.multiply(Cn[-1],max(n-i+1,0)),i))
        iC=lambda x,y:U.divide(U.multiply(fu[y],fu[x-y]),fl[x])      # upper bound of 1/C(x,y)
        x=U.divide(n,Q**eta); e=s.e=U.add(1,U.add(x,U.multiply(x,x)))  # e^x <= 1+x+x^2 on [0,1]
        Qp=[Dc(1)];Qm=[Dc(1)]
        for i in range(2*m+200): Qp.append(U.multiply(Qp[-1],Q))
        for i in range(eta*(m+2)+2): Qm.append(U.divide(Qm[-1],Q))
        s.lmu,s.lal=l1+1,l1+3; mu=two(U,-s.lmu); cap=eta>1      # mu=2^-lmu, alpha=2^-lal, tau = mu (eta>1) or e
        s.om=U.multiply(two(U,s.lmu-eta*L*D),e) if cap else two(U,-eta*L*D)
        s.s0=min([t for t in range(D) if eta*L*(t+1)>=l1+5]+[D-1])
        rest=U.add(U.add(two(U,-s.lal),mu),U.multiply(two(U,-eta*L*min(Dp,s.s0+1)),e))
        ev=lambda t:U.add(rest,U.multiply(U.multiply(Qm[eta*t],Cn[d+t]),iC(a-t,d)))
        if t0 is None: t0=next((t for t in range(1,m+1) if ev(t)<=two(Lo,-l1)),None)
        s.t0=t0
        if t0 is None: return
        s.proj=ev(t0); nu=[Dc(1)]
        for u in range(1,t0): nu.append(U.divide(U.multiply(nu[-1],n),u))
        s.R=[]
        for t in range(t0):
            r=Dc(0)
            for u in range(t0-t):
                mp=min(2*t+1,m-u); j=2*t+2-mp; ph=Dc(1) if j==1 else U.divide(Qp[j],Q-1)
                wt=U.multiply(U.multiply(Qm[eta*(t+u)],nu[u]),e)
                r=U.add(r,U.multiply(U.multiply(U.multiply(ph,Cn[d+mp]),iC(a-u,d+mp)),min(wt,mu) if cap else wt))
            s.R.append(r)
        s.S=[U.multiply(U.multiply(Cn[d+r],iC(a-r,d)),Qp[(2-eta)*r] if eta<=2 else Qm[(eta-2)*r]) for r in range(t0)]
        s.S2=[]   # (m', term) ; X = 3r-m'+th+1 >= r
        for r in range(min(t0,m-1)):
            mq=min(m,2*r+th+1); X=3*r-mq+th+1-eta*r
            s.S2.append((mq,U.multiply(U.multiply(U.multiply(Cn[d+mq],iC(a-r-2,m-mq)),Qp[X] if X>=0 else Qm[-X]),mq*(mq+1)//2+1)))
        s.fu=U.divide(Q,Q-1)
    def pin(s,p):
        kap=s.L*s.D; cl=classes(p,kap); tot=sum(c<<l for c,l in cl); den=two(U,-sum(c*l for c,l in cl))
        E=lambda de,c:U.multiply(pw(U,U.divide(U.add(de,U.multiply(c,tot)),p),p),den)
        if s.iid:
            sz=1<<(kap-s.iid+1); E=lambda de,c:pw(U,U.add(U.divide(2*de+s.D*(p-1),2*sz),c),p); E2=lambda mq:E(mq,U.divide(s.wp,1<<kap))
        else:
            def E2(mq):
                r=Dc(1)
                for c,l in cl: r=U.multiply(r,pw(U,U.add(U.divide(mq,1<<l),U.divide(s.wp,1<<kap)),c))
                return r
        c0=U.divide(s.wp-1,1<<kap); d,t0=s.d,s.t0; sm=lambda v:__import__('functools').reduce(U.add,v,Dc(0))
        # blocks of s: E is increasing in its first argument
        g=max(1,t0//24); bl=[(min(i+g,t0)-1,sm(s.R[i:i+g])) for i in range(0,t0,g)]; c=U.add(c0,s.om); ca={}
        A=Dc(0)
        for x,r in bl:
            for y,t in bl:
                if x+y not in ca: ca[x+y]=E(d+x+y,c)
                A=U.add(A,U.multiply(U.multiply(r,t),ca[x+y]))
        E2c=__import__('functools').lru_cache(None)(E2); B=Dc(0); f=U.multiply(p+1,pw(U,s.fu,p+2))
        for i in range(0,len(s.S2),g):   # per block of rho the smaller of two bounds on the split term
            z=s.S2[i:i+g]; B=U.add(B,min(U.multiply(U.multiply(sm(s.S[i:i+g]),E(min(i+g,t0)-1,c0)),s.n*(s.n-1)//2),U.multiply(sm(U.multiply(x[1],E2c(x[0])) for x in z),f)))
        return U.multiply(A,two(U,2*s.lmu)),U.multiply(B,two(U,s.lal))
    def least(s,l0):
        ok=lambda p:U.add(*s.pin(p))<=two(Lo,-l0); lo,hi=0,1
        while not ok(hi): lo,hi=hi,2*hi
        while hi-lo>1:
            mid=(lo+hi)//2
            if ok(mid): hi=mid
            else: lo=mid
        return hi
def last(a,st):
    r=Dc(1)
    for x in st: r=U.divide(U.multiply(r,a-1),len(st)*x)
    return r
if __name__=='__main__':
    v=[x for x in sys.argv[1:] if '=' not in x]; o=dict(x.split('=') for x in sys.argv[1:] if '=' in x)
    n,k,a,L,D,eta,wp,l0,l1=map(int,v); g=lambda x:int(o[x]) if x in o else None
    c=Cert(n,k,a,L,D,eta,wp,l1,g('Dp'),g('t0'),int(o['pack']),g('iid') or 0)   # pack= is required
    if c.t0 is None: sys.exit('no t0: a too small')
    p=g('p') or c.least(l0); A,B=c.pin(p)
    print(f"t0 {c.t0} p {p} s0 {c.s0} pin {bits(U.add(A,B)):.2f} (pairs {bits(A):.1f}, split {bits(B):.1f}) proj {bits(c.proj):.2f} pin bits/k {p*L*D/k:.2f}"+(f" last {bits(last(a,list(map(int,o['strata'].split(','))))):.2f}" if 'strata' in o else ''))
