# Bytes of a deep-pin opening that ends the seal, by grid search: symbols of L bits, extension field of lam bits, two projected rows,
# the round errors of ../../short-proofs/deep-pin and the seal's prices; mean sibling digests.
import os,sys
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../short-proofs/deep-pin'))
from math import log2,ceil
from sizes import pin,t0of,qb
from size_model import sib,calls,mk
eta=2
def ev(p,w,B,n,L,k1,k2,full=False):
    lam=p.lam;tgt=lam+.5;D=lam//L;k=k1*k2;r=ceil(2**w/(k*L));col=r*L//8;gz=ceil(.5+log2(2*k1-3+D))
    left=2**B-n*(calls(p,col)+col/16*log2(k)*.035)-p.u*2**(gz+2.2)
    if left<=0 or 8*k>n or n>2**L: return
    G=log2(left/p.u)-2.2;q0=1;best=None
    while qb(n,k,q0)<tgt-G: q0+=1
    for q in range(q0,min(q0+2+q0//5,k)):
        lo,hi=k,5*k
        while hi-lo>1:
            m=(lo+hi)//2
            if qb(n,m,q)>=tgt-G: lo=m
            else: hi=m
        a=lo+1;t0=t0of(n,k,L,eta,a,lam)
        if not t0: continue
        x=pin(n,k,L,eta,a,t0,r,lam,full)
        if x[1]>=D: continue
        t=max(t0,ceil((x[0]+tgt)/L));g=max(0,tgt-qb(n,a-1,q))
        by=((t+eta*(k-1-q)+2*k1-1-D+D*(k2-1)+q*r)*L+p.sig*(1+sib(n,q))+g+gz+3.2)/8
        if best is None or by<best[0]: best=(by,n,L,k1,k2,t,t0,a,r,q,round(g,1))
    return best
def opt(j):
    lam,w,B=j;p=mk(lam,'c');best=None
    for L in(32,64):
        D=lam//L;seen=set()
        for i in range(110):
            k0=int(40*1.04**i)
            if not .3<k0*k0*L*L*3.4/(2**w*L*lam/24)<3: continue
            for u in{max(1,int((D*k0/2)**.5/D)+d) for d in(0,1)}:
                k1=u*D;k2=k0//k1
                if k2<1 or (k1,k2) in seen: continue
                seen.add((k1,k2))
                for n in[c<<h for h in range(B-16,B-4) for c in(4,5,6,7)]:
                    x=ev(p,w,B,n,L,k1,k2)
                    if x and (best is None or x[0]<best[0]): best=x
    x=ev(p,w,B,*best[1:5],full=True)
    return '%d %d %d %d | '%(lam,w,B,ceil(x[0]))+' '.join(map(str,x[1:]))
if __name__=='__main__':
    from multiprocessing import Pool
    print('# error bits, log witness bits, log budget, bytes | n L k1 k2 t t0 a r q, bits ground at the queries')
    for l in Pool().imap(opt,[(lam,w,B) for lam in(128,256) for w in range(17,23) for B in(30,34,38,42)]): print(l,flush=True)
