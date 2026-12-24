# Size and cost primitives of the block proof: columns, Merkle siblings, list sizes, fold counts.
# Costs are in arbitrary units, and serve only to compare formats at equal proving effort. The model assumes one hash call per
# 88 bytes of a column and one more for the tree, and that a call costs as much as encoding about 110 bytes, a grinding try about 120.
import math
from functools import lru_cache
lg=math.log2; Q=128
def col(cb): return cb*0.245e-6+27e-6*(math.ceil(cb/88)+1)   # cost of a column: coding and hash calls
HG=30e-6   # cost of a grinding try
def sib(t,N):   # expected siblings and distinct leaves for t uniform openings
    lv=[];w=N
    while w>1: lv.append(w); w/=2
    lv.append(1); tc=[x*(1-(1-1/x)**t) if x>1 else 1 for x in lv]
    return sum(2*tc[i+1]-tc[i] for i in range(len(tc)-1)),tc[0]
def LC(a,b): return (math.lgamma(a+1)-math.lgamma(b+1)-math.lgamma(a-b+1))/math.log(2)
def lst(N,k,A): return 1 if 2*A>=N+k else N*(A-k+1)/(A*A-N*(k-1))
def opts(reg,k,N,R,lam,lvl0):
    # yields (A/N, fold ground bits, extra words)
    o=[]
    if reg=='U':   # half the distance: N bad coins for any number of rows (after 2020/654)
        a=(N+k)/2/N; o.append((a,max(0,math.ceil(lg(N+2)+lam-Q)),0))
    if reg=='P':   # cube-root radius, interleaved code
        r=(k-1)/N
        for e in (1,2,3,4,5,6,7,8):
            eta=r/2**e; s=r+eta
            if s>=.9: continue
            a=s**(1/3); E=N*(1-s**.5)/eta+2/(eta*(a-s**.5))+2*lst(N,k,a*N)
            o.append((a,max(0,math.ceil(lg(E)+lam-Q)),0 if lvl0 else 1))
    if reg=='O':   # levels with values and slopes
        for gf in range(11,22):
            a=math.sqrt(k/N)*1.011+R*1.15/2**gf
            if a<.9: o.append((a,max(0,gf+lam-Q),((R+3)+(3 if lvl0 else 0))*(R+1)))
    return o
@lru_cache(None)
def sp(k,n,fb,gq,lam,nb):   # last level on seeded polynomial multipliers
    best=None
    for rh in range(2,120):
        lo=k+3*rh-2; f=lambda a: rh*(fb-128)+LC(n,k+2*rh-1)-LC(a-rh,k+rh-1)<=-lam+8
        hi=min(12*k,n-1)
        if lo>hi or not f(hi): continue
        while lo<hi:
            m=(lo+hi)//2
            if f(m): hi=m
            else: lo=m+1
        t=math.ceil((lam-gq)/-lg((lo-1)/n)+1e-4); s,u=sib(t,n); c=16*(2*k+rh-1)+u*(16<<fb)+nb*(s+1)+32*fb
        if not best or c<best[0]: best=(c,t,rh)
    return best
def par(l):   # Pareto front in (cost, bytes)
    l.sort(key=lambda x:(x[0],x[1])); o=[]
    for x in l:
        if not o or x[1]<o[-1][1]-60: o.append(x)
    return o
