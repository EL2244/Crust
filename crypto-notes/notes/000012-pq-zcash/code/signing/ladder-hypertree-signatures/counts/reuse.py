"""Sampled first and second moments of the bottom cover probability against the first-moment bound, and the distribution of bits left in a coded ladder after r patterns."""
import numpy as np, math
from math import comb, log2
rng=np.random.default_rng(1)
# sampling of the cover probability after r paths, exact per sample
def chi(r,L,w=4):
    s=rng.integers(0,4,(r,L)); W=4**w; x=np.zeros(W); x[0]=1; win=np.zeros(r,int)
    for j in range(L):
        win=(win*4+s[:,j])%W; o=np.zeros(W,bool); o[win]=1
        g=x.reshape(4,W//4).sum(0); x=np.repeat(g,4)*o/4
    return x.sum()
lP=lambda r,L,w=4:min(0,log2(r)-2*w+(L-w)*log2(.25+.75*(r-1)/4**w))
for r in (16,24,32,48,64):
    v=np.array([chi(r,75) for _ in range(6000)])
    print('sampled',r,round(log2(v.mean()),2),round(lP(r,75),2),round(log2((v*v).mean()),2),round(2*lP(r,75),2),flush=True)
# bits left after r patterns; median of the best of n ladders
b=[1,2]+[4]*11; W=[4,4,8]+[16]*10
from collections import defaultdict
for r in range(2,9):
    D={0.0:1.0}
    for x,y in zip(b,W):
        d={x:1.}
        for _ in range(r-1):
            e=defaultdict(float)
            for u,q in d.items():
                for k in range(min(x,y-u)+1): e[u+k]+=q*comb(y-u,k)*comb(u,x-k)/comb(y,x)
            d=e
        N=defaultdict(float)
        for a,p in D.items():
            for u,q in d.items(): N[round(a-log2(math.perm(u,x)/y**x),2)]+=p*q
        D=N
    ks=np.array(sorted(D));ps=np.array([D[k] for k in ks]);c=np.cumsum(ps);ks=ks+2
    q=lambda t:ks[np.searchsorted(c,t)]
    print('r',r,'mean',round(-log2((ps*2.**-ks).sum()),1),'median',round(q(.5),2),'best',round(ks[0],2),'p(best)',round(log2(ps[0]),1),[(n,float(round(q(1-.5**(1/n)),2))) for n in(8,32,1024,2**15,2**20)])
