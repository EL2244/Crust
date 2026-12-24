# Shapes and sizes (kB) of block proofs in which every round error is at most 2^-128.
# The errors are those of Theorem 1 of notes/zero-knowledge/hiding-binary-iop.md (q = 2^192), and those of the rounds that the block proof adds.
from math import *
from functools import lru_cache
def added(L,nb):
    # -log2 of the errors of the added rounds, whose challenges take 2^191 values. The batched equation has degree below 1,700 plus
    # the number of wallet proofs, and is tested against L candidates. A sumcheck round has degree 2, and its claim is public.
    return [191-log2((1700+2**(nb-11))*L),191-log2(2)]
def errs(m,d,t,g,mprev,first,nb):
    D=2**m-1;n=t<<d;r=D/n;best=None
    for M in (3,5,8,12,20,40,100,300,1000,3000):
        A=ceil(n*sqrt(r)*(1+1/(2*M)))
        if A>=n: continue
        L=n*(A-D)//(A*A-n*D);B=8/3*n*(M+.5)**3/r
        e=[g-t*log2((A-1)/n),192-log2(B+2*L)]
        e+=[192-31-log2(L),192-nb-3-log2(L)]+added(L,nb) if first else [192-log2(L*L/2)-mprev]
        if not best or min(e)>best[0]: best=(min(e),M,L)
    return best
@lru_cache(None)
def lev(m,d,g,mprev,first,nb):
    for t in range(8,400):
        if (2**m)/(t<<d)>=.6: continue
        b=errs(m,d,t,g,mprev,first,nb)
        if b and b[0]>=128.01: return t
path=lambda d:(d//3*15+d%3*4)
def best(nb,d0,g,cap=.5):
    m0=nb+2;t0=lev(m0,d0,g,0,True,nb);enc0=(t0<<d0)*50
    @lru_cache(None)
    def rec(m,enc):
        b=(3*2**m+1+6*m,())
        for k in (2,3,4,5):
            if m-k<5: continue
            for d in range(max(m-k-7,1),m-k+4):
                t=lev(m-k,d,g,m,False,nb)
                if not t: continue
                e=(t<<d)*(3<<k)
                if e>enc*cap: continue
                x=rec(m-k,e);c=8+6*k+t*((3<<k)+path(d))+x[0]
                if c<b[0]: b=(c,((k,d,t),)+x[1])
        return b
    x=rec(m0,enc0);w=4+3+189+6*(8+nb)+12+84+192+36+t0*(50+path(d0))+x[0]
    s='%d,50,1,0,6,%d,%d,%d'%(nb,d0,t0,g)+''.join(',%d,%d,%d,%d'%(k,d,t,g) for k,d,t in x[1])
    e0=errs(m0,d0,t0,g,0,True,nb)
    return s,round((8*w+2232)/1000,1),'rate 1/%.1f'%((t0<<d0)/2**m0),'log l1 %.1f'%log2(t0<<d0),'GB first codeword %.2f'%(enc0*8/1e9),e0,'bits of batched equation %.1f, of sumcheck round %.0f'%tuple(added(e0[2],nb))
for nb in (15,17,18,21,22):
    for o in (-4,-3): print(*best(nb,nb+2+o,20))
