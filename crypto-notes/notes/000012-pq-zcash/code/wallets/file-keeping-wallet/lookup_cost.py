# Bytes and server work of a private batch lookup (ring degree 2,048, one hint a table), as a function of table shape.
# A 'print' is a short index entry, a 'need' is one record asked for, and a 'file' is an epoch tree (a closed epoch's values, sorted).
# A cost is a pair (bytes, server seconds); shapes minimise bytes + WEIGHT * seconds.
from math import ceil,floor,log,log2,sqrt,exp,lgamma
from functools import lru_cache
E=307200                      # seconds an epoch: 4,096 blocks of 75 s
EP=86400/E                    # epochs a day
Y=102.7                       # epochs a year
HEADERS=1152*1500             # header bytes a day, 1,500 a header (assumed)
WEIGHT=1e5; SCAN,PACK=.082e-6,1.2e-3   # bytes that a server second is worth; assumed server seconds per row of a column block, and per column block. They only steer the choice of table shape
KEY=98304                     # key bytes a pass
FILL=[(i+.5)/4 for i in range(4)]      # fill of the open epoch, four sample points
score=lambda x:x[0]+WEIGHT*x[1]
add=lambda *x:tuple(map(sum,zip((0,0),*x)))
mul=lambda k,x:(k*x[0],k*x[1])
pow2=lambda u:1<<(ceil(u)-1).bit_length()
f3=lambda x:float('%.3g'%x)
mb=lambda x:('%.2f' if x<.995e6 else '%.1f' if x<19.95e6 else '%.0f')%(x/1e6)
@lru_cache(None)
def tail(mu,lam=30):
    "least sampled k with Pr[Poisson(mu) > k] <= 2^-lam (normal bound for large mu)"
    if mu>200: return ceil(mu+6.1*sqrt(mu)+7)
    k=int(mu); t=lambda k:sum(exp(-mu+j*log(max(mu,1e-300))-lgamma(j+1)) for j in range(k+1,k+60+int(4*sqrt(mu))))
    while t(k)>2**-lam: k+=max(1,int(sqrt(mu)/8))
    return k
@lru_cache(None)
def table(c,l,mx,g,P):
    "c records of mean l and at most mx bytes, g needs a pass, P passes on one hint -> (bytes, seconds, bytes a pass, shape)"
    N,RM=2048,321536; ch=max(1,floor(c*(l+2)*g/(RM*64*N)))
    while ch<5000:
        b=None
        for K in range(1,65):
            m=K*N//g//32*32; np=0
            if m>32768: break
            while 1:
                p=m-32*np; u=-1 if p<mx+6 else c/ch/floor(p/(l+2))*1.01+1
                if u<0 or u/2**np<=512 or 32*(np+1)>m/8 or p-32<mx+6: break
                np+=1
            if u<0: continue
            if mx>l+1: u=max(u,c/ch*(l+2)/(p-l/2))
            if u>RM: continue
            R=ceil(max(u,32768)/N)*N; ps=R*3.375+KEY+K*3072
            x=(ch*(4*K*N+4*u+32*u/2**np+P*ps),ch*P*K*(R*SCAN+PACK),ch*ps,dict(chunks=ch,blocks=K,entry=m,path=np,used=ceil(u),entries=R,needs=g,passes=P))
            if not b or score(x)<score(b): b=x
        if b: return b
        if mx*g>60*N: return (9e99,0,0,0)
        ch+=max(1,ch//50)
    return (9e99,0,0,0)
def runs(N,L,a):
    "a sorted file of N words cut into runs of 4^a leaves with siblings (L node bytes a level) -> (runs, bytes a run)"
    return N/3/4**a, 72+32*(3*4**a+1)+L*max(max(0,ceil(log(N/3,4))-1)+1-a,0)
def read(k,N,L,q,q2=0):
    """one table. k: 'look' (L-byte prints in buckets), 'kv' (keyed records), 'get' (records by place), 'file' (gaps in a sorted file, clear router of 8 B a run).
    q needs, then a second round of q2 needs on the same hint"""
    Gs=(1,2,4,8,16,32,64); P=lambda g:ceil(q/g)+ceil(q2/g)
    if k=='look': return min((table(f3(max(N/a,1)),32+L*a,round(32+L*(a+6*sqrt(a)+4)),g,P(g)) for a in(8,16,32,64,128) for g in Gs),key=score)
    if k=='file':
        c=[]
        for a in(1,2,3,4):
            n,l=runs(N,L,a); n=max(n,1); c+=[(x[0]+8*n,)+x[1:] for x in(table(f3(n),l,l,g,P(g)) for g in Gs[:5])]
        return min(c,key=score)
    l=round(L)+(32 if k=='get' else 0)
    return min((table(f3(N),l,l,g,P(g)) for g in Gs),key=score)
@lru_cache(None)
def _one(k,N,L,q,q2):
    x=min(read(k,N,L,q,q2),(N*(32 if k=='file' else L),0),key=score)   # or the whole table in clear
    if len(x)>2: USED[k,N,L,q,q2]=x
    return x
USED={}   # the private reads priced so far, with their shapes
def reads(rs,again=False):
    "a list of reads (k, N, L, q); again: each is asked twice on one hint"
    return add(*[_one(k,f3(N),round(L),q,q*again) for k,N,L,q in rs if N>0 and q>0])
def reads_frac(rs):
    "as reads; a read with q < 1 happens with chance 1 - exp(-q)"
    return add(reads([x[:3]+(ceil(x[3]),) for x in rs if x[3]>=1]),*[mul(1-exp(-x[3]),reads([x[:3]+(1,)])) for x in rs if 0<x[3]<1])
