# unchecked keyword reads: bytes of box/keywords.c and the best shape (blocks a mask S; bins k and cap z for words, then for tags)
from math import sqrt, ceil, lgamma, exp, log
from functools import lru_cache
@lru_cache(None)
def sur(n,k,cap):
    m=n/k; return 36*k*sum((x-cap)*exp(x*log(m)-m-lgamma(x+1)) for x in range(cap+1,cap+int(9*sqrt(m))+9))
def tab(n,k,z,Q):
    T=3*Q; m=n/k; cap=round(m+z*sqrt(m)); W=36*(3*cap+T-1); lb=26 if k*T<6e4 else 27
    return k*T*(lb+16)/8+2*W+72+11*sur(n,k,cap),-(-W//32)*32
def best(r,tags,nck,Ss):
    o=[]
    for S in Ss:
        key=513024 if nck else 25600+(2*S-1)*22016; t=[]
        for n,Q in ((2520*r,16),(504*r,136))[:1+tags]:
            t.append(sorted((b+x/4+x*3.625/S,b,x,k,z) for k in range(32,2049,16) for z in (1.6,1.8,2,2.2,2.4,2.6,2.8,3,3.2) for b,x in [tab(n,k,z,Q)])[:25])
        if not tags: t.append([(0,0,0,0,0)])
        o.append(min((key+p[1]+q[1]+(p[2]+q[2])/4+7424*ceil(ceil((p[2]+q[2])/2048)/S),S,p[3],p[4],q[3],q[4]) for p in t[0] for q in t[1]))
    return min(o)
for nck in (0,1):
    for tags in (0,1):
        for r in (10,100):
            x=best(r,tags,nck,(1,) if nck else (1,2,3,4,5,6)); print('levelled' if nck else 'circular','tags',tags,'rate',r,'bytes',round(x[0]),'shape',*x[1:4+2*tags])
