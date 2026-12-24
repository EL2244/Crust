import itertools, random, math
from collections import Counter, defaultdict
# Hidden position b*K(a) over GF(2^m): exact worst collision, and distance under leakage
m=5; P=0b100101; v=2; deg=2
def mul(x,y):
    r=0
    while y:
        if y&1: r^=x
        y>>=1; x<<=1
        if x>>m&1: x^=P
    return r
T=[[mul(x,y) for y in range(1<<m)] for x in range(1<<m)]
def ev(K,a):
    r=0
    for c in K: r=T[r^c][a]
    return r
keys=list(itertools.product(range(1<<m),repeat=deg))
E=[[ev(K,a) for a in range(1<<m)] for K in keys]
worst=max(sum(1 for a in range(1<<m) for b in range(1<<m) if T[b][E[i][a]]>>(m-v)==0) for i in range(1,len(keys)))/4**m
print("collision",worst,"bound",deg/2**m+2**-v)
def sd(leak):
    cls=defaultdict(list)
    for i in range(len(keys)): cls[leak(i)].append(i)
    s=0
    for idx in cls.values():
        for a in range(1<<m):
            ca=Counter(E[i][a] for i in idx)
            for b in range(1<<m):
                c=[0]*(1<<v)
                for y,n in ca.items(): c[T[b][y]>>(m-v)]+=n
                s+=sum(abs(x-len(idx)/(1<<v)) for x in c)/2
    return s/len(keys)/4**m
random.seed(1)
for l in (2,4,5,6):
    eta=deg/2**m*2**v; bd=.5*math.sqrt(eta+2**(v-(m*deg-l)))
    rnd=[random.randrange(1<<l) for _ in keys]
    print("leak",l,"low bits",round(sd(lambda i:i&((1<<l)-1)),4),"K(1)",round(sd(lambda i:(E[i][1]|(E[i][2]<<m))&((1<<l)-1)),4),"random",round(sd(lambda i:rnd[i]),4),"bound",round(bd,4))
# counting step: proofs of L bits, N=2^d sources of 2*lam bits, d<=lam, y=ceil((L+lam+1)/lam)
n=bad=0
for lam in range(2,40):
    for L in (0,1,lam-1,lam,3*lam+1,lam*lam):
        for d in range(lam+1):
            y=-(-(L+lam+1)//lam); n+=1
            bad+= L+1+d*y-2*lam*y>-lam or (y-1)*lam>L+lam
print("count violations",bad,"of",n)
