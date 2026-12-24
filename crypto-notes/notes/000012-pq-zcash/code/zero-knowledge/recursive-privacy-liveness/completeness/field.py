# K=GF(2^16), F=K[Y]/(Y^3+Y+1), Cantor basis, tables and coins for the scaled models
import random,collections
P=0x1100B
EXP=[0]*131070;LOG=[0]*65536
v=1
for i in range(65535):
    EXP[i]=EXP[i+65535]=v;LOG[v]=i;v<<=1
    if v>>16:v^=P
def km(a,b):return EXP[LOG[a]+LOG[b]] if a and b else 0
M=65535
def m(a,b):
    if not a or not b:return 0
    if a==1:return b
    if b==1:return a
    a0,a1,a2=a&M,a>>16&M,a>>32;b0,b1,b2=b&M,b>>16&M,b>>32
    c3=km(a1,b2)^km(a2,b1);c4=km(a2,b2)
    return (km(a0,b0)^c3)|(km(a0,b1)^km(a1,b0)^c3^c4)<<16|(km(a0,b2)^km(a1,b1)^km(a2,b0)^c4)<<32
def pw(a,e):
    r=1
    while e:
        if e&1:r=m(r,a)
        a=m(a,a);e>>=1
    return r
def inv(a):
    if a==0:raise ZeroDivisionError
    return pw(a,2**48-2)
def fr(a,n):
    for _ in range(n):a=m(a,a)
    return a
Y=1<<16
B=[1]
rt={km(x,x)^x:x for x in range(0,65536,2)}
for i in range(15):B.append(rt[B[-1]])
def om(a):
    r=0;i=0
    while a:
        if a&1:r^=B[i]
        a>>=1;i+=1
    return r
def sg(j,x):
    for _ in range(j):x=m(x,x)^x
    return x
def ten(ps):
    t=[1]
    for a,b in ps:t=[m(x,a) for x in t]+[m(x,b) for x in t]
    return t
def eq(r):return ten([(1^x,x) for x in r])
def Xv(n,x):return ten([(1,sg(j,x)) for j in range(n)])
def ip(a,b):
    r=0
    for x,y in zip(a,b):
        if x and y:r^=m(x,y)
    return r
def hat(f,x):return ip(f,Xv(max(1,(len(f)-1).bit_length()),x))
def xs(l):
    r=0
    for x in l:r^=x
    return r
def pr(l):
    r=1
    for x in l:r=m(r,x)
    return r
def Lg(j,z):return [m(sg(j,z),inv(z^om(i))) for i in range(1<<j)]
def Lp(j,z):
    for i in range(1<<j):
        if z==om(i):return [int(t==i) for t in range(1<<j)]
    return Lg(j,z)
def solve(A,b):
    n=len(A);A=[r[:]+[x] for r,x in zip(A,b)]
    for c in range(n):
        p=next(r for r in range(c,n) if A[r][c]);A[c],A[p]=A[p],A[c];iv=inv(A[c][c]);A[c]=[m(x,iv) for x in A[c]]
        for r in range(n):
            if r!=c and A[r][c]:
                t=A[r][c];A[r]=[x^m(t,y) for x,y in zip(A[r],A[c])]
    return [r[n] for r in A]
def mono(vals,pts):return solve([[pw(p,e) for e in range(len(pts))] for p in pts],vals)
def interX(vals):  # values at om(0..2^n-1) -> X coefficients
    n=len(vals).bit_length()-1
    def rec(v,j,off):
        if j==0:return v
        h=len(v)//2;lo=rec(v[:h],j-1,off);hi=rec(v[h:],j-1,off^B[j-1]);s=sg(j-1,off)
        f1=[a^b for a,b in zip(lo,hi)];return [a^m(s,b) for a,b in zip(lo,f1)]+f1
    return rec(vals,n,0)
def fb(t,bit,y):  # fold table on a bit by eq
    s=1<<bit;return [t[i]^m(y,t[i]^t[i|s]) for i in range(len(t)) if not i&s]
R=random.Random()
rF=lambda:R.getrandbits(48)
rK=lambda:R.getrandbits(16)
EDGE=[0.3]
CT=[0];FO={};BAR=[]
def coin(bar=lambda c:False,K=False):  # coin number i takes the value FO[i] if set and not barred; else an edge value with chance EDGE
    i=CT[0];CT[0]+=1
    if i in FO:
        if not bar(FO[i]):return FO[i]
        BAR.append(i)
    while 1:
        c=(R.choice([0,1,0,1,om(R.randrange(64)),rK()]+([] if K else [Y,Y^1,1<<32,rK()<<32])) if R.random()<EDGE[0] else (rK() if K else rF()))
        if not bar(c):return c
def sumh(ps,bit):  # h0,h2 of sum of products
    s=1<<bit;h0=h2=0
    for a,b in ps:
        for i in range(len(a)):
            if not i&s:h0^=m(a[i],b[i]);h2^=m(a[i]^a[i|s],b[i]^b[i|s])
    return h0,h2
def forced(name,go,st):  # force every st-th coin to 0, then to 1, at each offset
    FO.clear();BAR.clear();CT[0]=0;go(0);n=CT[0];res=collections.Counter()
    for a in range(st):
        for val in(0,1):
            FO.clear();FO.update({i:val for i in range(a,n,st)});CT[0]=0
            try:res[go(a+7)]+=1
            except ZeroDivisionError:res['division by zero']+=1
    FO.clear();print(name,'forced coins',n,'stride',st,dict(res),'barred',len(BAR),flush=True)
