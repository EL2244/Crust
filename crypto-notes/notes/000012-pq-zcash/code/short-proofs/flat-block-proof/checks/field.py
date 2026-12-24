# GF(2^128) over GF(2^32): arithmetic, dual bases, the switch, polynomials in the basis X_I.
import random
N=128;M=(1<<128)|0x87
def mul(a,b):
    r=0
    while b:
        l=b&-b; r^=a*l; b^=l
    h=r>>N
    while h: r=(r&((1<<N)-1))^h^(h<<1)^(h<<2)^(h<<7); h=r>>N
    return r
def lin(f):
    T=[]
    for by in range(16):
        bs=[f(1<<(8*by+i)) for i in range(8)];t=[0]*256
        for v in range(1,256): l=v&-v;t[v]=t[v^l]^bs[l.bit_length()-1]
        T.append(t)
    def g(x):
        r=0
        for t in T: r^=t[x&255];x>>=8
        return r
    return g
sq=lin(lambda x:mul(x,x))
def rep(f,n,x):
    for _ in range(n): x=f(x)
    return x
fQ=lin(lambda x:rep(sq,32,x))
FR={}
def fro(x,i):  # x^(2^i)
    i%=128
    if i not in FR: FR[i]=lin(lambda y:rep(sq,i,y))
    return FR[i](x)
def inv(a):
    r=1;x=a
    for _ in range(127): x=sq(x);r=mul(r,x)
    return r
Tr=lambda x:x^fQ(x)^fQ(fQ(x))^fQ(fQ(fQ(x)))
rF=lambda:random.getrandbits(128); rB=lambda:Tr(rF())
def xs(l):
    r=0
    for v in l:r^=v
    return r
dot=lambda a,b:xs(mul(x,y) for x,y in zip(a,b))
def solve(A,b):
    n=len(A);A=[r[:]+[v] for r,v in zip(A,b)]
    for c in range(n):
        p=next(r for r in range(c,n) if A[r][c]);A[c],A[p]=A[p],A[c];i=inv(A[c][c]);A[c]=[mul(i,v) for v in A[c]]
        for r in range(n):
            if r!=c and A[r][c]: f=A[r][c];A[r]=[v^mul(f,u) for v,u in zip(A[r],A[c])]
    return [r[n] for r in A]
# dual bases
th=[1,2,4,8];G4=[[Tr(mul(a,b)) for b in th] for a in th];ths=[dot(solve(G4,[int(i==j) for i in range(4)]),th) for j in range(4)]
tr2=lin(lambda x:xs(rep(sq,i,x) for i in range(128)))
rows=[sum(tr2(mul(1<<i,1<<j))<<j for j in range(128))|(1<<(128+i)) for i in range(128)]
for c in range(128):
    p=next(r for r in range(c,128) if rows[r]>>c&1);rows[c],rows[p]=rows[p],rows[c]
    for r in range(128):
        if r!=c and rows[r]>>c&1: rows[r]^=rows[c]
es=[r>>128 for r in rows]
def switch(n,lq,dual,coord,nw=3):
    phi=[rF() for _ in range(nw)];Psi=[[rF() for _ in phi] for j in range(n)]
    v=xs(dot(Psi[j],[coord(x,j) for x in phi]) for j in range(n))
    Wt=[[xs(mul(dual[j],fro(Psi[j][I],-lq*i)) for j in range(n)) for I in range(nw)] for i in range(n)]
    true=lambda:xs(fro(dot(Wt[i],phi),lq*i) for i in range(n)); assert v==true(); dl=rF();vf=v^dl;words=0
    while n>1:
        v1=xs(fro(dot(Wt[2*i+1],phi),lq*2*i) for i in range(n//2));s=rF();d1=rF();words+=1
        v=v^fro(v1,lq)^mul(s,v1);vf=vf^fro(v1^d1,lq)^mul(s,v1^d1);dl=dl^fro(d1,lq)^mul(s,d1)
        Wt=[[a^mul(fro(s,-lq*2*i),b) for a,b in zip(Wt[2*i],Wt[2*i+1])] for i in range(n//2)];lq*=2;n//=2
        assert v==true() and vf==v^dl
    return words
# polynomials, monomial basis
def pm(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if y:r[i+j]^=mul(x,y)
    return r
def pa(a,b): return [(a[i] if i<len(a) else 0)^(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))]
def ev(a,x):
    r=0
    for c in reversed(a):r=mul(r,x)^c
    return r
def cp(a,s):
    r=[0]
    for c in reversed(a):r=pa(pm(r,s),[c])
    return r
deg=lambda a:max([i for i,c in enumerate(a) if c],default=-1)
s=[[0,1]]
for _ in range(7): s.append(pa(pm(s[-1],s[-1]),s[-1]))
def XI(I):
    r=[1]
    for b in range(8):
        if I>>b&1:r=pm(r,s[b])
    return r
X=[XI(I) for I in range(128)]
fromX=lambda c:__import__('functools').reduce(pa,[[mul(v,u) for u in X[I]] for I,v in enumerate(c)],[0])
def toX(a):
    a=a[:];c=[0]*(deg(a)+1)
    for I in range(deg(a),-1,-1):
        c[I]=a[I];a=pa(a,[mul(c[I],u) for u in X[I]])
    return c
def eq(y,u):
    r=1
    for b,v in enumerate(y):r=mul(r,v if u>>b&1 else v^1)
    return r
def md(a,m):
    a=a[:];n=len(m)-1
    for i in range(len(a)-1,n-1,-1):
        c=a[i]
        if c:
            for j,v in enumerate(m):a[i-n+j]^=mul(c,v)
    return a[:n]
