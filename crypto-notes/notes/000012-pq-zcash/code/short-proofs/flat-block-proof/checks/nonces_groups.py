# Identities: (1) nonce codec on an ideal function; (2) copies of the last group.
import random
from fractions import Fraction as Fr
R=random.Random(8);O={}
def H(st,i,n,g):   # ideal answer: new state, ground bits zero?, coins valid?
    if (st,i,n) not in O: O[st,i,n]=(R.getrandbits(64),R.getrandbits(g)==0,R.random()>.2)
    return O[st,i,n]
def P(st,G):
    b=[];N=[]
    for i,g in enumerate(G):
        n=0
        while not(H(st,i,n,g)[1] and H(st,i,n,g)[2]): n+=1
        assert n<1<<g+8;N.append(n);st=H(st,i,n,g)[0];b+=[1]*(n>>g-1)+[0]+[n>>j&1 for j in range(6,g-1)]
    return b+[0]*(-len(b)%8),N,st
def V(st,G,b):
    p=0;T=0;N=[]
    for i,g in enumerate(G):
        a=0
        while 1:
            if p==len(b): return None,T,N
            p+=1
            if not b[p-1]: break
            a+=1
        if a>511 or p+max(0,g-7)>len(b): return None,T,N
        a<<=g-1
        for j in range(6,g-1): a|=b[p]<<j;p+=1
        for n in range(a,a+min(1<<g-1,64)):
            T+=1;x=H(st,i,n,g)
            if x[1] and x[2]: break
        else: return None,T,N
        st=x[0];N.append(n)
    return (st if (p+7)//8*8==len(b) and not any(b[p:]) else None),T,N
ok=same=mut=acc=0
for s in range(300):
    G=[R.choice((4,5,6,7,8,9)) for _ in range(12)];b,N,st=P(s,G);v,T,M=V(s,G,b);ok+=v==st and M==N;assert T<=64*12
    for c in [b[:i]+[1-b[i]]+b[i+1:] for i in range(len(b))]+[b+[0]*8,b[:-8]]:
        v,T,M=V(s,G,c);mut+=1;acc+=v is not None;same+=v==st;assert T<=64*12
print('codec: honest',ok,'of 300; changed streams',mut,'decode to some chain',acc,'to the same last state',same)
# completeness: (1-x)^(2^(g+8)) <= exp(-256) with x = 2^-g (1-c 2^-64), as ln(1-x) <= -x - x^2/2
kept=all((lambda x:2**(g+8)*(x+x*x/2)>=256)(Fr(1,2**g)*(1-Fr(500,2**64))) for g in range(4,31));assert kept;print('e^-256 kept:',kept)
# groups over GF(2^128)
def mul(a,b):
    r=0
    while b:
        if b&1:r^=a
        a<<=1;b>>=1
        if a>>128:a^=(1<<128)|0x87
    return r
def eq(r):
    t=[1]
    for x in r: t=[mul(a,1^x) for a in t]+[mul(a,x) for a in t]
    return t
up=lambda n:-(-n//128)*128 if n>64 else 64 if n>32 else n
for n,N in ((48,33),(80,75),(96,81),(192,129),(912,910),(912,769),(640,640)):
    m=up(n);L=(m-1).bit_length();src=lambda i:i if i<n else n-16+i%16;rec=lambda i:min(src(i),N-1)
    pub=[R.getrandbits(128) for _ in range(N)];W=[pub[min(i,N-1)] for i in range(n)]   # row: word = public word
    r=[R.getrandbits(128) for _ in range(L)];e=eq(r);lo,hi=eq(r[:4]),eq(r[4:]);top=hi[:n//16]
    for u in range(n//16,m//16): top[-1]^=hi[u]
    X=lambda v:__import__('functools').reduce(int.__xor__,v,0)
    a=X(mul(e[i],W[src(i)]) for i in range(m));b=X(mul(mul(top[i//16],lo[i%16]),W[i]) for i in range(n));T=e[:m]
    for i in range(N,m): T[rec(i)]^=T[i]
    c=X(mul(T[i],pub[i]) for i in range(N))
    assert a==b and a==c and top[-1]!=0;print(n,N,m,'Psi adds',a==b,'records add',a==c,'last top weight nonzero',top[-1]!=0)
