# Field facts that hiding and completeness of the BLAKE3 row use, for E = k[z]/(z^2+z+x^61), k = GF(2)[x]/(x^64+x^4+x^3+x+1)
M=(1<<64)|0x1b
def km(a,b):
    r=0
    while b:
        if b&1:r^=a
        b>>=1;a<<=1
        if a>>64:a^=M
    return r
def pm(a,m):
    while a.bit_length()>=m.bit_length(): a^=m<<(a.bit_length()-m.bit_length())
    return a
def g(a,b):
    while b: a,b=b,pm(a,b)
    return a
x=2
for i in range(32): x=km(x,x)
x32=x
for i in range(32): x=km(x,x)
print('k a field:',x==2 and g(M,x32^2)==1)
t=0;y=1<<61
for i in range(64): t^=y;y=km(y,y)
print('Tr_k(x^61) =',t)
L=(1<<64)-1
def mul(a,b):
    a0,a1,b0,b1=a&L,a>>64,b&L,b>>64; h=km(a1,b1)
    return (km(a0,b0)^km(h,1<<61))|((km(a0,b1)^km(a1,b0)^h)<<64)
def fr(a,n):
    for _ in range(n): a=mul(a,a)
    return a
def solver(c):
    p={}
    for i,v in enumerate(c):
        u=1<<i
        while v:
            h=v.bit_length()
            if h not in p: p[h]=(v,u);break
            u^=p[h][1];v^=p[h][0]
    def s(y):
        u=0
        while y:
            h=y.bit_length()
            if h not in p: return None
            u^=p[h][1];y^=p[h][0]
        return u
    return s,len(p)
s,_=solver([mul(1<<i,1<<i)^(1<<i) for i in range(128)])
B=[1]
for i in range(32): B.append(s(B[-1])&~1)
print('Cantor b_0..b_32 in k, rank',all(b>>64==0 for b in B),solver(B)[1])
T=[B[1<<i] for i in range(6)]+[1<<64]
print('t_i^(q_i) = t_i + 1:',all(fr(T[i],1<<i)==T[i]^1 for i in range(7)))
be=[1];du=[1]
for t in T: be+=[mul(v,t) for v in be]; du=[mul(v,t^1) for v in du]+du
tr=[]
for i in range(128):
    a=1<<i;r=0
    for _ in range(128): r^=a;a=mul(a,a)
    tr.append(r)
TR=sum(r<<i for i,r in enumerate(tr)); assert all(r<2 for r in tr)
print('beta rank',solver(be)[1],'dual:',all((bin(mul(du[i],be[j])&TR).count('1')&1)==(i==j) for i in range(128) for j in range(128)))
z=1<<64; iv=1;a=z^1
for _ in range(127): a=mul(a,a);iv=mul(iv,a)
T6=mul(z,iv); print('ind rank',solver([mul(T6^1,1<<l) for l in range(64)]+[mul(T6,1<<l) for l in range(64)])[1])
# s_j(om(x)) = om(x>>j), s = Y^2+Y: degree of N_c is c
om=lambda v:__import__('functools').reduce(lambda r,i:r^(B[i] if v>>i&1 else 0),range(17),0)
print('om(x)^2+om(x) = om(x>>1):',all(mul(om(v),om(v))^om(v)==om(v>>1) for v in [1<<i for i in range(17)]))
