# K = F2[X]/(X^64+X^4+X^3+X+1), L = K[z]/(z^2+z+X^61)
def km(a,b):
    r=0
    while b:
        if b&1:r^=a
        b>>=1;a<<=1
        if a>>64:a^=(1<<64)|27
    return r
M64=(1<<64)-1
def lm(a,b):
    l=km(a&M64,b&M64);h=km(a>>64,b>>64);m=km((a^a>>64)&M64,(b^b>>64)&M64);return l^km(h,1<<61)|(m^l)<<64
def lfr(a,j):
    for _ in range(j%128):a=lm(a,a)
    return a
def inv(vs,n):  # vs: basis vectors; returns solve(x) -> coordinates (None if outside), kernel
    P={};ker=[]
    for i,v in enumerate(vs):
        c=1<<i
        while v:
            t=v.bit_length()
            if t not in P:P[t]=(v,c);break
            v^=P[t][0];c^=P[t][1]
        else:ker.append(c)
    def s(x):
        c=0
        while x:
            t=x.bit_length()
            if t not in P:return None
            x^=P[t][0];c^=P[t][1]
        return c
    return s,ker
s2,_=inv([km(1<<i,1<<i)^1<<i for i in range(64)],64)
BE=[1]
for i in range(32):BE.append(s2(BE[-1])&~1)
def cmb(B,x):
    r=0
    for i,v in enumerate(B):
        if x>>i&1:r^=v
    return r
