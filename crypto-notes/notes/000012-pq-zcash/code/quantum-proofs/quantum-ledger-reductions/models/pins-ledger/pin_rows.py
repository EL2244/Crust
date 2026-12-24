#!/usr/bin/env python3
# (1) the Add tied on low bits only, exhaustive at 5 of 8 bits, with and without zero fill; (2) a pin as five equations over the tower, weights by 72 products
import random
pre=lambda z,n=8:sum((bin(z&((1<<i)-1)).count('1')&1)<<i for i in range(n))
def sols(U): return {(u,p,(u^p^pre(z))&31) for u in range(U) for p in range(32) for z in range(256) if (u^pre(z))&(p^pre(z))==z}
a=sols(32);print('zero fill: solutions',len(a),'all true',all(s==(u+p)%32 for u,p,s in a),'one value a (pad, sum)',len({(p,s) for u,p,s in a})==len(a))
b=sols(64);print('no zero fill: one value a (pad, sum)',len({(p,s) for u,p,s in b})==len(b))
def m8(a,b):
    r=0
    while b:
        if b&1:r^=a
        b>>=1;a<<=1
        if a&256:a^=0x11b
    return r
def mul(a,b,l=4):
    if l==0:return m8(a,b)
    h=4<<l;M=(1<<h)-1;a0,a1,b0,b1=a&M,a>>h,b&M,b>>h;t=mul(a1,b1,l-1);c=0x21 if l==1 else 1<<(h//2)
    return (mul(a0,b0,l-1)^t)|(mul(a0,b1,l-1)^mul(a1,b0,l-1)^mul(t,c,l-1))<<h
r=random.Random(2);x=r.getrandbits(64);y=x
for _ in range(64): y=mul(y,y,3)
z=x
for _ in range(32): z=mul(z,z,3)
print('low 8 bytes: closed',mul(x,r.getrandbits(64))<1<<64,'x^(2^64)=x',y==x,'x^(2^32)!=x',z!=x,'zeta_(64+z)',all(mul(1<<64,1<<i)==1<<64+i for i in range(64)))
mu=[r.getrandbits(64) for _ in range(16)];k=[r.getrandbits(64) for _ in range(8)];pi=[r.getrandbits(64) for _ in range(9)];la=[r.getrandbits(128) for _ in range(5)]
X=lambda v:__import__('functools').reduce(int.__xor__,v,0)
t=[pi[i]^X(mul(mu[i-j+7],k[j],3) for j in range(8)) for i in range(9)];w=[mul(la[i//2],1<<64*(i&1)) for i in range(9)]
W=[X(mul(w[i],mu[i-j+7]) for i in range(9)) for j in range(8)]
print('weights agree',X(mul(w[i],t[i]^pi[i]) for i in range(9))==X(mul(W[j],k[j]) for j in range(8)))
