#!/usr/bin/env python3
# identities.py : identities of step H (folded-row-per-level.md), at the real fields, honest prover
import random
from functools import reduce
rnd=random.Random(5); M=(1<<64)|0x1b
def km(a,b):
    r=0
    while b:
        if b&1: r^=a
        b>>=1; a<<=1
        if a>>64: a^=M
    return r
def kp(a,e):
    r=1
    while e:
        if e&1: r=km(r,a)
        a=km(a,a); e>>=1
    return r
ki=lambda a:kp(a,2**64-2)
def solve(c):  # x^2+x=c over K by linear algebra
    rows=[(km(1<<i,1<<i)^(1<<i),1<<i) for i in range(64)]; piv={}
    for v,t in rows:
        while v:
            h=v.bit_length()-1
            if h in piv: v^=piv[h][0]; t^=piv[h][1]
            else: piv[h]=(v,t); break
    x=0
    while c:
        h=c.bit_length()-1; c^=piv[h][0]; x^=piv[h][1]
    return x
be=[1]
for i in range(63): be.append(solve(be[-1]))
def tr(a):
    s=0
    for _ in range(64): s^=a; a=km(a,a)
    return s
def fm(a,b):
    c=[0]*5
    for i in range(3):
        for j in range(3): c[i+j]^=km(a[i],b[j])
    return (c[0]^c[3],c[1]^c[3]^c[4],c[2]^c[4])
fa=lambda a,b:tuple(x^y for x,y in zip(a,b)); K=lambda x:(x,0,0); Z=(0,0,0); O=(1,0,0)
def ff(a,n):
    for _ in range(n): a=fm(a,a)
    return a
rk=lambda:rnd.getrandbits(64); rf=lambda:(rk(),rk(),rk())
def fsum(l):
    s=Z
    for x in l: s=fa(s,x)
    return s
def gen():   # a uniform element whose word 2 has trace 1
    w=rf(); return (w[0],w[1],km(w[2],w[2])^w[2]^be[63])
def sig(x,n):
    s=[x]
    for _ in range(n-1): s.append(fa(fm(s[-1],s[-1]),s[-1]))
    return s
def X(x,n):  # X_p(x), p<n
    t=[O]; s=x
    while len(t)<n: t+= [fm(u,s) for u in t]; s=fa(fm(s,s),s)
    return t[:n]
om=lambda x:reduce(lambda a,b:a^b,[be[i] for i in range(64) if x>>i&1],0)
ev=lambda f,x:fsum(fm(a,b) for a,b in zip(f,X(x,len(f))))
def coords(z,v):  # v = c0+c1 z+c2 z^2
    z2=fm(z,z); d=ki(km(z[1],z2[2])^km(z[2],z2[1])); c1=km(d,km(v[1],z2[2])^km(v[2],z2[1])); c2=km(d,km(z[1],v[2])^km(z[2],v[1])); return (v[0]^km(c1,z[0])^km(c2,z2[0]),c1,c2)
def pol(c,y): return fa(K(c[0]),fa(fm(K(c[1]),y),fm(K(c[2]),fm(y,y))))
def mp(z): a=coords(z,fm(z,fm(z,z))); return lambda y:fa(fm(y,fm(y,y)),pol(a,y))
def intt(v):  # novel basis coefficients from values on omega(0..n-1), over K
    n=len(v); v=v[:]; lgn=n.bit_length()-1
    for l in range(lgn):
        h=1<<l
        for j in range(0,n,2*h):
            w=om(j>>l)
            for i in range(j,j+h): v[i+h]^=v[i]; v[i]^=km(w,v[i+h])
    return v
def eq(r,n):
    t=[O]
    for x in r: t=[fm(u,fa(O,x)) for u in t]+[fm(u,x) for u in t]
    return t
ok={}
def rec(n,b): ok.setdefault(n,[0,0]); ok[n][0]+=bool(b); ok[n][1]+=1
rec('Tr(b63)=1',tr(be[63])==1); rec('Tr(b_i)=0,i<63',all(tr(be[i])==0 for i in range(63)))
for _ in range(12):
    y=gen(); rec('outside K',ff(y,64)!=y)
th=[O,(0,1,0),(0,0,1)]
for lm,k in [(1,6),(2,12),(2,8),(3,8),(3,16)]:
    mu=1<<lm; c,e=3,4; N=k+c*mu+e-1; n=1<<(N).bit_length(); f=[rf() for _ in range(k)]; kp_=-(-k//mu)*mu; fp=f+[Z]*(kp_-k)
    t0=[rf() for _ in range(lm)]; E0=eq(t0,mu); h=[fsum(fm(E0[u],fp[u+mu*j]) for u in range(mu)) for j in range(kp_//mu)]
    z0=gen(); m0=mp(z0); Zs=[rf() for _ in range(e)]; cz=[coords(z0,t) for t in th]
    def Wv(x,vals):
        y=sig(x,lm+1)[lm]; xs=X(x,e); s=Z
        for a in range(3):
            za=fsum(fm(K(fm(Zs[l],th[a])[0]),xs[l]) for l in range(e)); s=fa(s,fm(fa(pol(cz[a],y),fm(m0(y),za)),vals[a]))
        return s
    rows=[[K(v[a]) for v in f] for a in range(3)]; W=lambda x:Wv(x,[ev(r,x) for r in rows])
    vals=[W(K(om(x)))[0] for x in range(n)]; G=intt(vals)
    rec('deg G < N',not any(G[N:])); rec('top cell used',G[N-1]!=0)
    G=G[:N+(-N)%(2*mu)]; GF=[K(g) for g in G]; n2=len(G)
    Phi=lambda t,z:[fm(a,b) for b in X(z,n2//mu) for a in eq(t,mu)]; dot=lambda a,b:fsum(fm(x,y) for x,y in zip(a,b))
    hz=ev(h,z0); rec('Phi(G)=h(zeta)',dot(Phi(t0,z0),GF)==hz)
    c0=gen(); rec('G(chi)=psi(chi).pi',ev(GF,c0)==W(c0))
for k,v in ok.items(): print(k,v)
