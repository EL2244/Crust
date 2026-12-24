#!/usr/bin/env python3
# The 128-bit shapes of section I: certificates for Lemma 7, round errors of Theorem 1 in exact rationals,
# verifier hash calls and proof bytes. Then the constants of Lemma 1, the bounds of Theorem 2
# and the prover's hash calls.
from fractions import Fraction as Fr
from math import isqrt, log2, ceil
q=2**192
def lg(x):
    x=Fr(x); s=x.numerator.bit_length()-x.denominator.bit_length(); return -(s+log2(float(x/Fr(2)**s)))
def ok(n,D,A,l,m,b,H):  # the inequality that defines a certificate, summed term by term
    return sum(max(m*A-D*j,0)*max(H+1-l*j,0) for j in range(b+1))>n*sum((m-k)*max(H+1-l*k,0) for k in range(m))
def bound(n,D,A,l,b,H): return ((A-D)*((2*b-1)*H+l*(n-D-1)*b)+(n-D)*(l*b+H*(1+4*D*b)))//(A-D)
def cert(n,D,A,l):
    f=lambda m:(lambda c,B:(B+1)*c-D*B*(B+1)//2-n*m*(m+1)//2)(m*A,(m*A-1)//D)
    hi=1
    while f(hi)<=0: hi+=1
    best=None
    for fr in range(100,260,2):
        m=max(hi,hi*fr//100); c=m*A; b=(c-1)//D
        s0=(b+1)*c-D*b*(b+1)//2; s1=c*b*(b+1)//2-D*b*(b+1)*(2*b+1)//6
        e0=n*m*(m+1)//2; e1=n*(m-1)*m*(m+1)//6
        if s0<=e0: continue
        H=max(l*b,l*m,l*(s1-e1)//(s0-e0)); E=bound(n,D,A,l,b,H)
        if not best or E<best[0]: best=(E,m,b,H)
    assert ok(n,D,A,l,*best[1:]); return best
def thr(n,D,M):
    x=n*D*(2*M+1)**2; r=isqrt(x); r+=r*r<x; return -(-r//(2*M))
def Ht(d):
    z,h=1<<d,0
    while z>1: z=(z+2)//3;h+=1
    return h
# h, kap, nr are upsilon, kappa, n_w, and lv lists (k,d,t,g) per level. The threshold A is ceil(sqrt(nD)(1+1/2M)).
# Given largest, A is then raised for as long as the query round keeps that many bits.
def shape(name,h,kap,nr,lv,M=512,largest=None):
    tau=h+kap; nu=tau+12; m=16+h; P=[]
    for l,(k,d,t,g) in enumerate(lv):
        m-=k; ml=m-4 if l==0 else m; N=104<<(ml-7); n=t<<d; D=N-1; A=thr(n,D,M)
        if largest:
            while Fr(A,n)**t/2**g<Fr(999,1000*2**largest): A+=1
        P.append(dict(n=n,D=D,A=A,L=n*(A-D)//(A*A-n*D),c=cert(n,D,A,1),m=ml,len=104<<(m+k-7)))
    p=P[0];L0=p['L'];cc=cert(p['n'],p['D'],p['A'],255); mu=7+tau
    r=[('rho',Fr(L0*2**nr,q)),('wire rounds',Fr(2*L0,q)),('alpha1',Fr(4*L0,q)),('keys',L0*(Fr(2**mu,2**64)**3+Fr(2**13,q))),('gamma',Fr(7*L0,q)),('z',Fr(16*cc[0]+765*L0,q))]
    if kap: r.append(('shared',Fr(16*p['c'][0]+3*L0,q)))
    r.append(('cubic',Fr(3*L0,q)))
    for l,(k,d,t,g) in enumerate(lv):
        x=P[l]
        if l: r+=[(f'zeta{l}',Fr(x['L']*(x['L']-1)//2*(x['len']-1),q)),(f'fold{l}',Fr(x['c'][0]+2*x['L'],q))]
        r.append((f'query{l}',(Fr(x['A']-1,x['n'])**t+Fr(((16 if l==0 else 1)*t+1)*(P[l+1]['L'] if l+1<len(lv) else 1),q))/2**g))
    print(name+': nu',nu,'degree-255 bound and certificate (B,m,b,h)',cc,round(log2(cc[0]),2))
    for x in P: print('  ',x,round(log2(x['c'][0]),2))
    print('  ',[(a,round(lg(b),2)) for a,b in r],'min',round(min(lg(b) for a,b in r),2))
    # bytes and calls of the proof format
    msgs=[32+64]+[48]*nr+[72]+[48]*(nu+6)+[24,168,765*24]+[24+120]+[120]*(tau-1)+[72]*16+[72]
    calls=sum(ceil(x/64) for x in msgs)+3; by=sum(msgs)-64; front=calls; per=[]
    for l,(k,d,t,g) in enumerate(lv):
        leaf=(2048<<kap) if l==0 else 24<<k
        c=t*(leaf//64+Ht(d))+(t+1)//2+ceil(t/(4*(64//d))); b=t*(leaf+64*Ht(d))
        if l+1<len(lv): c2=2+lv[l+1][0]; b2=64+48*lv[l+1][0]
        else: nf=P[l]['D']+1; c2=ceil((24*nf+8)/64)+P[l]['m']; b2=24*nf+8+48*P[l]['m']
        per.append((c,b,c2,b2,leaf,Ht(d))); calls+=c+c2; by+=b+b2
    print('   front calls',front,'front bytes',sum(msgs)-64,per,'calls',calls,'bytes',by)
T=[(4,8,216,15),(4,9,56,14),(4,7,41,12)]
shape('112 wallet proofs',3,2,21,[(0,8,214,17)]+T)
shape('56 wallet proofs',3,1,20,[(0,8,214,17)]+T)
shape('14 wallet proofs',2,0,18,[(0,9,109,16),(4,9,110,14),(4,9,47,14)])
shape('22 grinding bits at level 0',3,2,21,[(0,8,210,22)]+T)
# the embedding of Lemma 1, in the AES field
def mul(a,b,m=8,p=0x11b):
    r=0
    while b:
        if b&1:r^=a
        b>>=1;a<<=1
        if a>>m&1:a^=p
    return r
def tr(x,mu=mul):
    s=0
    for _ in range(8): s^=x;x=mu(x,x)
    return s
v=[2,0x10,0x4d,0x5e]
print('products',{(i,j):hex(mul(v[i],v[j])) for i in range(4) for j in range(i,4)})
lam=[[l for l in range(256) if all(tr(mul(l,mul(v[a],v[b])))==(a==b==i) for a in range(4) for b in range(a,4))] for i in range(4)]
print('lambda',[[hex(x) for x in l] for l in lam],'masks',[hex(sum(tr(mul(l[0],1<<b))<<b for b in range(8))) for l in lam])
# a second such embedding, with GF(256) inside GF(2^64): the constants of ../../shared/cell-prototype/prover/src/wide.rs
km=lambda a,b:mul(a,b,64,(1<<64)|0x1b)
RV=[0xa181e7d66f5ff795,0xb973d466f5c9d0ca,0x5eed70a1716ac784,0x461f4311ebfce0da];TH=[0xb78381df676d4d1b,0xfd6b7ae67ee16d1b,0xb91a0f2e9713ec10,0xb91a0f2e9713ec11]
def p256(x):
    for _ in range(8):x=km(x,x)
    return x
print('basis in GF(2^64) ok',RV[0]^RV[1]^RV[2]^RV[3]==1 and all(p256(x)==x for x in RV+TH) and all(tr(km(TH[i],km(RV[a],RV[b])),km)==(a==b==i) for i in range(4) for a in range(4) for b in range(4)))
# log2 of the query counts at which the classical and the quantum bound of Theorem 2 reach 1, for N round errors of 2^-e added up
def reach(F):
    lo,hi=0,200
    for _ in range(60):
        mid=(lo+hi)/2
        if F(2.0**mid)>1:hi=mid
        else:lo=mid
    return lo
for e,N in ((128,1),(148,1),(128,112),(128,1024)):
    x=N*2.0**-e
    print('round error 2^-%d, N = %d: classical bound reaches 1 at %.2f, quantum at %.2f'%(e,N,reach(lambda Q:Q*x+Q*Q/2.0**257),reach(lambda Q:10*Q*Q*(x+Q/2.0**256))))
# the honest prover's calls for the main shape outside its transcript, with grinding at its mean
def nodes(d):
    z,s=1<<d,0
    while z>1: z=(z+2)//3;s+=z
    return s
lv=[(0,8,214,17)]+T
parts=[sum((t<<d)*((2048<<2) if l==0 else 24<<k)//64 for l,(k,d,t,g) in enumerate(lv)),sum(t*nodes(d)+(t+1)//2 for k,d,t,g in lv),sum(2**g for k,d,t,g in lv)]
print('prover, main shape: leaves %d, trees and roots %d, mean grinding %d, in all %d = 2^%.1f'%(*parts,sum(parts),log2(sum(parts))))
