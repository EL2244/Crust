#!/usr/bin/env python3
# Round errors of the listed shapes, with the agreement bound B from an integer certificate; exact rationals.
from fractions import Fraction as Fr
from math import isqrt, log2
q=2**192
def lg(x):
    x=Fr(x); s=x.numerator.bit_length()-x.denominator.bit_length(); return -(s+log2(float(x/Fr(2)**s)))
def ok(n,D,A,m,b,H):
    c=m*A
    s0=(b+1)*c-D*b*(b+1)//2; s1=c*b*(b+1)//2-D*b*(b+1)*(2*b+1)//6
    e0=n*m*(m+1)//2; e1=n*(m-1)*m*(m+1)//6
    return D*b<=c and H>=max(b,m) and (H+1)*s0-s1>(H+1)*e0-e1
def bound(n,D,A,b,H): return (H*((A-D)*2*b+(n-D)*(1+4*D*b))+b*((A-D)*(n-D)+(n-D)))//(A-D)
def cert(n,D,A):
    f=lambda m:(lambda c,B:(B+1)*c-D*B*(B+1)//2-n*m*(m+1)//2)(m*A,(m*A-1)//D)
    hi=1
    while f(hi)<=0: hi*=2
    lo=hi//2
    while lo+1<hi:
        mid=(lo+hi)//2
        if f(mid)>0: hi=mid
        else: lo=mid
    best=None
    for fr in range(100,260,4):
        m=max(hi,hi*fr//100); c=m*A; b=(c-1)//D
        s0=(b+1)*c-D*b*(b+1)//2; s1=c*b*(b+1)//2-D*b*(b+1)*(2*b+1)//6
        e0=n*m*(m+1)//2; e1=n*(m-1)*m*(m+1)//6
        if s0<=e0: continue
        H=max(b,m,(s1-e1)//(s0-e0)); assert ok(n,D,A,m,b,H)
        E=bound(n,D,A,b,H)
        if not best or E<best[0]: best=(E,m,b,H)
    return best
def thr(n,D,M):
    x=n*D*(2*M+1)**2; r=isqrt(x); r+=r*r<x; return -(-r//(2*M))
def table(s,Ms,closed=False):
    a=list(map(int,s.split(','))); nb,nf=a[0],a[6]; lv=[a[i:i+4] for i in range(7,len(a),4)]; m=[];c=nb+8
    for k,d,t,g in lv: c-=k; m.append(c)
    P=[]
    for l,(k,d,t,g) in enumerate(lv):
        n=t<<d; D=(nf<<(m[l]-m[-1]))-1; A=thr(n,D,Ms[l]); assert A<=n
        P.append((n,D,A,n*(A-D)//(A*A-n*D),cert(n,D,A)))
    L0=P[0][3]; r=[('rho',Fr(L0*3*2**(nb+2),q)),('z',Fr(126*L0,q)),('sc',Fr(2*L0,q)),('alpha',Fr(8*L0,q)),('lam2',Fr(L0,q)),('sigma0',Fr(L0*2**31,q))]
    for l,(k,d,t,g) in enumerate(lv):
        n,D,A,L,ce=P[l]; r.append((f'fold{l}',(Fr(n*n*(2*Ms[l]+1)**3,3*D) if closed else Fr(ce[0]))/(q-1)+Fr(2*L,q)))
        if l: r.append((f'zeta{l}',Fr(L*(L-1)//2*P[l-1][1],q)))
        r.append((f'query{l}',(Fr(A-1,n)**t+Fr((t+1)*(P[l+1][3] if l+1<len(lv) else 1),q))/2**g))
    return r,P,lv
G=(3,4,6,8,16,24,32,48,64,96,128,192,256,384,512,768,1024,1536,2048,4096)
S='''10,49,1,1,8,0,224,6,13,35,18,4,12,25,18
10,49,1,1,8,0,256,6,11,48,18,4,12,25,20
11,49,1,1,8,0,384,6,12,44,21,4,12,27,18
11,49,1,1,8,0,512,6,12,48,18,4,12,28,19
11,49,1,1,8,0,512,6,13,40,22,4,13,25,20
12,49,1,1,8,0,128,6,13,48,19,4,13,28,19,3,12,24,13
11,49,1,1,8,0,512,6,12,55,18,4,12,33,16
12,52,1,0,0,0,400,6,14,39,19,5,13,24,21
15,51,1,0,0,0,400,6,12,106,18,4,11,54,18,4,10,35,15
12,52,1,0,0,0,404,6,15,33,24,5,15,20,22
11,52,1,0,0,1,344,6,18,21,24,4,17,17,21
11,52,1,0,0,1,400,6,16,26,24,4,15,20,22
11,52,1,0,0,1,400,6,14,34,19,4,14,22,21
15,51,1,0,0,0,448,6,12,122,20,4,11,63,18,4,11,36,16
12,52,1,0,0,0,456,6,15,34,24,5,15,21,20
11,52,1,0,0,1,360,6,18,22,21,4,17,17,23
12,52,1,0,0,0,512,6,11,70,19,5,11,32,17
15,51,1,0,0,0,472,6,12,113,19,4,12,47,19,4,10,36,15
10,50,1,1,8,0,188,6,12,40,18,4,12,26,18'''.split()
def pick(s,closed=False):
    nl=(s.count(',')-6)//4; Ms=[64]*nl
    for l in range(nl):
        Ms[l]=max(G,key=lambda M:min(lg(e) for a,e in table(s,Ms[:l]+[M]+Ms[l+1:],closed)[0] if a[-1]==str(l)))
    return Ms
E={}
for s in S:
    Ms=pick(s); nl=len(Ms)
    r,P,lv=table(s,Ms); E[s]=max(e for a,e in r)
    print(s,'M',Ms,'min %.2f'%lg(E[s]),' '.join('%s %.2f'%(a,lg(e)) for a,e in r),'| (n,D,A,L,(B,m,b,H))',P)
    a=s.split(','); print('  certificate',int(lg(E[s])),a[0],1,a[6],'['+', '.join('⟨%d,%d,%d,%d,%d,%d,%d,%d⟩'%(*lv[i],P[i][2],*P[i][4][1:]) for i in range(nl))+']')
# the same with the closed form B = (8/3) n^2 (M+1/2)^3 / D (after 2026/2056)
print('closed form, bits',' '.join('%.2f'%lg(max(e for a,e in table(s,pick(s,True),True)[0])) for s in S))
# sums over an aggregation tree; both readings are heuristic. Shapes at 148 = 128 + 20 bits keep the sum below 2^-128 for up to 2^19 leaves
for h in (3,4,5,6,7):  # h wide levels: 16*8^(h-1) leaves
    nl=16*8**(h-1); nn=sum(8**i for i in range(h))
    acc=Fr(32*nn+6,q)
    for nm,(a,b,c,d) in (('148',(6,13,14,15)),('128',(3,8,9,10))):
        t=nl*E[S[a]]+nn*E[S[b]]+E[S[c]]+E[S[d]]+acc
        N=nl+nn+2
        # Q with Q t + Q^2/2^257 = 1, and with N Q^2/2^257
        f=lambda k:(lambda tt:log2((-tt+(tt*tt+2*k)**.5)/k)+128)(float(t*2**128))
        print(nm,'wide levels',h,'leaves',nl,'proofs',N,'sum eps 2^-%.2f = %.3f*2^-128'%(lg(t),float(t*2**128)),'bits one collision term %.2f, N terms %.2f'%(f(1),f(N)))
print('ceiling: algebraic rounds only, small M')
for s in (S[6],S[13]):
    nl=(s.count(',')-6)//4
    for M in (3,8,16,32,64):
        r,P,_=table(s,[M]*nl); print(s[:20],M,' '.join('%s %.1f'%(a,lg(e)) for a,e in r if a[0] in 'sf' and a!='sc'), 'bits/query', ['%.3f'%-log2((p[2]-1)/p[0]) for p in P])
