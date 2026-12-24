#!/usr/bin/env python3
# exact round-by-round error budget, in bits, for narrow and wide (k0 = 7) shapes. usage: round_budget.py [shape ...], a shape being nb,rows,lanes,nfin,(k,d,t,g)*
import sys
from fractions import Fraction as Fr
from math import isqrt, log2
q=2**192
def lg(x): # -log2 of a Fraction
    x=Fr(x); s=x.numerator.bit_length()-x.denominator.bit_length(); return -(s+log2(float(x/Fr(2)**s)))
def cert(n,D,A):
    "least E over integer certificates (m,B,H) with c=mA; returns (E,m,B,H) or None"
    best=None
    # need sum_j (c-Dj) > n m(m+1)/2 for some B; m from the least feasible upward
    f=lambda m:(lambda c,B:(B+1)*c-D*B*(B+1)//2-n*m*(m+1)//2)(m*A,(m*A-1)//D)
    hi=1
    while f(hi)<=0:
        hi*=2
        if hi>1<<26: return None
    lo=hi//2
    while lo+1<hi:
        mid=(lo+hi)//2
        if f(mid)>0: hi=mid
        else: lo=mid
    for fr in range(100,260,4):
        m=max(hi,hi*fr//100); c=m*A; B0=(c-1)//D
        for B in {B0,max(1,B0-isqrt(B0)//4)}:
            s0=(B+1)*c-D*B*(B+1)//2; s1=c*B*(B+1)//2-D*B*(B+1)*(2*B+1)//6
            e0=n*m*(m+1)//2; e1=n*(m-1)*m*(m+1)//6
            if s0<=e0: continue
            H=max(B,m-1,(s1-e1)//(s0-e0))
            assert (H+1)*s0-s1>(H+1)*e0-e1
            E=(2*B-1)*H+(n-D)*(B+H*(1+4*D*B))//(A-D)+(n-D-1)*B
            if not best or E<best[0]: best=(E,m,B,H)
    return best
def closed_form(n,D,M):
    "closed-form parameter choice (after 2026/2056); returns A, the side conditions, E and its closed-form bound (8/3)n t^3/rho"
    ce=lambda a,b:-(-a//b); csq=lambda a,b:(lambda r: r if r*r*b>=a else r+1)(isqrt(a//b)) # ceil sqrt(a/b)
    A=csq(n*D*(2*M+1)**2,4*M*M); c=csq(n*D*(2*M+1)**2,4); B=csq(n*(2*M+1)**2,4*D)-1; H=ce((2*M+1)**2*n,12*D)-1
    nv=sum((c-D*j)*(H+1-j) for j in range(B+1)); ne=n*sum((M-b)*(H+1-b) for b in range(M))
    E=(2*B-1)*H+Fr(n-D,A-D)*(B+H*(1+4*D*B))+(n-D-1)*B
    return A,nv>ne and c<=M*A and H>=B, E, Fr(n*n*(2*M+1)**3,3*D)
def parse(s):
    a=list(map(int,s.split(','))); return a[:4],[a[i:i+4] for i in range(4,len(a),4)]
def table(s,Ms,srch):
    (nb,R,ln,nfin),lv=parse(s); m=[];c=nb+8
    for k,d,t,g in lv: c-=k; m.append(c)
    P=[]
    for l,(k,d,t,g) in enumerate(lv):
        n=t<<d; D=(nfin<<(m[l]-m[-1]))-1; A,ok,E,cf=closed_form(n,D,Ms[l]); assert ok and E<cf and A<=n
        ce=cert(n,D,A) if srch else None
        P.append((n,D,A,n*(A-D)//(A*A-n*D),ce[0] if srch else cf,ce))
    L0=P[0][3]; r=[('rho',L0*((ln+2)*2**(nb+2)-1)),('z',126*L0),('sc',2*L0),('alpha',(3*ln+5)*L0),('sigma',L0*2**31)]
    r=[(a,Fr(b,q)) for a,b in r]
    for l,(k,d,t,g) in enumerate(lv):
        n,D,A,L,E,_=P[l]; r.append((f'fold{l}',Fr(E,q-1)+Fr(2*L,q)))
        if l: r.append((f'zeta{l}',Fr(L*(L-1)//2*P[l-1][1],q)))
        r.append((f'query{l}',(Fr(A-1,n)**t+Fr((t+1)*(P[l+1][3] if l+1<len(lv) else 1),q))/2**g))
    return r,P
def tab(s,Ms,srch):
    r,P=table(s,Ms,srch); (nb,R,ln,*_),lv=parse(s)
    if lv[0][0]!=7: return r
    L=P[0][3]; m=nb-5
    # one candidate is not Live for one reason: bits (keys, theta) or glue (rho); the round error is the larger
    w=[('keys+theta',L*(Fr(2**m-1,2**64)**3+Fr(2**13-1,q))),('rho',Fr(L*((ln+2)*2**(nb+2)-1),q)),('glue/lin',Fr(2*L,q)),('gam',Fr(7*L,q)),('z',Fr(765*L,q)),('cubic',Fr(3*L,q)),('alpha',Fr((3*ln+6)*L,q)),('sigma',Fr(L*2**31,q))]
    return w+r[5:]
# the wide merge shape, a narrow shape for comparison and the down shape, each for 132 bits and then for 128
SHAPES=['17,100,1,784,7,10,323,16,4,9,109,15,4,7,69,13', '17,100,1,784,7,10,320,16,4,9,108,13,4,7,67,13', '14,52,1,296,6,11,97,17,4,9,63,15,3,9,39,15', '14,52,1,288,6,11,94,17,4,9,60,16,3,9,38,13', '14,100,1,160,7,11,78,17,4,10,45,16,3,9,35,13', '14,100,1,160,7,11,76,17,4,10,44,15,3,9,34,13']
for s in sys.argv[1:] or SHAPES:
    lv=parse(s)[1]
    for srch in (0,1):
        Ms=[64]*len(lv)
        for l in range(len(lv)):
            def sc(M):
                try: return min(lg(e) for a,e in tab(s,Ms[:l]+[M]+Ms[l+1:],srch) if a[-1]==str(l) or (l==0 and a in('sigma','keys+theta')))
                except AssertionError: return 0
            Ms[l]=max((8,16,32,64,128,256,512,1024,2048,4096),key=sc)
        r=tab(s,Ms,srch); print(s,'searched' if srch else 'closed-form','M',Ms,'L0',table(s,Ms,srch)[1][0][3],'min %.2f'%min(lg(e) for a,e in r),' '.join('%s %.1f'%(a,lg(e)) for a,e in r),flush=True)

if not sys.argv[1:]:

    def reach(f):
        "log2 of the number of queries at which the increasing bound f reaches 1"
        lo, hi = 0.0, 200.0
        for _ in range(60):
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if f(2**mid) < 1 else (lo, mid)
        return lo

    for s, Ms in ((SHAPES[0], [4096, 4096, 2048]), (SHAPES[4], [4096, 4096, 1024])):
        full, half = dict(tab(s, Ms, 0)), dict(tab(s, [M // 2 for M in Ms], 0))
        gain = [lg(half[a]) - lg(full[a]) for a in full if a.startswith('fold')]
        loss = [lg(full[a]) - lg(half[a]) for a in full if a.startswith('query')]
        moved = (min(gain), max(gain), max(loss))
        print(s, 'M halved: folds gain %.2f to %.2f bits, openings lose at most %.2f' % moved)
    caps = ['m %d %.1f' % (m, lg(Fr(2**m - 1, 2**64) ** 3)) for m in (12, 9, 6)]
    print('key term of W0 with one candidate:', ', '.join(caps))
    eps = 2.0**-132
    classical = lambda Q: Q * eps + Q * Q / 2.0**257
    quantum = lambda Q: 10 * Q * Q * (eps + Q / 2.0**256)
    one = (reach(classical), reach(quantum))
    print('round error 2^-132, one proof: bound 1 at 2^%.1f classical, 2^%.1f quantum' % one)
    for d in (2, 7):  # wallet proofs, wide merges up to height d, then down, wrap and final proof
        w = 64 * 8 ** (d - 1)
        N = w + (8**d - 1) // 7 + 3
        at = reach(lambda Q: N * classical(Q))
        print('height %d: %d wallet proofs, %d proofs, summed bound 1 at 2^%.1f' % (d, w, N, at))
