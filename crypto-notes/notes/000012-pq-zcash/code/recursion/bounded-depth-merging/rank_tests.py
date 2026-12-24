#!/usr/bin/env python3
# Brute-force checks of the Kraft test, the count of kept proofs, the bands and the moves (ranks and walks only; no proofs)
import random, itertools, functools
from math import comb, ceil, log2
# Kraft test: exhaustive, objects may repeat as leaves
@functools.lru_cache(None)
def can(S,r,R):  # set of indices S (bitmask) covered by one new object of rank r; R ranks
    if r<=0: return False
    def kid(T): return (T&(T-1)==0 and R[T.bit_length()-1]<r) or any(can(T,j,R) for j in range(1,r))
    if kid(S): return True
    sub=[T for T in range(1,S) if T&S==T and kid(T)]
    if any(x|y==S for x in sub for y in sub): return True
    return False
bad=n=0
for m in range(1,6):
  for R in itertools.combinations_with_replacement(range(4),m):
    for r in range(1,6): n+=1; bad+= can(2**m-1,r,R)!=(max(R)<r and sum(2**x for x in R)<=2**r)
print('Kraft test:',n,'cases,',bad,'differ')
# Kept proofs: exhaustive online search, any joins, objects reusable; an object = (set of leaves, least rank)
def close(objs,r):
    best=dict(objs); ch=True
    while ch:
        ch=False
        for (a,x),(b,y) in itertools.combinations(list(best.items()),2):
            k=max(x,y)+1
            if k<=r and best.get(a|b,99)>k: best[a|b]=k; ch=True
    return best
def most(r,m):
    front={frozenset()}; t=0
    while True:
        nxt=set(); full=2**(t+1)-1; ok=False
        for K in front:
            B=close(set(K)|{(2**t,0)},r); ok|= full in B
            for j in range(1,m+1):
                for c in itertools.combinations(B.items(),j):
                    if functools.reduce(lambda u,v:u|v[0],c,0)==full and full in close(c,r): nxt.add(frozenset(c))
        if not ok: return t
        t+=1; front=nxt
        if not front: return t
print('kept proofs (r, m, search, formula):',[(r,m,most(r,m),sum(comb(r,i) for i in range(m+1))) for r,m in ((1,1),(2,1),(2,2),(3,1),(3,2),(4,1))])
# Lists from first releases: gather in fours, then walk; test bands, ranks and walks
W=1800
def U(N): c=-(-N//4); return max(1,2**ceil(log2(c))//4)
def mu(us): return -(-us.count(1)//4)+sum(u for u in us if u>1)
def rank(us): return 16 if len(us)>W else 6+min(ceil(log2(mu(us))),10)
def build(ix,us):  # returns least rank used by this plan
    if len(ix)>2*W: return max(build(ix[:-W],us),build(ix[-W:],us))+1
    if len(ix)>W: h=(len(ix)+1)//2; a,b=build(ix[:h],us),build(ix[h:],us); assert max(a,b)<=15; return 16
    o=sorted(ix,key=lambda i:-us[i]); g=[6+int(log2(us[o[j]])) for j in range(0,len(o),4)]; u=[us[i] for i in ix]; r=rank(u)
    if mu(u)==1 or len(ix)==1: return g[0]
    assert max(g)<r and sum(2**x for x in g)<=2**r; return r
random.seed(1); worst=0
for it in range(20000):
    left=random.choice([4095,random.randint(1,4095)]); Ns=[]
    while left and random.random()<.7: N=min(left,random.choice([17,33,65,129,257,513,1025,2049,random.randint(1,4095)])); k=random.randint(1,left//N); Ns+=[N]*k; left-=N*k
    Ns+=[1]*random.choice([left,random.randint(0,left)])
    if not Ns: continue
    random.choice([random.shuffle,list.reverse,lambda x:0])(Ns); us=[U(N) for N in Ns]; assert mu(us)<=1024
    b=build(list(range(len(us))),us); worst=max(worst,b); assert len(us)>2*W or len(us)==1 or b<=rank(us)
print('lists from first releases: 20,000 mixes, highest rank',worst)
# Moves: the walk relation; a plan = (side, keep) pairs and an end
def walk(A,B,plan,end):
    assert len(plan)<=W; R=[list(A),list(B)]; out=[]
    for side,keep in plan:
        w=R[side].pop()
        if keep: out.append(w)
    return (R[end] if end is not None else [])+out[::-1]
def merge(A,B,K):
    a,b,plan,last=len(A),len(B),[],None
    while a or b:
        side=0 if a and (not b or A[a-1]>=B[b-1]) else 1; w=(A[a-1] if side==0 else B[b-1]); plan.append((side,w in K and w!=last)); last=w; a-=side==0; b-=side
    return walk(A,B,plan,None)
for it in range(300):
    s=random.randint(W+1,2*W); L=list(range(s)); K=set(random.sample(L,random.randint(1,s)))
    P=walk(L,L,[(0,0)]*W,0); C=walk(P,P,[(0,w in K) for w in P[::-1]],None); assert walk(C,L,[(1,w in K) for w in L[:-W-1:-1]],0)==sorted(K)
def tree(F,r,K):  # the split of the Kraft test; F = (rank, list), falling
    assert 7<=r<=19 and all(x<r for x,_ in F)
    if len(F)==1: return walk(F[0][1],F[0][1],[(0,w in K) for w in F[0][1][::-1]],None)
    j=max(i for i in range(1,len(F)) if sum(2**x for x,_ in F[:i])<=2**(r-1))
    return merge(*[p[0][1] if len(p)==1 else tree(p,r-1,K) for p in (F[:j],F[j:])],K)
n=0
for it in range(300):
    F=[]
    while random.random()<.95 or not F:
        L=sorted(random.sample(range(3000),random.choice([2,5,random.randint(2,900)]))); r=random.choice([rank([1]*len(L)),random.randint(rank([1]*len(L)),16)])
        if sum(2**x for x,_ in F)+2**r>2**19: break
        F.append((r,L))
    U_=sorted(set().union(*[l for _,l in F])); K=set(random.sample(U_,random.randint(1,min(900,len(U_)))))
    assert tree(sorted(F,key=lambda f:-f[0]),19,K)==sorted(K); n=max(n,len(F))
print('closing: 300 cuts in three walks; 300 families closed, up to',n,'lists')
for j in range(1,8):
    for a in range(2,513):
        for b in range(2,a+1):
            if rank([1]*a)==rank([1]*b)==6+j: assert rank([1]*(a+b))==7+j and a+b<=1024
print('merging: equal ranks 7-13 rise by one')
