# Random states that pass the test I and are not made by Up: Up keeps I, and A'<=B' when list 2 is not full and has no stray.
# Controls: keep the rightmost repeated end; drop the known-place test.
import random
R=random.Random(3); W=4; c=3
def tree(h,m):  # dict path->tuple(out,ins) ; messages (h,z); bad iff z==0 or 1
    T={}
    def go(p,m):
        if m[0]==0 or R.random()<.15: T[p]=(m,());return
        ins=tuple((R.randrange(m[0]),R.randrange(W)) for _ in range(2));T[p]=(m,ins)
        for j in(0,1):go(p+(j,),ins[j])
    go((),m);return T
rec=lambda T,p:(p,tuple(T[p[:k]] for k in range(len(p)+1)))
end=lambda r:r[1][-1][0]
def I(m,S,ka,places=True):
    nu={}
    for i in(0,1):
        L=S[i]
        if len(L)>c or len({end(r) for r in L})<len(L) or any(end(r) not in ka[i] for r in L):return False
        if any(L[k][0]>=L[k+1][0] for k in range(len(L)-1)):return False
        for p,ts in L:
            if ts[0][0]!=m:return False
            for k,t in enumerate(ts):
                if nu.setdefault(p[:k],t)!=t:return False
                if k and ts[k-1][1][p[k-1]]!=t[0]:return False
    if not places:return True
    known=[((),m)]+[(p+(j,),y) for p,t in nu.items() for j,y in enumerate(t[1])]
    for s,y in known:
        for i in(0,1):
            if y in ka[i] and not(any(end(r)==y and r[0]<=s for r in S[i]) or(len(S[i])==c and all(r[0]<s for r in S[i]))):return False
    return True
def state(m,ka,places=True):
    while 1:
        T=tree(m[0],m);S=[]
        for i in(0,1):
            P=[p for p in sorted(T) if T[p][0] in ka[i] and R.random()<.7];L=[];seen=set()
            for p in P:
                if T[p][0] not in seen and len(L)<c:seen.add(T[p][0]);L.append(rec(T,p))
            S.append(L)
        if I(m,S,ka,places):return S
def Up(t,Ss,ka,rev=False):
    o=[]
    for i in(0,1):
        L=[((),(t,))] if t[0] in ka[i] else []
        for j in(0,1):L+=[((j,)+p,(t,)+ts) for p,ts in Ss[j][i]]
        if rev:L=L[::-1]
        M=[];seen=set()
        for r in L:
            if end(r) not in seen:seen.add(end(r));M.append(r)
        M=M[:c];o.append(sorted(M))
    return o
bad=lambda m:m[1]<2
def canon(r):
    p,ts=r
    return all(bad(t[0]) for t in ts) and all(p[k]==[bad(y) for y in ts[k][1]].index(True) for k in range(len(p)))
def AB(S,ka):
    A=sum(1 for r in S[0] if canon(r) and any(map(bad,r[1][-1][1])) and next(y for y in r[1][-1][1] if bad(y)) in ka[1])
    B=sum(1 for r in S[1] if canon(r) and r[0] and r[1][-2][0] in ka[0])
    sp=len(S[1])==c or any(not bad(t[0]) and any(map(bad,t[1])) for r in S[1] for t in r[1])
    return A,B,sp
f=g=n=v=v2=pos=0
for _ in range(20000):
    ka=[{(h,z) for h in range(5) for z in range(W) if R.random()<.3} for _ in(0,1)]
    ins=tuple((R.randrange(4),R.randrange(W)) for _ in(0,1));t=((4,R.randrange(2)),ins)
    Ss=[state(m,ka) for m in ins]
    f+=not I(t[0],Up(t,Ss,ka),ka); g+=not I(t[0],Up(t,Ss,ka,True),ka)
    A,B,sp=AB(state(t[0],ka),ka)
    if not sp:n+=1;v+=A>B;pos+=A>0
    A,B,sp=AB(state(t[0],ka,False),ka); v2+=(not sp and A>B)
print('Up breaks I',f,'of 20000','control(rightmost)',g,'| A>B without stray or full list',v,'of',n,'(A>0:',pos,') control(no known-place test)',v2)
