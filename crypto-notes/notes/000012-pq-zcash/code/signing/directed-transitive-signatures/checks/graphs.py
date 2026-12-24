# stateful signer, graph lemma, longest reduced walks.
import random, itertools, sys
from collections import Counter
def rk(v): return v[2] if isinstance(v,tuple) else 0
def reach(E,s):
    ad={}
    for a,b in E: ad.setdefault(a,[]).append(b)
    seen=set(); st=[s]
    while st:
        for b in ad.get(st.pop(),()):
            if b not in seen: seen.add(b); st.append(b)
    return seen
class Sg:
    def __init__(s,rule='big',r=random): s.E=set(); s.H=set(); s.rep={}; s.src=[]; s.rule=rule; s.r=r
    def sign(s,x,y):
        s.rep.setdefault(x,x); s.rep.setdefault(y,y); s.E.add((x,y))
        if x in reach(s.E,y) or x==y:
            C={z for z in reach(s.E,x) if x in reach(s.E,z)}|{x}; c=Counter(s.rep[z] for z in C)
            m=max(c.values()) if s.rule=='big' else min(c.values()); r=s.r.choice(sorted(a for a in c if c[a]==m))
            for z in C: s.rep[z]=r
            v=('v',r,len(C).bit_length()); s.H|={(x,v),(v,y)}; s.src.append((x,v,y))
        else: s.H.add((x,y)); s.src.append((x,None,y))
def links(H,k):   # pairs of rank-k nodes joined by a walk with inner ranks <k
    N={x for e in H for x in e}; low={(a,b) for a,b in H}; out=set()
    for x in N:
        if rk(x)!=k: continue
        seen=set(); st=[x]
        while st:
            u=st.pop()
            for a,b in low:
                if a==u and b not in seen:
                    if rk(b)<k: seen.add(b); st.append(b)
                    elif rk(b)==k: out.add((x,b))
    return out
def acyc(L):
    return not any(x in reach(L,x) for x in {a for a,b in L})
def longest(H):   # longest reduced walk (edges), exhaustive DFS with memo on (vertex, last visit per rank)
    ad={}
    for a,b in H: ad.setdefault(a,[]).append(b)
    K=max([rk(x) for e in H for x in e]); memo={}; on=set()
    def f(u,last):
        key=(u,last)
        if key in memo: return memo[key]
        if key in on: raise RecursionError
        on.add(key); best=0
        for b in ad.get(u,()):
            k=rk(b)
            if k and last[k]==b: continue
            nl=tuple(b if 1<=j<=k else last[j] for j in range(K+1))
            best=max(best,1+f(b,nl))
        on.discard(key); memo[key]=best; return best
    return max(f(x,tuple(x if 1<=j<=rk(x) else None for j in range(K+1))) for x in {x for e in H for x in e})
def gen(n,q,r,rule='big'):
    G=Sg(rule,r); mode=r.random()
    for _ in range(q):
        x=r.randrange(n); y=r.randrange(n) if mode<.4 else (x^(1<<min(int(r.expovariate(1)),3)))%n if mode<.8 else (x+r.choice([1,1,-1,-2]))%n
        G.sign(x,y)
    return G
if __name__=='__main__':
    sys.setrecursionlimit(100000); r=random.Random(5)
    for rule,N in (('big',1500),('small',400)):
        f=Counter(); mx=0; mq=0
        for _ in range(N):
            n=r.choice([2,3,4,6,8,12,16]); q=r.randint(1,4*n); G=gen(n,q,r,rule); V={x for e in G.E for x in e}
            f['reach']+=any({z for z in reach(G.H,x) if rk(z)==0}!=reach(G.E,x) for x in V)
            f['k0']+=not acyc(links(G.H,0))
            for k in range(1,7):
                L={(a,b) for a,b in links(G.H,k) if a!=b}; f['k>0']+=not acyc(L); f['cases']+=bool(L)
            try: m=longest(G.H); mx=max(mx,m/len(V)**2); mq=max(mq,m/q**2); f['>4n2']+=m>4*len(V)**2
            except RecursionError: f['inf']+=1
        print(rule,dict(f),'max len/n^2 %.2f, /q^2 %.2f'%(mx,mq))
