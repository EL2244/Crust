# The bound for a coset (or keyed) leaf, Lemma 2, and witness indistinguishability end to end, Theorem 3. Exact enumeration on toy fields.
import itertools, math, random
from collections import defaultdict
random.seed(1)
def hankel(t,s,a,q): return tuple(sum(t[i+k]*s[k] for k in range(len(s)))%q for i in range(a))
def leaf(q,a,e,S,law,kind):
    V=list(itertools.product(range(q),repeat=e)); A=list(itertools.product(range(q),repeat=a))
    if kind=='rand': h={(u,s):random.randrange(S) for u in A for s in V}
    if kind=='proj': h={(u,s):u[0]%S for u in A for s in V}
    if kind=='skew': h={(u,s):(0 if random.random()<.7 else random.randrange(S)) for u in A for s in V}
    w=[1.0]*len(V) if law=='unif' else [random.random()**2 for _ in V]
    z=sum(w); p={s:x/z for s,x in zip(V,w)}
    P=defaultdict(float)
    for u in A:
        for s in V: P[h[u,s]]+=p[s]/len(A)
    tot=0;n=0;plain=0
    for t in itertools.product(range(q),repeat=a+e-1):
        c=0
        for u in A:
            Q=defaultdict(float)
            for s in V:
                Ts=hankel(t,s,a,q); Q[h[tuple((x+y)%q for x,y in zip(u,Ts)),s]]+=p[s]
            c+=sum((Q[z]-P[z])**2/P[z] for z in P)/len(A)
        tot+=c;n+=1
        if not any(t): plain=c
    return tot/n, S*max(p.values()), plain
print("keyed leaf: E chi2, bound |Sigma| max p, value at T=0")
ok=0;cnt=0
for q,a,e,S in [(3,1,2,2),(3,2,2,3),(3,2,3,3),(5,1,2,4),(5,2,2,5),(2,3,4,4)]:
    for law in('unif','skewed'):
        for kind in('rand','proj','skew'):
            x,b,pl=leaf(q,a,e,S,law,kind); cnt+=1; ok+=x<=b+1e-12
            print(q,a,e,S,law,kind,round(x,4),round(b,4),round(pl,4))
print("held",ok,"of",cnt)
# End-to-end theorem, two sealed rounds over F_3, A=F_3, V=F_3^e. Round 1 seals r0, r0+w; round 2 seals phi(c1,w);
# round 3 opens leaf c2 in {0,1}. Perfect WI at every challenge. Record = (T,k,d,view,opened salt); delta = (|Sigma|-1)/|V|.
def run(e,S,seed,evil):
    rnd=random.Random(seed); q=3
    V=list(itertools.product(range(q),repeat=e))
    h=[{(u,s):rnd.randrange(S) for u in range(q) for s in V} for _ in range(3)]
    if evil: h[2]={(u,s):(1 if u==sum(s)%q else 0) for u in range(q) for s in V}
    H={}
    def Hf(key,m):
        if key not in H: H[key]=rnd.randrange(m)
        return H[key]
    laws=[]
    for w in (0,1):
        L=defaultdict(float)
        for t in itertools.product(range(q),repeat=e):
            T={s:sum(x*y for x,y in zip(t,s))%q for s in V}
            dist=lambda j,u:[(s,h[j][(u+T[s])%q,s]) for s in V]
            for k1 in range(q):
              for k2 in range(q):
                for r in range(q):
                  f=[r,(r+w)%q]
                  for s0,d0 in dist(0,(f[0]+k1)%q):
                    for s1,d1 in dist(1,(f[1]+k1)%q):
                      c1=Hf((1,t,k1,d0,d1),q); f2=(c1*w+w)%q if not evil else w
                      cnt=defaultdict(int)
                      for s2,d2 in dist(2,(f2+k2)%q): cnt[d2]+=1
                      for d2,n in cnt.items():
                        c2=Hf((2,t,k1,k2,d0,d1,d2),2)
                        L[t,k1,k2,d0,d1,d2,f[c2],(s0,s1)[c2]]+=n
        z=sum(L.values()); laws.append({k:v/z for k,v in L.items()})
    ks=set(laws[0])|set(laws[1])
    return sum(abs(laws[0].get(k,0)-laws[1].get(k,0)) for k in ks)/2, math.sqrt(2*3*(S-1)/len(V))
print("end-to-end toy: exact distance between two witnesses, bound sqrt(2 N delta)")
for e in (2,3):
    for seed in range(3 if e==2 else 2):
        for evil in (0,1): print(e,seed,evil,[round(x,4) for x in run(e,2,seed,evil)])
