# exact check of the invariants on places and on entries: eager uniform order (or injection) against lazy uniform choice, conditional law at every history
import itertools, collections
from fractions import Fraction as Fr
def law(L): c=collections.Counter(L); return {k:Fr(v,len(L)) for k,v in c.items()}
cnt=0
def go(P,n,i,left,used,sp):   # P: orders still possible; actions 0..i-1 spend; left: unopened outputs; used: places shown; sp: second epoch done
    global cnt
    free=[p for p in range(n) if p not in used]
    for a in left:            # open output a
        l=law([p[a] for p in P]); assert l=={q:Fr(1,len(free)) for q in free}; cnt+=1
        for q in l: go([p for p in P if p[a]==q],n,i,[x for x in left if x!=a],used|{q},sp)
    if not sp:                # second epoch
        l=law([frozenset(p[:i]) for p in P]); S=[frozenset(s) for s in itertools.combinations(free,i)]; assert l=={s:Fr(1,len(S)) for s in S}; cnt+=1
        for s in l: go([p for p in P if frozenset(p[:i])==s],n,i,left,used|set(s),True)
for n in range(1,6):
    for i in range(n): go(list(itertools.permutations(range(n))),n,i,list(range(i,n)),set(),False)
print('places: histories checked',cnt); cnt=0
def ent(P,c,left,used):
    global cnt
    free=[e for e in range(c) if e not in used]
    for a in left:
        l=law([p[a] for p in P]); assert l=={q:Fr(1,len(free)) for q in free}; cnt+=1
        for q in l: ent([p for p in P if p[a]==q],c,[x for x in left if x!=a],used|{q})
for c in range(1,6):
    for m in range(c+1):      # m closed payees, c-m fillers; hc from 3 values, ties at random: rank of each entry
        P=[]
        for h in itertools.product(range(3),repeat=c):
            for t in itertools.permutations(range(c)):
                o=sorted(range(c),key=lambda e:(h[e],t[e])); P.append((tuple(sorted(h)),tuple(o.index(e) for e in range(m))))
        G=collections.defaultdict(list)
        for h,p in P: G[h].append(p)
        for h in G: ent(G[h],c,list(range(m)),set())
print('entries: histories checked, given the sorted hc',cnt)
