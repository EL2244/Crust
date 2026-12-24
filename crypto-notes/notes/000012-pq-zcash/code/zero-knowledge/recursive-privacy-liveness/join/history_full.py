# History tables at exactly n reads on n lines: exhaustive search over all control columns; records collision-free, nonzero.
import itertools
def ok(n,e,sp):
    J=len(sp);opts=[]
    for f in [None]+list(range(e)):            # None = dead line
        for key in range(J):
            for idb in range(2**J):
                if idb and (f is None or idb!=1<<key): continue
                for st in range(2**J):
                    for en in range(2**J):
                        for sa in ((0,) if f is None else (0,1)):
                            if f is not None and sa and f!=e-1: continue
                            if st&~idb or (st and not sa): continue
                            opts.append((f,idb,st,en,sa))
    opts=set(opts)
    for lo in itertools.product(*[range(b+1) for b in sp]):   # ports may end lower
        O=[o for o in opts if all(not(o[3]>>j&1) or (o[0] or 0)==lo[j] for j in range(J))]
        # state: (pv of last line or '*' if dead: free, id+en, parity of st)
        S={('*',None,0)}
        for i in range(n):
            T=set()
            for pv,c,p in S:
                for f,idb,st,en,sa in O:
                    if c is not None and c!=idb^st: continue
                    if f is not None and not sa and pv not in('*',f): continue
                    T.add(('*' if f is None else f-1,idb^en,p^st))
            S=T
        if any(pv in('*',-1) and c==0 and p==2**J-1 for pv,c,p in S): return True
    return False
import collections;c=collections.Counter()
for n in (2,4,6,8):
  for e in range(1,8):
    for sp in itertools.product(range(e),repeat=2):
        r=sum(e-b for b in sp)
        if r<=n: c[('full' if r==n else 'under','some b=0' if min(sp)==0 else 'all b>0',ok(n,e,sp))]+=1
print(dict(c))
