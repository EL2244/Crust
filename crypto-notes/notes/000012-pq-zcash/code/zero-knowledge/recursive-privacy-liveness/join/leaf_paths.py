# Free-term toy of the trees of blocks and of the chain: which leaves have a path to the forest root?
def T(d,l):
    if not l: return 0
    if d==0: return l[0]
    h=2**(d-1); return ('H',T(d-1,l[:h]),T(d-1,l[h:]))
def below(t,d): return {t} if d==0 else (set() if t==0 else below(t[1],d-1)|below(t[2],d-1))
def paths(d,d2,blocks): return below(T(d2,[T(d,b) for b in blocks]),d+d2)-{0}
import itertools,collections
c=collections.Counter()
for d,d2 in itertools.product((1,2),(1,2)):
  for m in range(1,2**d2+3):
    for sizes in itertools.product(range(0,2**d+2),repeat=m) if m<=4 else [[1]*m,[2**d]*m]:
      bl=[['x%d.%d'%(i,j) for j in range(s)] for i,s in enumerate(sizes)]
      fit = m<=2**d2 and max(sizes)<=2**d
      allp = set(sum(bl,[]))<=paths(d,d2,bl)
      c[('bounds hold' if fit else 'bounds dropped','every leaf has a path' if allp else 'a leaf passes the leaf test, no path')]+=1
print(dict(c))
