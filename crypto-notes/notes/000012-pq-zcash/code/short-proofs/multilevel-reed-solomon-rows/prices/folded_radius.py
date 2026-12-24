# folded_radius.py: bits a query of folded Reed-Solomon with partial windows (interpolation count); N positions, m points each, dimension m*k
from math import log2
import itertools
def cnt(caps,l):
    p=[1]+[0]*l
    for c in caps:
        pre=list(itertools.accumulate([0]+p)); p=[pre[i+1]-pre[max(0,i-c)] for i in range(l+1)]
    return p
def cert(N,k,m,s,caps,l):
    D=(k-1)*l; W=range(-(s-1),m)
    mon=sum(v*(D-(k-1)*b+1) for b,v in enumerate(cnt(caps,l))); mg=[]
    for j in W:
        kn=cnt([caps[i] for i in range(s) if 0<=i+j<m],l)
        un=list(itertools.accumulate(cnt([caps[i] for i in range(s) if not 0<=i+j<m],l)))
        mg+=list(itertools.accumulate(kn[b]*un[l-b] for b in range(l+1)))
    mg.sort(); bud=(mon-1)//N; t=0; mu=0
    for c in mg:
        if t+c>bud: break
        t+=c; mu+=1
    return D//mu+1 if mu else N
k=8192
print('m, then (bits a query, s) at rates 2^-2 to 2^-10')
for m in (2,3,4,8):
  row=[]
  for b in (2,3,4,5,6,7,8,9,10):
    N=k<<b; best=(0,)
    l=600
    for s in range(2,min(m+2,6)):
      h=(s+1)//2
      for c in itertools.product((.1,.2,.3,.42,.6,1),repeat=min(h,2)):
        c=list(c)+[c[-1]]*(h-len(c))
        if c!=sorted(c): continue
        caps=[int(l*x) for x in (c+c[::-1][s%2:])]
        A=cert(N,m*k,m,s,caps,l); best=max(best,(round(log2(N/A),2),s))
    row.append(best)
  print(m,row,flush=True)
