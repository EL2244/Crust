"""Medians of the runs in prover/runs.out. Grinding is counted at its mean: 2^(g + log2 G) + 2^20 tries, at the measured time per try."""
import os, re
from math import ceil, log2
from statistics import median
runs={}
for blk in open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'prover/runs.out')).read().split('== ')[1:]:
    a=tuple(map(int,blk.split('\n')[0].split())); f=lambda p:[float(x) for x in re.search(p,blk).groups()]
    runs.setdefault(a,[]).append(f(r'verify \(min of 3\) ([\d.]+)s')+f(r'total (\d+)')+f(r'([\d.]+) ms/leaf \+ ([\d.]+) ms/batch without grinding; grinding ([\d.]+) ms for (\d+)')+f(r'VmHWM:\s+(\d+)'))
R=[r for v in runs.values() for r in v]; t=sum(r[4] for r in R)/sum(r[5] for r in R)
print('grinding: %.1f ns per try; per run from %.0f to %.0f ms'%(1e6*t,min(r[4] for r in R),max(r[4] for r in R)))
tot={}
for a,v in runs.items():
    n,G,g,dead=a[9],a[10],a[5],a[12]; m=[median(x) for x in zip(*v)]; gr=t*(2**(g+ceil(log2(G)))+2**20); tot[n,G,a[14]]=m[2]*n+m[3]
    print('n %d G %d seeded %d dead %d: aggregator ms per slot %.2f = %.2f + (%.0f once + %.0f grinding)/n; once from %.0f to %.0f; verifier %.0f ms, %.2f per slot; wallet %.0f ms; memory %.0f MB'
          %(n,G,a[14],dead,m[2]+(m[3]+gr)/n,m[2],m[3],gr,min(x[3] for x in v),max(x[3] for x in v),1e3*m[0],1e3*m[0]/n,m[1],m[6]*1.024e-3))
print('a dead slot costs the aggregator %.1f ms'%((tot[160,16,0]-tot[128,16,0])/32))
