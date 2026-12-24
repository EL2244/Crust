# summary.py < rows of run.py : means by (D, set, kept level, passes); cycles in millions
# Grinding is counted apart, then added back as the measured cost of one try times the expected number of tries.
import sys,re,collections
from math import prod
p=2**31-2**24+1
def tries(l): return 1/((2**30/p)**9*prod(1-i/1024 for i in range(l)))  # nine words below 2^30, and l distinct indices
g=collections.OrderedDict()
for l in sys.stdin:
  m=re.match(r'D (\d) commit (\d+) pr (\d) KL (\d) two (\d) equal (\w+) (\[.*?\]) M ([\d.]+) (\[.*?\])( flash \d+ RAM \d+ \+ \d+)?',l)
  if not m: print(l.strip()); continue
  c,t=eval(m[7]),eval(m[9])
  if len(t) not in(9,17): print(l[:90], m[10]); continue
  g.setdefault(m.group(1,3,4,5),[]).append((m[6],m[2],float(m[8])-sum(t[6::8]),c[-1],t[7],m[10],t[:6],t[6],c[0]+1))
for k,v in g.items():
  n=len(v); less,size,op=(sum(x[i] for x in v)/n for i in(2,3,4))
  grind=(1+int(k[3]))*tries({'5':26,'8':25}[k[0]])*sum(x[7] for x in v)/sum(x[8] for x in v)
  print(k,n,'equal',sum(x[0]=='True' for x in v),'commit values',len({x[1] for x in v}),'M less grind %.1f with %.1f bytes %d open %.1f'%(less,less+grind,size,op),v[0][5],v[0][6])
