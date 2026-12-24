# Runs compiler.py on a list of settings and totals the failures.
# Flags: none; unif (uniform keys, completeness only); controls that drop one rule:
# noU0, noU2 (wires scanned by the leaf), noII (opening test), noH, noR (height and rank tests),
# noD, eq (descent), left (join keeps the left record).
import ast, os, subprocess, sys
from multiprocessing.pool import ThreadPool
# (L, deep, flag, local trials, graph steps, full-check share)
RUNS=[(3,0,'none',2500,0,0),(3,1,'none',5000,0,0),(3,1,'none',4000,0,0),(3,1,'none',4000,0,0),
 (4,0,'none',700,0,0),(4,1,'none',1500,0,0),(4,1,'none',1500,0,0),(4,1,'none',1200,0,0),(4,1,'none',1200,0,0),
 (3,0,'none',0,150,.08),(3,1,'none',0,500,.04),(3,1,'none',0,500,.04),(3,1,'none',0,400,.04),
 (4,0,'none',0,35,.03),(4,1,'none',0,150,.01),(4,1,'none',0,150,.01),(4,1,'none',0,120,.01),
 (3,0,'unif',0,60,.3),(4,1,'unif',0,60,.1),
 (3,0,'eq',700,60,0),(3,0,'noD',700,60,0),(3,0,'left',700,60,0),(3,0,'noH',700,60,0),
 (3,1,'noII',2500,150,0),(3,1,'noU2',2500,50,0),(3,1,'noR',2500,120,0),(4,1,'noR',1200,0,0),
 (3,1,'noU0',3500,0,0),(4,1,'noU0',1200,0,0)]
here=os.path.dirname(os.path.abspath(__file__))
def run(a):
    seed,(L,deep,fl,nl,nd,full)=a; env=dict(os.environ,L=str(L),DEEP='1' if deep else '')
    o=subprocess.run([sys.executable,'-B',os.path.join(here,'compiler.py'),fl,str(nl),str(nd),str(full),str(seed)],env=env,capture_output=True,text=True,check=True).stdout
    return ast.literal_eval(o[o.index('{'):])
tot={}
for r,c in zip(RUNS,ThreadPool().map(run,list(enumerate(RUNS,1)),1)):
    t=tot.setdefault(r[2],{})
    for k,v in c.items(): t[k]=t.get(k,0)+v
for fl,t in tot.items():
    print(fl,'local consistency %d of %d, extraction %d of %d, completeness %d of %d fail'%tuple(t.get(k,0) for k in ('L_fail','L_n','ext_fail','ext_n','cmp_fail','cmp_inst')))
print('cases met without a control',{k:v for k,v in sorted(tot['none'].items()) if k[-1].isdigit() or k in ('ext_brk','ext_flt')})
