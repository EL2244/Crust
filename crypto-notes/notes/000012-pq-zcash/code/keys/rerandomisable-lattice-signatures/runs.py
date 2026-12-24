# Long runs of the signer, pooled: signatures, altered ones, trials, passes of the exact test, three moments along x and the phase, in deviations.
# A run is (N, PER, ZERO, CAP[, CONTROL]) of signer.c; runs are seeded 1, 2, ... in order.
# usage: runs.py [processes]; needs build/full and build/small
import re,sys,subprocess
from multiprocessing.pool import ThreadPool
RUNS=[('full','',[(250,2,0,1464)]*4+[(2500,2500,0,1464),(2500,1,0,1464),(2500,20,1,1464)]),('small','',[(80000,2000,0,0)]*3),
      ('small',' control 1',[(80000,2000,0,0,1)]*3),('small',' control 2',[(80000,2000,0,0,2)]*3),('small',' control 3',[(2000,200,0,0,3)]),
      ('full',' to the exact test',[(20000,100,0,0)]*12),('small',' again',[(80000,2000,0,0)]*21)]
jobs=list(enumerate(((nm,r) for nm,_,rs in RUNS for r in rs),1))
with ThreadPool(int(sys.argv[1]) if len(sys.argv)>1 else 1) as p:
    out=enumerate(p.map(lambda j:subprocess.run(['build/'+j[1][0],str(j[0]),*map(str,j[1][1])],capture_output=True,text=True,check=True).stdout,jobs,1),1)
tot={}
for nm,tag,rs in RUNS:
    S=[0]*6;M=[0]*4;V=[0]*4
    for r,(seed,t) in zip(rs,out):
        print(nm,seed,*r,'|',t.split(' | hist')[0])
        a=re.search(r'sigs (\d+) ok (\d+) neg (\d+)/(\d+).*?trials (\d+) pass (\d+)',t).groups();S=[x+int(y) for x,y in zip(S,a)]
        b=[float(x) for x in re.search(r'SE n (\d+) cov (\S+) (\S+) var (\S+) (\S+) gvar (\S+) (\S+) phase (\S+) (\S+)',t).groups()]
        for i in range(4): M[i]+=b[0]*b[1+2*i];V[i]+=(b[0]*b[2+2*i])**2
    print(nm+tag,'pooled: sigs ok accepted/altered trials passes',S,'rate %.4f trials/sig %.2f'%(S[5]/S[4],S[4]/S[0]),[round(m/v**.5,2) for m,v in zip(M,V)],flush=True)
    if 'control' not in tag: tot[nm]=[x+y for x,y in zip(tot.get(nm,[0,0]),S[4:])]
for nm,(T,P) in tot.items(): print(nm,'in all: trials',T,'passes',P,'rate %.4f +- %.4f'%(P/T,(P*(T-P)/T**3)**.5))
