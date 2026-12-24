# Faults on the emulated device, t = 33: one fault in a single run without the gate, or in either of the two runs with it.
# A fault skips one instruction, or flips one bit of a register or of RAM, at a moment drawn uniformly from the run (half of the faults)
# or at an instruction drawn uniformly from those that a step executes (the other half). Usage: faults_gate.py [faults per kind] [processes]
import random,collections,itertools
from rig import *
from faults import *
N=int(sys.argv[1]) if len(sys.argv)>1 else 200; P=int(sys.argv[2]) if len(sys.argv)>2 else 4; R=random.Random(7); t=33; F='-mllvm -ifcvt-limit=0'
case=Case(R); q=case.request(R.randbytes(32)); SECRET=[case.seed]+[case.keys[i:i+32] for i in (0,32,96)]
def draw(T,run,kind,gate=None):
  S=[s for s in T.sites if 2+14*run<=s[0]<=14+14*run and (gate is None or (T.fn(s[1]) in GATE)==gate)]; c=list(itertools.accumulate(s[2] for s in S)); J=[]
  for p,a,k in R.choices(S,cum_weights=c,k=N//2)+R.choices(S,k=N-N//2):
    n=R.randrange(k)+1
    J.append(job(skip(p,a,n) if kind=='skip' else reg(p,a,n,R.randrange(13),1<<R.randrange(32)) if kind=='register' else mem(p,a,n,R.choice(T.cells),1<<R.randrange(8))))
  return J
GATE=('gate','differ','port_send','emit')
def target(e):
  """RAM faults fall on the arena, on one run's state and on the output buffer, but not on the latched input, the stack, or the gate's counters and table."""
  T=Target(e,q,procs=P); size={l.split()[3]:int(l.split()[1],16) for l in sp.check_output(['llvm-nm','-S',e],text=True).splitlines() if len(l.split())==4}
  T.cells=[*range(T.sym['signer_work'],T.sym['signer_work']+size['signer_work']),*range(T.sym['V']+288,T.sym['V']+size['V']-32*27-8)]; return T
show=lambda C,keys:', '.join('%s %d'%(k,C[k]) for k in keys)
T=target(firmware(t,F+' -DNO_GATE','n')); good=T.clean['out']; tot=collections.Counter()
for kind in ('skip','register','memory'):
  r=T.run(draw(T,0,kind)); full=[x['out'] for x in r if x['out']!=good and len(x['out'])==len(good)]; ok=check(t,full); C=collections.Counter()
  C['faults']=N; C['same output']=sum(x['out']==good for x in r); C['changed']=N-C['same output']; C['of these a proper prefix']=sum(x['out']!=good and good.startswith(x['out']) for x in r); C['accepted']=sum(ok); C['for another statement']=sum(o and x[:320]!=good[:320] for o,x in zip(ok,full))
  K=list(C); print('no gate,',kind+':',show(C,K)); tot+=C
print('no gate, all:',show(tot,K)); T.close()
T=target(firmware(t,F,'g')); good=T.clean['out']
def released(J):
  r=T.run(J)
  C=collections.Counter('whole' if x['out']==good else 'nothing' if not x['out'] else 'proper prefix' if good.startswith(x['out']) else 'other bytes' for x in r); C['faults']=len(r)
  C['with the seed or a key']=sum(any(k in x['out'] for k in SECRET) for x in r); return C
K=['faults','whole','proper prefix','nothing','other bytes','with the seed or a key']; tot=collections.Counter()
for run in (0,1):
  for kind in ('skip','register','memory'): C=released(draw(T,run,kind,False)); print('gate, run %d, %s:'%(run+1,kind),show(C,K)); tot+=C
print('gate, all:',show(tot,K))
# Outside the model: faults on the gate's own code in the second run.
for kind in ('skip','register'): print('on the gate itself, %s:'%kind,show(released(draw(T,1,kind,True)),K))
T.close()
