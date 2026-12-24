# Ineffective faults: one bit of one public weight is flipped for one use, and the host sees only whether the reply comes. Prints stops.out.
from rig import *; from reply import *; from faults import *; import random
N=int(os.environ.get('TRIALS',5))
for std,t in ((0,23),(1,24)):
  R=random.Random(t); path=R.randbytes(32); T=Bench(t,std,[bytes(32),path,bytes(32),bytes(32)]); full=len(T.clean['out'])
  pc,op=next((a,o) for a,o in T.code('by_bits') if o[0]=='ands'); r=int(op[1][1:-1])   # the first AND of a weight word with the mask of a trace bit
  for run in (0,1):
    got=[]
    for trial in range(N if not std else 1):
      seed=R.randbytes(32); W=[(g,w,l) for g in range(4) for w in (0,3) for l in range(32)]
      res=T.run([job(reg(phase(7,run),pc,32*(4*g+w)+l+1,r,1<<R.randrange(32)),patch=fresh(seed,R.randbytes(32),R.randbytes(32)),phase=0) for g,w,l in W])
      x=[[0,0,(0,0,60 if std else 64,27)[(g+3)%4],0] for g in range(4)]
      for (g,w,l),o in zip(W,res): x[g][w]|=(len(o['out'])<full)<<l
      got.append(key_from_slots(x)==kernels.keys(std,seed,path)[0])
    print(('keyed','standard')[std],t,'fault in run',run+1,'| 256 sessions with fresh message and randomness: keys recovered',sum(got),'of',len(got),flush=True)
  T.close()
