# device_trials.py OUT [N] : approvals of the prototype's library on random requests, under three branch names; the last trial has one input bit altered, as a control
import sys,os,random; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))+'/../logged-design/chain'); os.environ.update(REAL='a',BR='0:Q:64,20:Q:64:PRC=2,40:Q:64:PRC=3')
from ledger import *
r=random.Random(1); o=[]; n=int((sys.argv+[81])[2])
for i in range(n+1):
    P=lib(1+i%3); tn,z_,k,m,rq,bid=[r.randbytes(x) for x in(32,32,32,32,64,32)]; g=r.choice([0,1,15,4095,r.randrange(4096)]); st,w=P.approve(tn,z_,k,m,g,rq,bid)
    if i==n: tn=bytes([tn[0]^1])+tn[1:]
    o.append(HM[0]+P.tya+tn+z_+k+m+bid+rq+le(g,4)+st+le(len(w),4)+w)
open(sys.argv[1],'wb').write(J(o[:n])); open(sys.argv[1]+'.control','wb').write(o[n])
