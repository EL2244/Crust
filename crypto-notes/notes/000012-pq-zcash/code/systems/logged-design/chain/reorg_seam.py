# reorg_seam.py : a reorganization back across the end of an era, while its file is being closed, onto a branch with other names
from hostile import *
d=Device(rb(32)); A=Host(d,4); W=Twin(); W.mine(mint=[d.addr(4,rb(12))+(10**7,) for i in range(32)]); W.mine(n=2*E-DL-W.F.t); N=A.notes(W.F)
pay=lambda k:[join([A.pay(W.F,[],rb(32),ins=N[2*i:2*i+2])[0] for i in range(k,k+8)])]
W.mine(pay(0)); W.mine(n=DL-1); W.back(DL); W.mine(); W.mine(pay(8)); W.mine(n=E); print('both validators agree after the seam',W.n)
