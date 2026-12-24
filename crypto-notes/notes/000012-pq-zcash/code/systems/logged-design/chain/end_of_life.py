# end_of_life.py : end of life: forms and mints stop 100 blocks before era 1,023; empty blocks run on past height 2^25 with rt, nr, zid still. Stub proofs (K 1,022), full-size eras. TREE=1: longer eras, so that the note tree fills first and they stop 100 blocks before height 2^25
import os,sys
TREE=os.environ.get('TREE')
for k,v in dict(E=40000 if TREE else 32768,LAG=512,LA=4096,MD=100,DL=100,BACK=10,LF=1024,BR='0:%s:1022'%os.environ.get('PF','M'),T0=(2**25 if TREE else 1023*32768)-300,REAL='').items(): os.environ[k]=str(v)
from parties import *
W=Twin(); a=Device(b'a'*32); A=Host(a,4); mt=lambda i:[a.addr(4,le(i,12))+(10**7,)]; W.mine(mint=mt(0)+mt(1)); W.mine(n=198); N=A.notes(W.F); r=[A.pay(W.F,[],G('f',i),ins=N[i:i+1])[0] for i in(0,1)]
W.mine([join(r[:1])],mint=mt(2)); OFF.add('vcap.end'); b=[mine(W.F,[join(r[1:])]),mine(W.F,mint=mt(3))]; c=[bool(Full(W.F.b).add(x)) for x in b]; OFF.clear(); v=[W.add(x) for x in b]; print('last open block mined; next: form, mint',v,'taken without the rule',c); assert v==['vcap.end']*2 and all(c)
if TREE: sys.exit()
W.mine(n=700); x=W.F.anchor(W.F.t); W.mine(n=2**25-W.F.t); y=W.F.anchor(W.F.t); W.mine(n=700); W.back(50); W.mine(n=60); assert len(A.notes(W.F))==3 and x[:2]==y[:2] and y==W.F.anchor(W.F.t); print('last mint credited',len(A.notes(W.F))==3,'rt, nr still',x[:2]==y[:2],'all still past 2^25',y==W.F.anchor(W.F.t),W.F.t-2**25,W.n)
