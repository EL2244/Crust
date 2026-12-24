# edges.py M|Q : caps and prices lowered IN the branch records (no dial): each edge taken and refused, for other validators (DUMP)
import os,sys; p=sys.argv[1]; C_=['NSEAL=2:SLOW=2:ROOM=9:GROUPS=3:NIT=3:XN=0:BURN=9:RIPE=1:SUB=100000','PRC=3:ROUTES=3:BCAP=38000:TCAP=16400:NC=90000:NZ=50000','ROUTES=5:TCAP=16107:DS=1:DE=1:USIG=1598:UID=7:NC=0:NZ=0']; os.environ['BR']=','.join(['0:%s:64'%p]+['%d:%s:64:%s'%(t,p,c) for t,c in zip((9,15,20),C_)])
from hostile import *
d=Device(Z32); A=Host(d,4); W=Twin(); OFF.add('h.tail'); me=d.tkey(4); W.add(forge(W.F,[],mint=[A.addr(rb(9),12)+(10**7,) for i in range(30)],out=[(me,10**6)]*4)); W.mine(n=8); c=A.coins(W.F); pay=lambda **k:A.pay(W.F,[],rb(32),**k)[0]; o=[]
def t(v,*L,**k):
    with off(v): b=forge(W.F,L,**k)
    r=tr(W,b); o.append(r==v or(v,r)); return b
R=[pay() for _ in range(4)]; g=pay(n=4); t('',*R[:2]); t('vcap.seals',R[0],R[1],R[2]); t('',R[:3]); t('vcap.tops',R[:2],R[2]); t('vcap.groups',R[:3],R[3]); W.mine(mint=[A.addr(rb(9),12)+(1,)]*3); W.mine(n=2); t('',R[:2]); t('vcap.room',R[:3]); t('',out=[(me,1),(me,99990)]); t('vsum.cb',out=[(me,2),(me,99990)])
if p=='M': x=merge(W.F,ob(R[:2])); t('',x); t('',merge(W.F,x,ty=3)); t('vcap.nodes',merge(W.F,merge(W.F,x,ty=3),ty=3)); W.mine(); t('vseal.n',merge(W.F,ob(R[:3]))); W.back(1)
W.add(t('',out=[(me,50000)])); y=[q for q in A.coins(W.F) if q not in c]; OFF.add('h.deep'); t('',pay(ins=[],tin=y,rt=1)); W.mine(n=15-W.F.t)
r=pay(); t('vform.floor',zrel(A,A.plan(W.F,[],rb(32)),W.F,fee=r.f.floor-1)); t('',pay(ins=[],tin=c[:1],rt=1)); t('vcap.bytes',[pay(),pay(),pay()],seals=[bytes(31000)]); W.add(t('',r)); R=[pay() for _ in range(3)]
for i in range(3): print('t',W.F.t,'close row',ctm(W.F,W.F.t),'time',valid(W.F,t('',R[0]))[0].tm); t('vcap.time',R[:2]); W.mine()
W.mine(); t('',pay(ins=[],tin=c[:1])); t('vcap.time',pay(ins=[],tin=c[:2])); t('tr.route',zrel(A,A.plan(W.F,[],rb(32),ins=[],tin=c[:1],rt=1),W.F)); print('stage',p,len(o),'edges,',[x for x in o if x is not True] or 'all as named')
