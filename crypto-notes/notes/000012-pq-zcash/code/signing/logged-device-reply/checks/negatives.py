# negatives.py : false proofs made by the Python prover; its verdicts against those of the C++ checker
from approval import *;import subprocess as sp_
V=[json.loads(l) for l in open('../approval/build/vectors.jsonl')];d=V[2];b={k:bytes.fromhex(v) for k,v in d.items() if isinstance(v,str)};ty=b['ty'];inp=ty+b['in'][32:];m=inp[96:128];g=d['g']
def fix0(pt,gg,s,rk):
    for i in range(3):pt[i,8]=X(np.stack([ph(pt[i,8+j],j) for j in range(1,16)]))^X(lm(s.rho[i],rk))
def fixV(V,s,pt,c0):V[15]=c0^X(lm(s.de,pt).reshape(-1,8))
def fl(a,i,x=1):a[i]^=x
cs={'honest':{}}
for u in(0,527,528,571,1055,1056,1583,1584,2111,2112,2175):cs['wire %d'%u]={'v':lambda v,rk,u=u:fl(v,u,8)}
for i in(0,6):cs['claim %d'%i]={'v':lambda v,rk,i=i:fl(rk,(i,7),256)}
cs['gate, v0 set']={'v':lambda v,rk:fl(v,900),'p':fix0};cs['gate, v0, V15 set']={'v':lambda v,rk:fl(v,900),'p':fix0,'V':fixV};cs['claim, v0, V15 set']={'v':lambda v,rk:fl(rk,(3,0)),'p':fix0,'V':fixV}
for k in((0,0,0),(3,2,15),(1,1,8)):cs['tail %s, parts true at it, v0 set'%(k,)]={'g':lambda gg,k=k:fl(gg,k+(2,)),'p':fix0};cs['tail %s, parts true at it'%(k,)]={'g':lambda gg,k=k:fl(gg,k+(2,))}
cs['two tails of one (p,s)']={'g':lambda gg:(fl(gg,(2,1,3,0)),fl(gg,(2,1,4,0)))}
cs['e part, tail follows, v0 set']={'e':lambda pt:fl(pt,(1,5,0)),'p':fix0};cs['e0, e8 moved alike']={'e':lambda pt:(fl(pt,(1,4,0)),fl(pt,(1,5,0)))}
cs['Q first']={'c':lambda c:fl(c,(102,8))};cs['Q last']={'c':lambda c:fl(c,(136,14))};cs['unused cell (control: taken)']={'c':lambda c:fl(c,(136,15))};cs['pad before Q']={'c':lambda c:fl(c,(102,7))};cs['pad first']={'c':lambda c:fl(c,(68,0))}
cs['M0 sum']={'c':lambda c:fl(c,(149,3))};cs['M1 cell (control: taken)']={'c':lambda c:fl(c,(140,3))};cs['R']={'R':lambda R:fl(R,(44,22))};cs['V top']={'V':lambda V,*a:fl(V,(60,0))}
ln=[b['pid'].hex()+' '+b['hm'].hex()];res=[]
for k,hk in cs.items():
    stub,w,B,_=prove(b['seed'],b['pid'],b['hm'],inp,129,255,lambda t,*a:hk.get(t,lambda *a:0)(*a));s=derive(ty,m,g,b['hm'],129,255,stub);f=check(s,B,stub);res.append((k,f,not check(s,unpack(s,w),stub)))
    ln.append(' '.join([str(g)]+[x.hex() for x in(m,stub,w,B['key']+B['rk'],b''.join(B['lf']),b''.join(sum(B['nd'],[])),b''.join(B['subroots']),B['m2'],B['m3'])]))
o=sp_.run('build/body',input='\n'.join(ln),text=1,capture_output=1,check=1).stdout.splitlines();assert len(o)==len(res);bit={'fixed':1,'link':1,'digest':2,'T1':4,'T3':8,'fit R':16,"T4'":32};ag=0
for (k,f,w),l in zip(res,o):e=l=='%d %d'%(w,sum(bit[x] for x in f));ag+=e;print(k,f,'wire taken',w,'binary',l,e)
print('agree',ag,len(res))
