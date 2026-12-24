# Tests the BLAKE3 code against the blake3 package, and the fault rig on a toy signer that computes twice and compares.
import os,random,collections; os.chdir(os.path.dirname(os.path.abspath(__file__)))
from kit import *; from faults import *; from blake3 import blake3
R=random.Random(1); e=bare('build/test.elf',['test_signer.c'],'-mllvm -ifcvt-limit=0'); seed,msg=R.randbytes(32),R.randbytes(32); ok=0
L=[0,1,31,32,33,95,96,991,992,993,2015,2016,2017,3040,4064,7000,20000,40000]
for n in L: a=R.randbytes(n); ok+=em.run(e,request(1,seed,msg,aux=a))['out'][:100]==blake3(msg+a,key=seed).digest(100)
print('keyed hashes equal',ok,'of',len(L),'| key equal',em.run(e,request(0,seed))['out'][:32]==blake3(seed).digest())
m=dict(em.run(e,request(2,seed,msg))['marks']); print('cycles of a compression, with the call:',m[6]-m[5],'and',m[7]-m[6],'with a short counter')
t=Target(e,request(1,seed,msg)); good=t.clean['out']; print('clean run',t.clean['status'],len(good),'sites',len(t.sites))
kind=lambda r:'trap or hang' if r['status'] else 'same' if r['out']==good else 'nothing' if not r['out'] else 'other bytes'
J=[job(skip(p,a,1)) for p,a,k in t.sites if p>=2]; r=t.run(J); C=collections.Counter(map(kind,r)); print('skip once at each of the',len(J),'sites from phase 2 on:',sorted(C.items()),'| not hit',sum(x['hits']==0 for x in r))
pc=t.sym['b3_init']; r=t.run([job(mem(2,pc,1,t.sym['lane']+i//8,1<<i%8,CLEAR)) for i in range(256)])
print('seed from 256 refusals (a bit cleared in one lane):',sum((x['out']==b'')<<i for i,x in enumerate(r))==int.from_bytes(seed,'little'))
r=t.run([job(stuck(1,t.sym['lane'],1,op)) for op in(CLEAR,SET)]+[job(patch=(40,bytes(32)),phase=0)]); print('stuck bit',[kind(x) for x in r[:2]],'| patched input',r[2]['out']==blake3(bytes(32),key=seed).digest(100)); t.close()
t=Target(em.build('build/it.elf',['test_it.s']),b''); S=lambda s,n:skip(1,t.sym[s],n)
r=t.run([job(S(s,n)) for s in('first','wide','untaken','after') for n in(2,0)]+[job(S('first',2),S('wide',2)),job(S('first',1),S('first',2))]); print('skips in an IT block',t.clean['cnt'],[x['cnt'] for x in r]); t.close()
