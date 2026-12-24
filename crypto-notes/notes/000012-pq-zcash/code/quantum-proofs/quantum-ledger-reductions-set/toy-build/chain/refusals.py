# refusals.py: the rules for signers that may refuse, on a signer that overruns for one key in eight and one message in four
from invariants import *
import random,wallet
r=random.Random(3); R=r.randbytes; wallet.OVERRUN[:]=32,64
class Ac:
    def __init__(s): s.d=Device(R(32)); s.h=Host(*s.d.enrol())
def deposit(A,to,coin): return A.h.seal(A.h.request(dict(ins=[],to=to.h.addr(1)+(100,b''),vbal=-SUB,tr=(coin,[]),cap=9,lmax=999),R(8)),A.d)
ac=[Ac() for _ in range(64)]; keyless=[a for a in ac if not a.d.k.k]; T=keyless[0]
print('accounts without a key',len(keyless),'of 64; their kd values',len({a.h.kd for a in keyless}))
for off in(0,1):
    OFF.update(['tries']*off); print('deposits refused of 400,',('all tries','one try')[off],sum(not deposit(a,T,[b'\1'+R(31)]) for a in ac[:8] for _ in range(50)))
OFF.clear(); V=[Full()]; P=Pruned(3)
def blk(*x):
    B=block(P,x,T.d.to)
    if type(P.add(B)) is str: return False
    V[0]=Full(V[0],B,P.un[-1][3]); return True
blk(); c=dict(asked=0,answered=0,logged=0,mined=0); own=0
for a in ac[:24]:      # each account gets a note from an account without a key, and then asks to spend it
    coin=[q for q,x in V[0].ut.items() if x==(T.d.to,SUB)][-1:]; assert blk(T.h.release(V[0],deposit(T,a,coin),V[0].t,1,R(8)))
    q=a.h.request(dict(ins=a.h.bal(V[0])[-1:],to=T.h.addr(2)+(5,b''),cap=3,lmax=999),R(8)); n=len(a.d.log); Q=a.h.seal(q,a.d)
    c['asked']+=1; c['answered']+=bool(Q); c['logged']+=len(a.d.log)-n; own+=bool(Q) and not a.d.k.k
    if Q: c['mined']+=blk(a.h.release(V[0],Q,V[0].t,1,R(8)))
print(c,'answered without a key',own)
