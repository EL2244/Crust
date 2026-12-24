# steps.py : a K step inside a branch (64, then 256 from era 65); one approval serves both types
import os
for k,v in dict(BR='0:M:64+256',T0=64*16).items(): os.environ.setdefault(k,str(v))
from parties import *
def why(f):
    try: f(); return 'valid'
    except Bad as e: return 'refused '+str(e)
W=Twin(); a,b=Device(b'a'*32),Device(b'b'*32); A,B=Host(a,4),Host(b); fr=lambda *i:G('fr',*i); W.mine(mint=[a.addr(4,le(i,12))+(10**7,) for i in range(12)]); W.mine(n=15); N=A.notes(W.F); M=not isQ(0)
p=[A.ask(A.plan(W.F,[(b.addr(0,i),100+i,b'')],fr(i),ins=N[i:i+1],far=9999)) for i in range(10)]; r=lambda i:A.release(p[i],A.prove(p[i],W.F,fr(i,W.F.t)),W.F); old=[r(i) for i in range(6)]; W.mine(n=3); new=[r(i) for i in range(5,10)]
print('K',[lib(1,ix(x.f.l)).K for x in old+new],'bytes',len(old[0].wire()),len(new[0].wire()),'presses',len(a.log),'same m',old[5].f.m==new[0].f.m)
print('one list, two steps:',why(lambda:Full(W.F.b).add(mine(W.F,[join(old[:4]+new[1:5])]))),'| one node:',M and why(lambda:Full(W.F.b).add(mine(W.F,[merge(W.F,join(old[:2]+new[1:3]))]))),'| old tree under a new node:',M and why(lambda:Full(W.F.b).add(mine(W.F,[merge(W.F,join([merge(W.F,join(old[:3]))]+new[1:3]))]))),'| new leaf under an old node:',M and why(lambda:merge(W.F,join(old[:2]+new[1:3]),ty=-2)),'| both proofs of one plan:',why(lambda:mine(W.F,[join(old[5:]),join(new[:1])])),'| old body on the new anchor:',why(lambda:bare(Rel(new[0].f.but(stubs=old[5].f.stubs),old[5].b,old[5].ab)).check(W.F)))
g=lambda x:join([merge(W.F,join(x[:4])),x[4]]) if M else join(x[:5]); x=W.mine([join([g(old),g(new)])]); print('block with two steps',len(x),'payee',B.bal(W.F),W.n); assert B.bal(W.F)==1045 and len(a.log)==10
