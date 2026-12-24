# Directed controls for the table of what opens.
from privacy import *
def nfopen(drop):
    s=World(drop); P=s.P; a,b=s.acc; p=b.plan([],[(a.pk(0),5)],(b.pk(0),0,0),-5,7,z=s.z()); N=p.outs()[0]; s.show('open',N.pk,N.v,N.psi,N.rcm)
    q=a.plan([(0,N)],[],(a.pk(1),5,0),z=s.z()); s.jobs(q,0); f=q.form(Chain(P),0,0); s.show('rel',s.body(f)); return s.opn(f.pairs[0][0])
print('payer + prover of S opens the nullifier: full',nfopen(()),'; nk dropped from mk',nfopen((('mk',0),)),'; ak dropped',nfopen((('mk',1),)))
s=World(()); a,b=s.acc; a.plan([],[(55,5)],(55,0,0),-5,7,z=3); p=b.plan([],[(55,5)],(55,0,0),-5,7,z=3); s.show('corrupt',b.sk); print('chosen z reused, then Corrupt: order and mask coins known',all(s.known(x) for x in p.rd))
C=collections.Counter
for d in [('mk',0),('mk',1),('own',1),('pk',0),('link',1)]: print('random, drop',d,dict(total(pmap(lambda s:table(s,drop=(d,),cnt=C()),range(500)))),flush=True)
