# What the address tag at and the word hr in the seed of a note are for. The sender encapsulates, so it knows the KEM key of its entry.
# Each play counts the runs in which a reader lists the sender's entry; the sender puts 0 for a word that it does not know.
from game import *
AC={'A':('single','l',[(1,0)],1)}; NG=8
def world(seed,off):
    r=random.Random(seed); cfg=Cfg(off,NG=NG); R=Real(Orc(r),Kem(r,cfg),cfg,AC,r); return R,r
def send(R,r,k,pk,hr,fp,ke):
    xi=r.getrandbits(256); tx=(1,)
    F,ns,_=foreign(R,r,[(pk,3,lambda psi:R.H('rcm',R.sd(xi,fp,3,tx,hr),psi))],lambda F,ns:(1,(1,2),(made(R,r,1,k,pk,ke,xi,ns[0],tx,0),)),0,0)
    return (k,ns[0]) in R.scan('A',Chain().add([F]))
def honest(R,r): k,pk,at,ke=R.string(('A','A',1,1)); hr=R.hr(ke,pk,at); return send(R,r,k,pk,hr,R.fp(1,k,pk,hr),ke)
def other_pk(R,r):
    "the sender holds the string and pays a pk of its own under the string's index, tag and key"
    k,_,at,ke=R.string(('A','A',1,1)); pk=r.getrandbits(256); hr=R.hr(ke,pk,at); return send(R,r,k,pk,hr,R.fp(1,k,pk,hr),ke)
def probe(R,r,with_fp):
    "the sender holds one string, and of a second address of the account only k, pk and perhaps fp; it uses the key of the first"
    ke=R.string(('A','A',1,1))[3]; k,pk,at,k2=R.string(('A','A',1,2)); hr=R.hr(ke,pk,0)
    return send(R,r,k,pk,hr,R.fp(1,k,pk,R.hr(k2,pk,at)) if with_fp else R.fp(1,k,pk,hr),ke)
def shared(R,r): return R.string(('A','A',1,1))[3]==R.string(('A','A',1,2))[3]
N=400
print('runs',N,'keys',NG,'runs in which the two addresses share a key',sum(shared(*world(i,[])) for i in range(N)))
for nm,f,base in (('honest payment',honest,[]),('other pk, reader without the test of pk',other_pk,['In.pk']),('second address from k, pk',lambda R,r:probe(R,r,0),[]),('second address from k, pk, fp',lambda R,r:probe(R,r,1),[])):
    print('%-40s'%nm,' '.join('%s %d'%(m or 'true code',sum(bool(f(*world(i,base+[m]*bool(m)))) for i in range(N))) for m in('','hr.at','sd.hr')))
