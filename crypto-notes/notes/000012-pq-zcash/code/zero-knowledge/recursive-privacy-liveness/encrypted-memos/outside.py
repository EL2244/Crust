# Plays outside the game: three against mutants that no play of the game can use, and one on a chain that is not tame.
# Each counts the runs, of N, in which the event happens.
from game import *
AC={'A':('single','l',[(1,0)],1),'P':('single','l',[(4,0)],1)}
def world(seed,off):
    r=random.Random(seed); cfg=Cfg(off,NG=8); R=Real(Orc(r),Kem(r,cfg),cfg,AC,r); return R,r
req=lambda a,pay:dict(a=a,br=0,ins=[],pay=pay,vret=0,cap=0,vb=-sum(y[1] for y in pay),id=7,ebar=9)
def copied(R,r):
    "flag A6: the payee's In reads its own (k, pk) from a closed entry that is copied beside other commitments"
    X=('A','A',1,1); R.plan(0,req('P',[(('name',X),1,(0,))]),[True]); F=R.release(0,Chain(),0,0); n=len(F['pairs'])
    Fo,_,_=foreign(R,r,[(1,1,lambda p:2)]*n,lambda F_,ns:F['memo'],0,0); R.O.log=[]; L=R.scan('A',Chain().add([Fo])); assert not L
    x=R.ad[X]; return ('at',R.rg['A',1]['ik'],1,x['k'],x['pk']) in R.O.log      # In makes this call only after its test of pk
def mint(R,r):
    "an observer who is shown only the address key of an honest mint recognizes the mint"
    d=r.getrandbits(256); xk=R.u('mint.xk',R.rg['A',1]['xk']); k=R.H('mi',xk,d)%B120+B120+B127; pk=R.pk('A',k); kappa=R.H('own',R.H('mr',xk,d),pk)
    L=R.scan('A',Chain().add([dict(mint=kappa,id=5,v=2,d=d,leaf=R.H('cm',kappa,R.H('mint',5),2))])); assert [y[0] for y in L]==[k]
    return R.H('own',R.H('mr',0,d),pk)==kappa
def change(R,r):
    "a holder of ik who is shown the change's index and address key pays that address, and In lists the note"
    R.plan(0,req('A',[]),[]); x=R.ad['C',0]; k,pk=x['k'],x['pk']; ik=R.rg['A',1]['ik']; ke=R.K.ke(R.gen(ik,1,R.H('pick',ik,1,k)%8)); hr=R.hr(ke,pk,R.H('at',ik,1,k,pk)); xi=r.getrandbits(256); tx=(1,)
    F,ns,_=foreign(R,r,[(pk,3,lambda psi:R.H('rcm',R.sd(xi,R.fp(1,k,pk,hr),3,tx,hr),psi))],lambda F,ns:(1,(1,2),(made(R,r,1,k,pk,ke,xi,ns[0],tx,0),)),0,0)
    return (k,ns[0]) in R.scan('A',Chain().add([F]))
def opened(R,r):
    "the last clause of T1: a foreign version holds an opened output's pair in its position, beside the copied memo, and In lists the note"
    X=('A','A',1,1); R.plan(0,req('P',[(('name',X),1,(0,))]),[True]); F=R.release(0,Chain(),0,0); N=R.note(('P',0,0)); pl=R.pl[0]['order'].index(('P',0,0))
    Fo,_,_=foreign(R,r,[(1,1,lambda p:2)]*len(F['pairs']),lambda F_,ns:F['memo'],0,0); Fo['pairs']=Fo['pairs'][:pl]+((R.cm(N),N[2]),)+Fo['pairs'][pl+1:]
    return (R.ad[X]['k'],N) in R.scan('A',Chain().add([Fo]))
N=400
print('runs',N)
for nm,f,m in (('copied entry: In passes its test of pk',copied,'P2.cm'),('mint recognized from pk',mint,'mint.xk'),('change address paid through In',change,'kc.public')):
    print('%-40s true code %d  %s %d'%(nm,sum(bool(f(*world(i,[]))) for i in range(N)),m,sum(bool(f(*world(i,[m]))) for i in range(N))))
print('%-40s true code %d'%('opened output in a foreign version',sum(bool(opened(*world(i,[]))) for i in range(N))))
