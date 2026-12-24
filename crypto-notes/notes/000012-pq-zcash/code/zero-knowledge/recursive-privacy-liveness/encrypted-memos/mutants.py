# Aimed plays against three code mutants. In the first two, output 1 = Credit answers true.
from game import *
AC={'B':('single','l',[(2,0)],1),'V':('single','l',[(3,0)],1),'P':('single','l',[(4,0)],1)}; VW=[('V',1),('V',2)]
def world(b,seed,off):
    r=random.Random(seed); cfg=Cfg(off,NG=8); O=Orc(r); K=Kem(r,cfg); return Game(RealB(Real(O,K,cfg,AC,r),b),AC,VW,cfg),random.Random(seed+1)
req=lambda pay,a='P',**k:dict(dict(a=a,br=0,ins=[],pay=pay,vret=0,cap=0,vb=-sum(y[1] for y in pay),id=7,ebar=9),**k)
D=lambda a:('A',a,1,'none')
def two(G,r,X,k,pk,ct=None):
    "one foreign note on two chains, with a crafted entry (left) and without (right)"
    P=G.P; ik=G.iks['V',1]; dk=P.gen(ik,1,P.H('pick',ik,1,k)%8); ke=P.K.ke(dk); hr=P.hr(ke,pk,P.H('at',ik,1,k,pk)); xi=r.getrandbits(256); tx=(1,)
    def ent(N):
        if ct is None: return made(P,r,1,k,pk,ke,xi,N,tx,0)
        hc=P.H('hc',ct); mu=P.mu(P.K.dec(dk,ct)[1],ke,hc); cm=P.cm(N); return (ct,k^P.p1(mu),pk^P.p2(mu,cm),xi^P.p3(mu,cm),P.e4(xi,hc,P.box(N[1],k,0,tx)),1,2)
    F,ns,_=foreign(P,r,[(pk,3,lambda psi:P.H('rcm',P.sd(xi,P.fp(1,k,pk,hr),3,tx,hr),psi))],lambda F,ns:(1,(1,2),(ent(ns[0]),)),0,0)
    return G.move('Credit',(X,('w',ns[0]),Chain().add([F])),(X,('w',ns[0]),Chain().add([dict(F,memo=(1,(1,2),()))]))) is True
def INNER(G,r):
    q=req([('own',1,(0,))],a='V'); G.move('Plan',q,q); N,xi,hr,k,tx=G.move('Tell',('P',0,0),('P',0,0)); return two(G,r,('O',0,0),k,N[0])
def VALID(G,r):
    _,S=G.move('Addr',(D('V'),1),(D('V'),1)); G.move('Addr',(D('B'),0),(D('B'),0)); q=req([(('name',D('B')),1,(0,))]); G.move('Plan',q,q); x=(0,Chain(),0,0); F=G.move('Rel',x,x)
    return two(G,r,D('V'),S[0],S[1],F['memo'][2][0][0])
N=400
for nm,f,m in (('In without the inner test',INNER,'In.inner'),('In without validity',VALID,'valid')):
    for base in ([],['In.ver']):
        o=[[sum(bool(f(*world(b,1000*i+7*b,base+off))) for i in range(N))/N for b in(0,1)] for off in([m],[])]
        print('%-28s %-14s mutant %s  true code %s'%(nm,'account rings' if base else 'version rings',o[0],o[1]),flush=True)

def SORT(G,r):
    "left pays a closed payee, then an exposed one; right pays them the other way round; output 1 = the exposed entry stands first"
    G.move('Addr',(D('B'),0),(D('B'),0)); dk=(5,6); P=G.P; S=(9+B120,11,12,P.K.ke(dk)); c=(('name',D('B')),1,(0,)); e=(('str',S),1,(0,))
    G.move('Plan',req([c,e]),req([e,c])); x=(0,Chain(),0,0); F=G.move('Rel',x,x); return P.K.dec(dk,F['memo'][2][0][0])[0]
o=[[sum(bool(SORT(*world(b,1000*i+7*b,off))) for i in range(N))/N for b in(0,1)] for off in(['sort'],[])]
print('entries left unsorted                       mutant %s  true code %s'%tuple(o))
