# Aimed plays, each with one clause or premise dropped and with all in force. Advantage = |Pr[out 1 | side 0] - Pr[out 1 | side 1]|, a stop being seen.
from game import *
AC={'A':('single','l',[(1,0)],1),'B':('single','l',[(2,0)],1),'V':('single','l',[(3,0)],1),'P':('single','l',[(4,0)],1)}
def world(b,seed,off,V=(),ac=AC,weak=False):
    r=random.Random(seed); cfg=Cfg(off,NG=8); O=Orc(r,weak=weak); K=Kem(r,cfg); return Game(RealB(Real(O,K,cfg,ac,r),b),ac,V,cfg),random.Random(seed+1)
st=lambda a:a==STOP or (isinstance(a,tuple) and a[:1]==(STOP,))
req=lambda pay,a='P',br=0,**k:dict(dict(a=a,br=br,ins=[],pay=pay,vret=0,cap=0,vb=-sum(y[1] for y in pay),id=7,ebar=9),**k)
D=lambda a,par=1:('A',a,par,'none')
def pay(G,r,par,k,pk,hr,ke,br=0,ch=None):
    xi=r.getrandbits(256); tx=(1,)*TL[par]; P=G.P; ch=ch or Chain()
    F,ns,_=foreign(P,r,[(pk,3,lambda psi:P.H('rcm',P.sd(xi,P.fp(par,k,pk,hr),3,tx,hr),psi))],lambda F,ns:(par,(1,2),(made(P,r,par,k,pk,ke,xi,ns[0],tx,0),)),br,0); return ch.add([F]),ns[0]
def STR(G,r): t,S=G.move('Addr',(D('A'),1),(D('B'),1)); return st(G.move('Plan',req([(('str',S),1,(0,))]),req([(('name',D('B')),1,(0,))])))
def KW(G,r):
    t,S=G.move('Addr',(D('A'),1),(D('B'),1)); ch,N=pay(G,r,1,S[0],S[1],G.P.hr(S[3],S[1],S[2]),S[3]); x=(('W','A',S[0]),('w',N),ch); return st(G.move('Credit',x,x))
def TOLD(G,r):
    t,_=G.move('Addr',(('B',1),0),(('B',1),0)); kw=5+B120; a=G.move('Plan',req([(('name',('W','A',kw)),1,(0,))]),req([(('name',t[1]),1,(0,))]))
    if st(a): return 0
    a=G.move('Tell',('P',0,0),('P',0,0)); return not st(a) and a[3]==kw
def KSP(G,r):
    _,S=G.move('Addr',(D('A'),1),(D('A'),1)); G.move('Addr',(D('B'),1),(D('B'),1)); G.move('Plan',req([(('name',D('A')),1,(0,))]),req([(('name',D('B')),1,(0,))])); x=(0,Chain(),0,0); F=G.move('Rel',x,x); P=G.P
    return any((e[1]^P.p1(P.mu(0,S[3],P.H('hc',e[0]))))%B128==S[0] for e in F['memo'][2])
def WF(G,r):
    G.move('Addr',(D('A'),0),(D('A'),0)); q=req([(('name',D('A')),1,(0,))]); a=G.move('Plan',q,q); _,S=G.move('Addr',(D('A'),1),(D('B'),1)); return bool(a)==(S[3][1]&1==0)
def LEN(G,r):
    G.move('Addr',(D('A'),0),(D('A'),0)); a=G.move('Plan',req([(('name',D('A')),1,(0,))]),req([(('name',D('A')),1,(0,0,0))]))
    if st(a): return 0
    x=(0,Chain(),0,0); return len(G.move('Rel',x,x)['memo'][2][0][4])==2
def PARTS(G,r): _,S=G.move('Addr',(D('A'),1),(D('B'),1)); return S[1]<B192
def XV(G,r):
    t,S=G.move('Addr',(D('V'),1),(D('B'),1)); P=G.P; ik=G.iks['V',2]; ke=P.K.ke(P.gen(ik,2,P.H('pick',ik,2,S[0])%8)); ch,N=pay(G,r,2,S[0],S[1],P.hr(ke,S[1],P.H('at',ik,2,S[0],S[1])),ke)
    return G.move('Credit',(t[0],('w',N),ch),(t[1],('w',N),ch)) is True
def LINK(G,r):
    "a flat key outside Gen's range, two plans: one payer or two"
    S=(9+B120,11,12,('flat',13,14)); y=[(('str',S),1,(0,))]; G.move('Plan',req(y),req(y)); G.move('Plan',req(y,id=8),req(y,a='A',id=8)); x=[(n,Chain(),0,0) for n in(0,1)]; f=[G.move('Rel',u,u) for u in x]; return f[0]['memo'][2][0][5]==f[1]['memo'][2][0][5]
dup=dict(AC,A=('shared','x',[(1,'x'),(1,'y')],2),B=('shared','x',[(2,'x'),(5,'x')],2)); one=dict(dup,A=('shared','x',[(1,'x'),(6,'x')],2))
N=400
def adv(f,off,bind=False,**k):
    o=[]
    for b in(0,1):
        c=0
        for i in range(N):
            G,r=world(b,1000*i+b*7,off,**k); G.cfg.bind=bind; c+=bool(f(G,r))
        o.append(c/N)
    return '%.2f (%.2f, %.2f)'%(abs(o[0]-o[1]),*o)
for nm,f,wk,fu in [('string written',STR,dict(off=['loose.str']),dict(off=[])),('index written',KW,dict(off=['loose.k']),dict(off=[])),
   ('written index told',TOLD,dict(off=['loose.told']),dict(off=[])),('key space {0}',KSP,dict(off=['ss0']),dict(off=[])),('Gen keys fail test',WF,dict(off=['wfbit']),dict(off=[])),('text length',LEN,dict(off=['freelen']),dict(off=[])),
   ('equal parts',PARTS,dict(off=[],ac=dup,weak=True),dict(off=[],ac=one,weak=True)),('cross-version',XV,dict(off=['In.ver'],V=[('V',2)]),dict(off=[],V=[('V',2)])),('flat key: mask unbound / bound',LINK,dict(off=[]),dict(off=[],bind=True))]:
    print('%-40s dropped %s   in force %s'%(nm,adv(f,**wk),adv(f,**fu)),flush=True)
# a copied entry: secret words that true scans put into calls
bad=tie=0
for i in range(N):
    G,r=world(0,i,[]); R=G.B.R; t,_=G.move('Addr',(('A',1),0),(('A',1),0)); q=lambda z:req([(('name',t[z]),1,(0,))]); G.move('Plan',q(0),q(1)); x=(0,Chain(),0,0); F=G.move('Rel',x,x); e=F['memo'][2][0]
    mu=e[5]^R.p5(R.rg['P',1]['ovk'],R.H('hc',e[0]),0); Fo,ns,_=foreign(R,r,[(1,1,lambda p:2)]*2,lambda F_,n:F['memo'],0,0); ch=Chain().add([Fo])
    R.O.log=[]; R.scan('P',ch); bad+=any(p[0]=='P1' and p[1]==mu for p in R.O.log); R.O.log=[]; L=R.scan('A',ch); tie+=any(p[0]=='pick' and p[3]==R.ad[t[0]]['k'] for p in R.O.log); assert not L
print('copied entry in a foreign form: Out unmasks the secret mu and hashes it in',bad,'of',N,'; In reads the secret index in',tie,'of',N,'; nothing is listed')
