# aimed deletions of the reader's tests
from liars import *
from liars import _S
for ledger in (1,2):
    setup(lgE=7,lag=40,lgL=8,ledger=ledger); Q.rclear=300; Q.deep=32; Q.small=0; Q.clear=1; r=random.Random(5); L.seed(C.c_uint64(9))
    a,b=[d.Acct(b'a',i) for i in range(2)],[d.Acct(b'b',i) for i in range(2)]; N_=Node(); h=d.Host(a[0]); o=d.pubout(a[0],0,10**9,b'x'); s=b[0].addr(5)[0]
    def run_(n):
        for _ in range(n): N_.add(raw=junk(len(N_),4) if len(N_)>24 else [])
    def pay(to,c,**k): p=h.send(N_,to,c,**k); d.press(p); return d.form(p,p.b+(p.b&1))
    run_(20); N_.add(outs=[o]); run_(20); N_.add([pay([],b'1',pub=o[0])]); run_(19); N_.add([pay([(s,50000,b'')],b'2')]); run_(22); c=Reader(b).sync(blank(16),_S(N_))[0]; q0=Reader([d.Acct(b'q',0)]).sync(blank(16),_S(N_))[0]
    f=pay([(s,60000,b'')],b'3'); tw=twin(f[0],0,r,'W',len(N_)); off=twin(f[0],0,r,'off',len(N_)); N_.add([f],raw=[tw,off]); run_(16); A0=f[0].A[0]
    tb=_S(N_).table(('A',0))[0]; rows=[tb[i:i+RW] for i in range(0,len(tb),RW)]; rt=next(x for x in rows if tw.A[0] in x); ry=next(x for x in rows if A0 in x)
    class Dup(_S):
        def ask(s,t,pl): return [rt if x==ry else x for x in _S.ask(s,t,pl)]
    class Swap(_S):
        n_=0
        def ask(s,t,pl): s.n_+=t[0]=='A'; return None if s.n_>1 else [rt if x==ry else ry if x==rt else x for x in _S.ask(s,t,pl)]
    class All(_S):
        def ask(s,t,pl): return [bytes(RW) for _ in pl]
    class Omit(_S):
        def feed(s,k):
            x=_S.feed(s,k); u=s.n.unit(k); c=[e for e in u['c'][:u['n']] if e.W!=I(A0[:8])]; l=S(40*len(c)+64); return x[0],x[1],l[:L.enc((Cut*(len(c)+1))(*c),len(c),k,l)],x[3]
        def table(s,t): x,w=_S.table(s,t); return (x.replace(rt,b'').replace(ry,b''),w) if t[0]=='A' else (x,w)
    for nm,sv,cut in (('held',Dup,64),('class',Swap,1),('index',Omit,64)):
        for of in ((),(nm,)):
            Q.cut=cut; R=Reader(b,off=of); n,_,st=R.sync(c,sv(N_)); n2,_,s2=R.sync(n,_S(N_)); print('ledger',ledger,nm,'off' if of else 'on ',st,'| then true:',s2,'exact',R.recs(n2)[0].state()==d.Rec(b[0]).scan(N_,16,n2['a']).state())
    Q.cut=64
    for of in ((),('pads',)): print('ledger',ledger,'pads','off' if of else 'on ','all spoilt: payee',Reader(b,off=of).sync(c,All(N_))[2],'idle',Reader([d.Acct(b'q',0)],off=of).sync(q0,All(N_))[2])
