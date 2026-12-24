# a hostile host grinds two thin presses on one link to one (dt, w): both must be found
from liars import *
from liars import _S
ledger=int(sys.argv[1]); setup(lgE=7,lag=40,lgL=8,ledger=ledger); Q.rclear=300; Q.deep=32; Q.small=0; Q.clear=1; r=random.Random(6); L.seed(C.c_uint64(10))
a,b=d.Acct(b'a'),d.Acct(b'b'); N_=Node(); h=d.Host(a); o=[d.pubout(a,i,10**9,b'x') for i in(0,1)]; s=b.addr(5)[0]
def run_(n,ch=None):
    ch=ch or N_
    for _ in range(n): ch.add(raw=junk(len(ch),4) if len(ch)>24 else [])
fm=lambda p:(d.press(p),d.form(p,p.b+(p.b&1)))[1]
run_(20); N_.add(outs=o); run_(20); N_.add([fm(h.send(N_,[],b'%d'%i,pub=o[i][0])) for i in(0,1)]); run_(19); N_.add([fm(h.send(N_,[(s,50000,b'')],b'2'))]); run_(19)
p0=h.copy().send(N_,[(s,60000,b'')],b'3'); R=d.Rec(a).scan(N_,0,p0.b); ns=[n for c,n in R.notes.items() if c not in R.spent]; T_=[{},{}]; i=0
while 1:
    i+=1; k=i&1; p=d.plan(a,N_,p0.b,[ns[k]],[dict(p0.pays[0],v=60000+k)],B(i,4)); w=p.head['A'][0][:3]
    if w in T_[1-k]: q=d.plan(a,N_,p0.b,[ns[1-k]],[dict(p0.pays[0],v=60001-k)],B(T_[1-k][w],4)); break
    T_[k][w]=i
f,g=fm(p),fm(q); print('ledger',ledger,'plans',i,'tops equal',f[0].memo[2:7]==g[0].memo[2:7],f[0].memo[10:15]==g[0].memo[10:15])
for gap in (0,9):
    F=N_.fork(len(N_)); x=F.add([f]+[g]*(not gap)); run_(gap,F); x+=F.add([g]*bool(gap)); run_(14,F)
    tb=_S(F).table(('A',0))[0]; rows=[tb[j:j+RW] for j in range(0,len(tb),RW)]; rf=next(y for y in rows if f[0].A[0] in y); rg=next(y for y in rows if g[0].A[0] in y)
    class Sub(_S):
        def ask(s,t,pl): return [rf if y==rg else y for y in _S.ask(s,t,pl)]
    for w in (a,b): Rd=Reader([w]); n,_,st=Rd.sync(blank(16),_S(F)); print(' gap',gap,x,st,'exact',Rd.recs(n)[0].state()==d.Rec(w).scan(F,16,n['a']).state(),'credits',len(Rd.recs(n)[0].notes),'| one row for both:',Rd.sync(blank(16),Sub(F))[2])
