# aimed scenes on joint_wallet: times a debt is paid, lengths of waits; each line counts outcomes over seeds
import sys,copy
from scenes import *
from collections import Counter as C
def al(s):
    while s.w[0].anc().l%P.E!=P.lag+1: s.go()
def waitq(s,A,a,N=400,**k):
    n=0
    while n<N:
        q,f=s.pay(A,a,**k)
        if f: return n,q,f
        if isinstance(q,dict): q['stop']=True
        s.go(); n+=1
    return n,q,None
e=lambda n:round(n/P.E,2)
def two(sd,held,**fl):
    W.setR(**fl); s=S(seed=sd,mints=4); A,B=s.w; a=B.issue(); s.paid(A,a,gap=P.fin+4); al(s)
    for _ in range(2):
        p=s.pay(A,a)[0]; p['stop']=not held
    return e(waitq(s,A,a,debt=50)[0])
def chain(sd,k,**fl): # k queued requests behind one hole; each released form is dropped
    W.setR(**fl); s=S(seed=sd,mints=6); A,B=s.w; a=B.issue(); s.paid(A,a,gap=P.fin+4); al(s); s.pay(A,a)[0]['stop']=True; s.paid(A,a,7,gap=5); t0=s.tip.l; o=[]
    for j in range(k): n,q,f=waitq(s,A,a,debt=50+j); o.append((e(s.tip.l-t0),q['m'] if f else q))
    return tuple(o)
def steal(sd,**fl): # two cancels bar a; just before lapse one request to a stranger takes both notes, dropped
    W.setR(**fl); s=S(seed=sd,n=3,mints=3); A,B,D=s.w; a=B.issue(); s.paid(A,a,gap=P.fin+4); al(s); t0=s.tip.l
    ps=[s.pay(A,a)[0] for _ in range(2)]
    for p in ps: p['stop']=True
    s.go(2*P.E+1); tot=sum(x[0].v for x in A.live()); sm=min(x[0].v for x in A.live() if x[0] not in [n for p in ps for n in p['plan'].ins])
    keep=[x[0] for x in A.live() if x[0].v==sm][0]; A.gone[keep.cm]=(s.tip,b'x'); r,fr=s.pay(A,D.issue(),v=tot-sm-20); del A.gone[keep.cm]
    if not fr: return r
    waitq(s,A,a,debt=50); return e(s.tip.l-t0)
def lone(sd): # all notes in one live dropped plan, big change; second request to a stranger
    W.setR(); s=S(seed=sd,n=3,mints=1); A,B,D=s.w; s.go(4); al(s)
    p,f=s.pay(A,B.issue(),v=1500); n,q,f=waitq(s,A,D.issue(),N=200,debt=50); return e(n),len(p['plan'].ins),bool(f)
def rival(sd):
    W.setR(); s=S(seed=sd,n=3,mints=2); A,B,D=s.w; s.go(4); p,f=s.pay(A,B.issue(),debt=9); p['stop']=True; al(s)
    o=[x[0] for x in A.live() if x[0] not in p['plan'].ins]
    for n in o: A.gone[n.cm]=(s.tip,b'x')
    r,fr=s.pay(A,D.issue())
    for n in o: del A.gone[n.cm]
    n,q,f=waitq(s,A,B.issue(),N=200,debt=9); return e(n),bool(f)
def below(sd): # fork re-mines lost p at or below W after doubted q left: no trigger
    W.setR(); s=S(seed=sd,n=3,mints=2); A,B,D=s.w; s.go(4); p,f=s.pay(A,B.issue(),debt=8); A=s.wipe(0,0); n,q,fq=waitq(s,A,D.issue(),N=30,debt=9)
    t=A.trig; s.fork(P.fin,[f]); s.go(2,A); ok=f.cmchg in s.tip.leaf; g=A.form(q,2); n,q2,f2=waitq(s,A,D.issue(),N=120,debt=9); s.mine([fq,g,f2]); return ok,A.trig-t,bool(g),e(n),s.n(9)
def clone(sd,ses): # no session at a request; a copy paid the debt since the last session
    W.setR(); s=S(seed=sd,n=3,mints=3); A,B,D=s.w; s.go(4); a=B.issue(); X=copy.deepcopy(A); s.pay(X,D.issue()); p,f=s.pay(X,a,debt=9); s.mine([f])
    for _ in range(4): s.mine()
    if ses: s.sync(A); s.sync(A)
    q,fq=s.pay(A,a,debt=9,maybe=False); s.mine([fq]); return s.n(9)
def stale(sd): # intact: p mined since the last session; named retry on the stale view
    W.setR(); s=S(seed=sd,mints=3); A,B=s.w; s.go(4); a=B.issue(); p,f=s.pay(A,a,debt=9); s.mine([f]); s.mine(); s.mine(); q,fq=s.pay(A,a,debt=9); s.mine([fq]); s.go(P.fin+4); r=s.pay(A,a,debt=9)[0]; return s.n(9),bool(fq),r if isinstance(r,str) else 'new'
def lent_trigger(sd): # trigger; older lent record on a final input, retry
    W.setR(); s=S(seed=sd,n=3,mints=3); A,B,D=s.w; s.go(6); p,f=s.pay(A,B.issue(),debt=9,lent=True); X=copy.deepcopy(A); s.mine([s.pay(X,D.issue())[1]]); s.go(4,A); n,q,fq=waitq(s,A,B.issue(),N=99,debt=9,maybe=False); s.mine([fq]); s.mine([adv(s,p)]); return p['lent'],A.trig,e(n),s.n(9)
def run(n,fn,*a,N=8,**k):
    def g(i):
        try: return fn(i,*a,**k)
        except Exception as x: return 'ERR '+repr(x)[:70]
    print(n,a,k,dict(C(g(i) for i in range(N))),flush=True)
def listed(sd,other,**fl):
    W.setR(**fl); s=S(seed=sd,mints=3); A,B=s.w; s.go(4); p,f=s.pay(A,B.issue(),debt=9); s.mine([f])
    for _ in range(P.fin+4): s.mine()
    s.sync(A); s.go(2,A)
    if other: s.paid(A,B.issue(),gap=4)
    q,fq=s.pay(A,B.issue(),debt=9); s.mine([fq]); return s.n(9)
def killed(sd,**fl):
    W.setR(**fl); s=S(seed=sd,n=3,mints=2); A,B,D=s.w; s.go(4); a=B.issue(); s.pay(A,D.issue()); p,f=s.pay(A,a,debt=9); r_=W.Wallet.restore; W.Wallet.restore=lambda x,a_,b_:0; A=s.wipe(0,0); W.Wallet.restore=r_; A.killed(s.srv,s.tip)
    n,q,fq=waitq(s,A,a,N=14,debt=9); s.mine([fq]); s.mine([f]); return s.n(9),n
def reread(sd,low,**fl):
    W.setR(**fl); s=S(seed=sd,n=3,mints=1); A,B,D=s.w; x,fx=s.paid(D,A.issue(),v=500,gap=4); only(s,A,s.cm(x)); p,f=s.pay(A,B.issue(),debt=9); A=s.wipe(0,0); A.wipe=(10**6,xl(10**6))+A.wipe[2:]
    waitq(s,A,B.issue(),N=3,debt=9); l=s.tip.l; A.rereadW([[l,l,10**6],[l,1,10**6],[l,1,2]][low]); n,q,fq=waitq(s,A,B.issue(),N=80,debt=9); s.mine([fq]); s.mine([f]); return s.n(9),n
def latebirth(sd,**fl):
    W.setR(**fl); s=S(seed=sd,mints=2); A,B=s.w; p,f=s.paid(A,B.issue(),gap=2*P.E); o=B; B=W.Wallet(o.k,s.gen,{},s.g,o.name); c=s.tip.path[s.tip.l-4]
    B.tip=B.cur=B.aud=B.head=c; B.base=B.birth=c.l; B.closed=c.l//P.E; B.pv=[c.l,c.l]; s.w[1]=B; B.sync(s.srv,s.tip,free=True); s.go(3,B); B.resync(W.Server(),s.tip); return s.cm(p) not in B.notes
def misnamed(sd,kind,late): # labels spent (V = 1); the user names a barring plan of another debt; held forms are then mined first or last
    W.setR(V=1); s=S(seed=sd,mints=6); A,B=s.w; a=B.issue(); s.paid(A,a,gap=P.fin+4); al(s)
    if kind=='two': ps=[s.pay(A,a,debt=60+j) for j in range(2)]
    else: W.R.b=W.R.lagT=0; s.go(1); ps=[s.pay(A,a,debt=60)]; s.paid(A,a,7,gap=1)
    bar=s.pay(A,a,debt=50)[0]; ps[0][0]['debt']=50; n,q,f=waitq(s,A,a,N=60,debt=50); h=[x[1] for x in ps]
    for x in ([[f],h] if late else [h,[f]]): s.mine(x)
    s.go(5); return bar if isinstance(bar,str) else 'free',n,'new paid %d'%s.n(50),'named paid %d'%s.n(60),'credited' if all(s.cm(p) in B.notes for p in [q]+[x[0] for x in ps] if s.cm(p) in s.tip.leaf) else 'MISS'
print('times paid')
run('final payment listed at the retry',listed,0); run('same, list cut to recent sends',listed,0,hide=1,listunshown=0); run('option: hidden once listed at another request',listed,1,hide=1); run('same, user forgets',listed,1,hide=1,mem=0); run('user forgets, whole list',listed,1,mem=0)
run('kill after the token (paid, waits)',killed); run('same',killed,token=0)
run('W read anew, one length high',reread,0); run('one high, one low',reread,1); run('two low',reread,2); run('not read anew',reread,0,Wmedian=0)
run('copy paid, no session',clone,0); run('copy paid, session',clone,1); run('stale view',stale); run('mined below W',below); run('lent record after a foreign row',lent_trigger)
print('note hidden by a late birth'); run('resync',latebirth); run('resync',latebirth,fromstart=0)
print('waits in epochs')
run('two held, word',two,1,word=1); run('chain, word',chain,5,word=1); run('two cancelled',two,0,N=4); run('two held',two,1,N=4); run('lone',lone,N=4); run('rival',rival,N=4); run('chain',chain,3,N=4); run('steal',steal,N=4)
print('naming a plan of another debt')
for k in ('two','eight'):
    for l in (1,0): run('named',misnamed,k,l)
