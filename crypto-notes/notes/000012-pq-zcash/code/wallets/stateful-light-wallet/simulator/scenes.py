# scripted traces; each returns True when the fault shows, or a count, wait or size. usage: scenes.py WALLET_MODULE [scenes]; "rule" is the outcome at the flags in force (SET, and the flags that a scene sets to isolate one rule), -flag with one more off, +flag with one more on
import sys,random,copy,importlib,ledger
from ledger import *
W=importlib.import_module(sys.argv[1])
def setT(x): W.TRUE[0]=x
def adv(s,p): return prove(p['plan'],s.tip,5) if p['lent'] else p['forms'][-1]
class S:
    def __init__(s,seed=1,n=2,mints=3,warm=8):
        setT(None); ledger.APPROVED.clear(); s.g=random.Random(seed); s.tip=Block(None,0).close(); s.gen=s.tip; s.srv=W.Server(); s.w=[]; s.id=0; fs=[]; s.rel=[]
        for i in range(n):
            k=W.Keys(b's%d-%d'%(i,seed)); c={H('c',seed,i,j):2000 for j in range(mints)}; w=W.Wallet(k,s.tip,c,s.g,'w%d'%i); s.w.append(w)
            for x,v in c.items(): fs.append(w.form(w.mintcoin(x,v,s.g),1))
        s.mine(fs); s.go(warm)
    def blk(s,par,fs=()):
        b=Block(par,0)
        for f in fs:
            if f: b.add(f)
        return b.close()
    def mine(s,fs=()): s.tip=s.blk(s.tip,fs)
    def sync(s,*w):
        for x in (w or s.w):
            x.sync(s.srv,s.tip)
            if x.want: x.audit(W.Server(),s.tip,'event')
    def go(s,n=1,*w):
        for _ in range(n): s.mine(); s.sync(*w)
    def pay(s,w,ad,v=20,debt=None,fee=2,**k):
        if debt is None and ad: s.id+=1; debt=s.id
        p=w.pay(debt,ad,v,s.g,text=W.mktext(debt) if ad else None,**k)
        if isinstance(p,str): return p,None
        f=w.form(p,fee); s.rel.append((s.tip.l,f)); return p,f
    def paid(s,w,ad,n=1,gap=3,who=(),**k):
        for _ in range(n):
            p,f=s.pay(w,ad,**k); assert f,p; s.mine([f]); s.sync(*who); s.go(gap-1,*who)
        return p,f
    def fork(s,d,first=(),junk=True):
        b=s.tip.path[s.tip.l-d]; L0=s.tip.l; b=s.blk(b,list(first)+([W.advb(s.g,b,lambda p:[],lambda p:b'')] if junk else []))
        while b.l<=L0: b=s.blk(b)
        old=s.tip; s.tip=b; return old
    def wipe(s,i,go=1): o=s.w[i]; w=W.Wallet(o.k,s.gen,dict(o.mints),s.g,o.name); w.restore(s.srv,s.tip); s.w[i]=w; s.go((W.R.b+1+P.fin*W.R.Wphi)*go,w); return w
    def n(s,debt): return len({f.txid for b in s.tip.path for f in b.forms if getattr(f.plan,'debt',0)==debt and f.plan.ispay})
    def cm(s,p): return p['plan'].truth[0][1]
    def rec(s,w): return W.resync(w.k,s.tip)[0]
    def aud(s,w,birth=False):
        if birth: w.aud=s.gen
        w.audit(W.Server(),s.tip)
def void_fork():
    s=S(); A,B=s.w; a=B.issue(); s.paid(A,a); p,f=s.pay(A,a,debt=9); r,fr=s.pay(A,None,0,debt=9); s.mine([fr]); s.go(2)
    A.gone[fr.cmchg]=(s.tip,b'x'); q,fq=s.pay(A,B.issue(),debt=9)   # rival's change is busy elsewhere
    if not fq: return False
    s.fork(3,[f]); s.go(2); s.mine([A.form(q,3)]); return s.n(9)>1
def maker_fee():
    s=S(mints=1); A,B=s.w; a=B.issue(); s.paid(A,a); r,fr=s.pay(A,None,0,lent=True); s.mine([fr]); s.go(2)
    o=[x[0] for x in A.live() if A.mk[x[0].cm]==fr.txid and x[0].cm!=fr.cmchg][0]; hide=[x[0].cm for x in A.live() if x[0]!=o]
    for c in hide: A.gone[c]=(s.tip,b'x')
    p,f=s.pay(A,a,debt=9,lent=False); p['lent']=True
    for c in hide: del A.gone[c]
    s.fork(3,[prove(r['plan'],s.tip.path[s.tip.l-3],9)]); s.go(3); q,fq=s.pay(A,a,debt=9)
    s.mine([fq,adv(s,p)]); return s.n(9)>1
def lent_deep():
    s=S(); A,B=s.w; a=B.issue(); p0,f0=s.paid(A,a,gap=P.fin+2); A.gone[f0.cmchg]=(s.tip,b'x'); p,f=s.pay(A,a,lent=True)
    if not f or p['m']==0: return False
    s.fork(P.fin+3); s.mine([adv(s,p)]); return s.cm(p) in s.tip.leaf and s.cm(p) not in s.rec(B)
def lent_shallow():
    s=S(); A,B=s.w; a=B.issue(); s.paid(A,a,gap=P.fin+2); p,f=s.pay(A,a,debt=9); r,fr=s.pay(A,None,0,debt=9); s.mine([fr]); s.go(2)
    base=[x[0].cm for x in A.live() if A.mk.get(x[0].cm)==fr.txid]
    for c in base: A.gone[c]=(s.tip,b'x')
    q,fq=s.pay(A,B.issue(),debt=9,lent=True)
    if not fq: return False
    s.fork(3,[f]); s.mine([adv(s,q)]); return s.n(9)>1
def reproof_orphan():
    s=S(); A,B=s.w; a=B.issue(); p0,f0=s.paid(A,a); A.gone[f0.cmchg]=(s.tip,b'x'); p,f=s.pay(A,a); p0['stop']=True
    s.fork(4); s.go(3); s.mine([A.form(p,2)]); return s.cm(p) in s.tip.leaf and s.cm(p) not in s.rec(B)
def held_hole(): # Plow: number 1 held, twelve more tried, then 1 mined
    s=S(mints=4); A,B=s.w; a=B.issue(); s.paid(A,a,gap=P.fin+1); p,f=s.pay(A,a,lent=True); assert p['m']==1; W.R.b=0
    for _ in range(12):
        q,fq=s.pay(A,a); s.mine([fq]); s.sync()
    while xl(s.tip.l)<p['plan'].emax: s.go()
    fl=prove(p['plan'],s.tip.path[(p['plan'].emax+1)*P.E+P.lag] if xl(s.tip.l)>p['plan'].emax else s.tip,5)
    while s.tip.l<end(fl.e)-1: s.go()
    s.mine([fl]); s.go(2*P.E); return s.cm(p) in s.tip.leaf and s.cm(p) not in B.notes
def burst(k=10): # k numbers while the payee sleeps less than a span
    s=S(mints=4); A,B=s.w; a=B.issue(); s.paid(A,a); ps=[]
    W.R.b=0
    for _ in range(k//2):
        x=[s.pay(A,a) for _ in range(2)]; s.mine([f for p,f in x]); s.sync(A); ps+=[p for p,f in x if f]
    n=0
    while any(s.cm(p) not in B.notes for p in ps) and n<60: s.go(1,B); n+=1
    return (len(ps),n,B.told)
def order(): # new need's first height: 1 late, 2, 3 early
    s=S(mints=4); A,B=s.w; a=B.issue(); s.paid(A,a); p1,f1=s.pay(A,a); p2,f2=s.paid(A,a,who=(A,)); p3,f3=s.paid(A,a,gap=1,who=(A,))
    s.srv.spoil={f2.txid}; s.go(W.R.TR-2); s.mine([A.form(p1,2)]); s.go(2); s.srv.clear(); W.R.close=0; s.go(2*P.E); return s.cm(p3) not in B.notes
def asleep(): # own change and a receipt, then a gap over one span
    s=S(mints=1,warm=P.E+2); A,B=s.w; a=B.issue(); p,f=s.pay(A,a); s.mine([f])
    for _ in range(W.R.TR+1): s.mine()
    n=0
    while (f.cmchg not in A.notes or s.cm(p) not in B.notes) and n<60: s.go(); n+=1
    return n
def week(): # payee sleeps two epochs; one first contact and seven later payments
    s=S(); A,B=s.w; a=B.issue(); ps=[s.paid(A,a,gap=4,who=(A,))[0] for _ in range(8)]; n=0
    while any(s.cm(p) not in B.notes for p in ps) and n<60: s.go(); n+=1
    s.go(P.E); return (n,B.told)
def w_zero(): # W: the sweep leaves no fee note to descend from; blocks till a later receipt can be spent
    s=S(n=3,mints=1); A,B,C=s.w; y=A.issue(); A=s.wipe(0); v=sum(x[0].v for x in A.live())-12; p,f=s.pay(A,B.issue(),v,fee=10); s.mine([f]); s.go(3); A.gone[f.cmchg]=(s.tip,b'x'); s.paid(C,y,v=500,gap=4); n=0
    while n<90 and not s.pay(A,B.issue())[1]: s.go(); n+=1
    return n
def w_any(): # the sweep is pressed, dropped; q goes on a later receipt
    s=S(n=3,mints=1); A,B,C=s.w; a=B.issue(); y=A.issue(); p,f=s.pay(A,a,debt=9); A=s.wipe(0); s.pay(A,None,0); s.go(P.fin+1); s.paid(C,y,v=500,gap=4); q,fq=s.pay(A,a,debt=9); s.mine([fq,f]); return s.n(9)>1
def w_shallow(): # lost p, lost void r mined shallow, wipe, fork drops r
    s=S(n=3,mints=1); A,B,C=s.w; a=B.issue(); s.paid(C,A.issue(),v=500,gap=P.fin+2); p,f=s.pay(A,a,debt=9); tot=sum(n.v for n in p['plan'].ins); r=A.build(9,C.issue(),tot-10,0,0,p['plan'].ins,None,0,False,False,s.g,None,False,[]); r['plan'].debt=8
    s.mine([A.form(r,10)]); A=s.wipe(0,0); q,fq=s.pay(A,a,debt=9)
    if not fq: return False
    s.fork(1,[f]); s.mine([fq]); return s.n(9)>1
def w_listed():
    W.R.stopfiles=0
    s=S(n=3,mints=1); A,B,C=s.w; a=B.issue(); s.paid(C,A.issue(),v=500,gap=P.fin+2); p,f=s.pay(A,a,debt=9); tot=sum(n.v for n in p['plan'].ins); r=A.build(9,C.issue(),tot-10,0,0,p['plan'].ins,None,0,False,False,s.g,None,False,[]); r['plan'].debt=8
    s.mine([A.form(r,10)]); A=s.wipe(0); q,fq=s.pay(A,a,debt=9); s.fork(4); s.go(P.fin); s.mine([f]); s.go(3); s.mine([A.form(q,2)]); return s.n(9)>1
def only(s,A,c):
    for n in A.live():
        if n[0].cm!=c: A.gone[n[0].cm]=(s.tip,b'x')
def w_stale(): # restore on a tip held back past the anchor depth
    s=S(n=3,mints=1); A,B,C=s.w; a=B.issue(); x,fx=s.paid(C,A.issue(),v=500); only(s,A,s.cm(x)); p,f=s.pay(A,a,debt=9); t=s.tip; W.R.Wphi=0; s.tip=t.path[t.l-3]; setT(t); A=s.wipe(0,0); setT(None); s.tip=t; s.go(3); q,fq=s.pay(A,a,debt=9); s.mine([fq,f]); return s.n(9)>1
def w_reborn(): # lent p; a fork after the wipe re-mines its input above that tip
    s=S(n=3,mints=1); A,B,C=s.w; a=B.issue(); x,fx=s.paid(C,A.issue(),v=500); only(s,A,s.cm(x)); p,f=s.pay(A,a,debt=9,lent=True); A=s.wipe(0,0); s.fork(3); s.mine([fx]); s.go(4); q,fq=s.pay(A,a,debt=9); s.mine([fq,adv(s,p)]); return s.n(9)>1
def cascade(): # 2 is read only at the close; 4..12 were seen in repeated rounds; 3 was never asked where it lies
    s=S(n=3,mints=4,warm=P.E-8); A,B,C=s.w; a=B.issue(); c=B.issue(); s.paid(C,c); s.paid(A,a); W.R.b=0; W.R.rows=20; W.R.TR=5
    while s.tip.l%P.E: s.go()
    s.pay(A,a); x=s.pay(A,a); s.mine([x[1]]); s.sync(A); p3=s.pay(A,a); p4=s.pay(A,a); s.mine([p3[1]]); s.sync(A); W.R.Plow=0; s.mine(); fs=[p4[1]]
    for _ in range(5): s.mine(fs); s.sync(A); fs=[s.pay(A,a)[1],s.pay(A,a)[1]]
    s.sync(B); s.paid(C,c); s.go(2*P.E); return s.cm(p3[0]) not in B.notes
def far_seen(): # a past host's number is met in repeated rounds
    s=S(); A,B=s.w; W.R.V=1; W.R.look=0; W.R.W=0; a=B.issue(); s.paid(A,a,who=(A,)); X=copy.deepcopy(A); p=X.build(None,a,5,0,10,[A.live()[0][0]],None,0,True,False,s.g,None,False,[],False); s.mine([adv(s,p)]); s.go(2*P.E); q,f=s.paid(A,a); s.go(2*P.E); return s.cm(q) not in B.notes
def w_hidden(): # lost p mined, hidden by servers till W's date
    s=S(n=3,mints=1); A,B,C=s.w; a=B.issue(); x,fx=s.paid(C,A.issue(),v=500); only(s,A,s.cm(x)); p,f=s.pay(A,a,debt=9); A=s.wipe(0); s.mine([f]); s.srv.omit={f.txid}; s.go(4*P.E,A); q,fq=s.pay(A,a,debt=9); s.mine([fq]); return s.n(9)>1
def omit_both():
    s=S(warm=P.E+8); A,B=s.w; p,f=s.pay(A,B.issue()); s.mine([f]); s.srv.omit={f.txid}
    while xl(s.tip.l+1)<2: s.go()
    s.srv.clear(); s.go(P.E); return f.cmchg not in A.notes
def lie(s,A,fs,n):
    W.R.belief=1; W.CLOCK[0]=s.tip.l; setT(s.tip); b=s.blk(s.tip,fs)
    for _ in range(n-1): b=s.blk(b)
    for _ in range(3): A.sync(s.srv,b)
def back(s,A,n=2):
    for _ in range(n): s.mine(); W.CLOCK[0]=s.tip.l; setT(s.tip); s.sync(A)
def busy(s,A,t):
    for x in A.live():
        if A.mk.get(x[0].cm)==t: A.gone[x[0].cm]=(A.tip,b'x')
def tip_line():
    s=S(); A,B=s.w; a=B.issue(); p,f=s.pay(A,a,debt=9); r,fr=s.pay(A,None,0,debt=9); lie(s,A,[fr],P.fin+3); back(s,A); r['debt']=7; q,fq=s.pay(A,a,debt=9); s.mine([fq,f]); return s.n(9)>1
def tip_loan():
    s=S(); A,B=s.w; a=B.issue(); p,f=s.pay(A,a,debt=9); r,fr=s.pay(A,None,0,debt=9); lie(s,A,[fr],P.fin+3); setT(None); busy(s,A,fr.txid); q,fq=s.pay(A,B.issue(),debt=9,lent=True)
    if not fq: return False
    s.mine([f,adv(s,q)]); return s.n(9)>1
def tip_cap():
    s=S(); A,B=s.w; a=B.issue(); s.pay(A,B.issue()); lie(s,A,[],6*P.E); p,f=s.pay(A,a,debt=9,lent=True); A=s.wipe(0); back(s,A,5*P.E); busy(s,A,A.mk[p['plan'].ins[0].cm]); A.wipe=None; q,fq=s.pay(A,a,debt=9); s.mine([fq,adv(s,p)]); return s.n(9)>1
def tip_head():
    s=S(); A,B=s.w; a=B.issue(); f,_=W.hostile(None,[a],s.tip,s.g,m=0,v=7,off=True); s.mine([f]); f.fake.forged=1; s.srv.swap={f.txid:f.fake}; s.sync(B); s.srv.clear(); s.go(2)
    return any(n.cm not in s.rec(B) for n,_,_ in B.live())
def tip_wswap(): # as tip_head, after a wipe
    s=S(n=3); A,B,C=s.w; a=B.issue(); c=C.issue(); p,f=s.pay(A,a,debt=9); r,fr=s.pay(A,c,1500); s.mine([f,fr]); s.mine(); s.mine()
    j=[t[0] for t in fr.plan.sl].index('out'); k=[t[0] for t in f.plan.sl].index('in'); pp=list(fr.pairs); pp[j]=f.pairs[k]
    s.srv.swap={f.txid:W.Fake(fr,pairs=pp,forged=1)}; s.srv.omit={fr.txid}; A=s.wipe(0); q,fq=s.pay(A,a,debt=9); s.srv.clear(); s.mine([fq]); return s.n(9)>1
def unmined(): s=S(); A,B=s.w; a=B.issue(); s.paid(A,a); p,f=s.pay(A,a); s.srv.plant=[W.Fake(f,forged=1)]; s.go(1,B); return s.cm(p) in B.notes
def copy_open(): # a holder copies a pending ct as a bare opening: is the label used up?
    s=S(); A,B=s.w; a=B.issue(); p,f=s.pay(A,a); ct=W.chan(A.k.ovk,a,p['i'])[0]; s.mine([W.advb(s.g,s.tip,lambda pl:[],lambda pl:W.mk([bytes(16)]*2,[W.opening(b'x',a,p['i'],ct,pl.A)],b''))]); s.go(2); s.mine([f]); s.go(3); return s.cm(p) not in B.notes
def w_dust():
    s=S(mints=1); A,B=s.w; y=A.issue(); s.mine([W.hostile(None,[0],s.tip,s.g,m=m,i=0,z=0,v=9,off=False,ad=y)[0] for m in range(5)]); s.go(6); a=B.issue()
    for n in A.live():
        if n[0].v>10: A.gone[n[0].cm]=(s.tip,b'x')
    p,f=s.pay(A,a,debt=9)
    if not f: return False
    A=s.wipe(0); q,fq=s.pay(A,a,debt=9); s.mine([fq,f]); return s.n(9)>1
def clone_rep(): s=S(mints=4); A,B=s.w; a=B.issue(); s.paid(A,a); X=copy.deepcopy(A); s.pay(X,B.issue()); p,f=s.pay(X,a); s.paid(A,a); s.mine([f]); s.go(3,B); s.aud(B); return s.cm(p) not in B.notes
def reuse_lab(): s=S(n=3); A,B,C=s.w; W.R.V=1; a=B.issue(); s.paid(A,a); p,f=s.paid(C,a); s.aud(B); return s.cm(p) not in B.notes
def tip_less(): # request on a tip ahead; a form at a lower epoch is mined below e0 and hidden
    s=S(); A,B=s.w; a=B.issue(); lie(s,A,[],P.E+4); p,f=s.pay(A,a,debt=9); back(s,A,1); f=A.form(p,2); s.mine([f])
    if f: s.srv.omit={f.txid}
    A.rest=lambda *x:0; back(s,A,5*P.E)
    for n in p['plan'].ins: A.gone.setdefault(n.cm,(s.tip,b'x'))
    q,fq=s.pay(A,a,debt=9); s.mine([fq]); return s.n(9)>1
def w_add(): # second trigger; the first sweep left no fee note; a fork drops it
    s=S(n=3,mints=1); A,B,C=s.w; a=B.issue(); y=A.issue(); s.paid(C,y,v=500,gap=P.fin+2); p,f=s.pay(A,a,debt=9); p2,f2=s.pay(A,B.issue()); A=s.wipe(0); n=p['plan'].ins
    r=A.build(None,C.issue(),n[0].v-10,0,0,n,None,0,False,False,s.g,None,False,[]); s.mine([f2]); s.mine(); s.mine([A.form(r,10)]); s.srv.omit={f2.txid}; s.sync(A); s.srv.clear(); s.sync(A); s.sync(A); q,fq=s.pay(A,a,debt=9)
    if not fq: return q
    s.fork(1,[f]); s.mine([fq]); return s.n(9)>1
def post_far(): # a past host's far number, then an honest post and a wipe
    s=S(); A,B=s.w; W.R.V=1; W.R.Wphi=0; a=B.issue(); s.paid(A,a); X=copy.deepcopy(A); p=X.build(None,a,5,0,40,[A.live()[0][0]],None,0,True,False,s.g,None,False,[],False); s.mine([adv(s,p)]); s.go(P.fin+3); s.paid(A,a,gap=P.fin+2)
    A.aud=s.tip; r,fr=s.pay(A,None,0,post=True); s.mine([fr]); s.go(3); A=s.wipe(0); q,f=s.pay(A,a)
    if not f: return False
    s.mine([f]); s.go(3); s.aud(B,True); return s.cm(q) not in B.notes
def zero_texts(): s=S(); A,B=s.w; a=B.issue(); c=B.issue(); s.paid(A,a); s.paid(A,c); s.paid(A,a,2,v=0); p,f=s.paid(A,a); s.go(2*P.E); s.aud(B,True); return s.cm(p) not in B.notes
def all_labels(): s=S(); A,B=s.w; a=B.issue(); s.mine([W.hostile(None,[0],s.tip,s.g,m=0,i=i,z=0,v=1,off=False,ad=a)[0] for i in range(4)]); s.go(5); p,f=s.paid(A,a); s.go(3*P.E); r=s.cm(p) not in B.notes; s.aud(B); return (r,s.cm(p) not in B.notes)
def clone_twice(): s=S(); A,B=s.w; a=B.issue(); X=copy.deepcopy(A); s.pay(A,B.issue()); p,f=s.pay(A,a,debt=9); q,fq=s.pay(X,a,debt=9); s.mine([f,fq]); return s.n(9)>1
def w_flood(): # sessions with a need below the tip while a payer files two numbers a session
    s=S(); A,B=s.w; a=A.issue(); n=0
    for m in range(0,40,2): s.mine([W.hostile(None,[0],s.tip,s.g,m=u,i=0,z=0,v=1,off=False,ad=a)[0] for u in (m,m+1)]); s.sync(A); n+=A.backlog
    return '%d of 20'%n
def w_shift(): # a liar shifts w and fee alike
    s=S(); A,B=s.w; a=B.issue(); r,fr=s.paid(A,a); p,f=s.pay(A,a,debt=9); w=r['plan'].w; j=next(j for j in range(3) if not w>>j&1); m=bytearray(fr.memo)
    for i,t in enumerate(fr.plan.sl):
        if t[0]=='in': m[2+16*i+9]^=1<<j
    b=A.own[fr.txid][1]; c=A.tip.path[b.l-1]; A.roll(c); A.tip=c; s.srv.swap={fr.txid:W.Fake(fr,memo=bytes(m),fee=fr.fee+(1<<j),forged=1)}; s.sync(A); s.sync(A); busy(s,A,fr.txid); q,fq=s.pay(A,B.issue(),debt=9); s.mine([fq,f]); return s.n(9)>1
def own_chain(): # a rolled-back copy wakes after 8 own sends in line: rounds of its first sync
    s=S(mints=1); A,B=s.w; a=B.issue(); X=copy.deepcopy(A); s.paid(A,a,8); X.sync(s.srv,s.tip); return s.srv.log[-1][2]
def splice(wipe): # a vr holder's bundle above p, k_chg on extra tags; one liar, believed head word
    s=S(); A,B=s.w; a=B.issue(); p,f=s.pay(A,a,debt=9); k=A.k; g=s.g
    while 1:
        pl=Plan(g.randbytes(32),[],g.randbytes(32),-100); tg=[g.randbytes(6) for _ in range(len(f.pairs)+3)]; akn,rc=W.feekey(k,[100]+tg+[pl.mint]); pl.seal([(g.randbytes(32),0,1)],kof(rc,pkof(*akn)),100,10,9,0); pl.setmemo(b''); pl.truth=[]
        if pl.txid>f.txid: break
    APPROVED.add(pl.txid); x=prove(pl,f.anc,5); s.mine([f,x]); s.mine(); s.mine()
    s.srv.swap={x.txid:W.Fake(x,pairs=f.pairs+[(f.cmchg,g.randbytes(32))]+x.pairs,memo=W.mk([W.ent(k.chg,pl.A,t,100) for t in tg],[],b''),forged=1)}; s.srv.omit={f.txid}
    if wipe: A=s.wipe(0)
    else: A.sync(s.srv,s.tip); A.want=A.foreign=False
    q,fq=s.pay(A,a,debt=9); s.mine([fq]); return s.n(9)>1
def vr_splice(): return splice(0)
def vr_splice_wipe(): return splice(1)
def o_len(): # q's anchor below the fork point
    s=S(n=3,mints=1); A,B,C=s.w; a=B.issue(); W.R.b=0; x,fx=s.paid(C,A.issue(),v=500,gap=1); only(s,A,s.cm(x)); p,f=s.pay(A,a,debt=9); old=s.fork(1); s.sync(A); W.R.b=2; q,fq=s.pay(A,a,debt=9); s.tip=old; s.mine([f,fq]); return s.n(9)>1
def o_x(lp,lq):
    s=S(n=3,mints=2); A,B,C=s.w; a=B.issue(); x,fx=s.paid(C,A.issue(),v=500); h=[n[0].cm for n in A.live() if n[0].cm!=s.cm(x)]
    if lp: only(s,A,h[0])
    else: only(s,A,s.cm(x))
    p,f=s.pay(A,a,debt=9,lent=lp); old=s.fork(3); s.go(3,A); W.R.leadstop=0; W.R.keepm=0
    if lp: A.gone[h[0]]=(s.tip,b'x')
    q,fq=s.pay(A,B.issue(),debt=9,lent=lq)
    if not fq: return False
    if lq: s.tip=old
    s.mine([adv(s,p),adv(s,q)]); return s.n(9)>1
def o_lent(): return o_x(True,False)
def o_loan(): return o_x(False,True)
def o_erase(): # an unnamed invalid plan's number is taken; its input returns and it is resent
    s=S(n=3,mints=2); A,B,C=s.w; W.R.V=1; W.R.eraseinv=0; a=B.issue(); x,fx=s.paid(C,A.issue(),v=500); only(s,A,s.cm(x)); p,f=s.pay(A,a); s.fork(3); s.go(3,A); q,fq=s.pay(A,a); s.mine([fq,fx]); s.go(3,B); s.sync(A); s.mine([A.form(p,2)]); s.go(4); return s.cm(p) in s.tip.leaf and s.cm(p) not in B.notes
def w_lend(): # a marked request lent
    s=S(n=3,mints=2); A,B,C=s.w; a=B.issue(); x,fx=s.paid(C,A.issue(),v=500); only(s,A,s.cm(x)); p,f=s.pay(A,a,debt=9); W.R.Wphi=W.R.Wnolend=W.R.Wfinal; W.R.Bloan=W.R.Wfinal; W.R.b=1; old=s.fork(3); A=s.wipe(0,0); s.go(2,A); q,fq=s.pay(A,a,debt=9,lent=True)
    if not fq: return False
    s.tip=old; s.mine([f,adv(s,q)]); return s.n(9)>1
def w_anc():
    s=S(n=3,mints=2); A,B,C=s.w; a=B.issue(); W.R.b=0; x,fx=s.paid(C,A.issue(),v=500,gap=1); only(s,A,s.cm(x)); p,f=s.pay(A,a,debt=9); old=s.fork(1); W.R.b=2; A=s.wipe(0,0); q,fq=s.pay(A,a,debt=9); s.tip=old; s.mine([f,fq]); return s.n(9)>1
def w_need(): # the old branch returns after the wipe; p's input is not yet read
    W.R.gate=W.R.Wneed; s=S(n=3,mints=2); A,B,C=s.w; a=B.issue(); x,fx=s.paid(C,A.issue(),v=500); only(s,A,s.cm(x)); p,f=s.pay(A,a,debt=9); old=s.fork(3); A=s.wipe(0,0); s.tip=old
    for _ in range(5): s.mine()
    s.srv.spoil={fx.txid}; s.sync(A); q,fq=s.pay(A,a,debt=9); s.mine([f,fq]); return s.n(9)>1
def w_turn(): # W held back across an epoch turn; a loan outlives the wait
    s=S(warm=P.E+P.lag+2); A,B=s.w; W.R.sweep=0; W.R.Wphi=0; a=B.issue(); p,f=s.pay(A,a,debt=9,lent=True); t=s.tip; s.tip=t.path[t.l-4]; setT(t); A=s.wipe(0,0); setT(None); s.tip=t; fl=None; n=0
    while n<99:
        s.go(1,A); n+=1; fl=prove(p['plan'],s.tip,5) or fl; X=copy.deepcopy(A)
        for c in [i.cm for i in p['plan'].ins]: X.plans.append(dict(p,stop=False,ad=None,debt=None,plan=W.Fake(p['plan'],emax=99)))
        q,fq=s.pay(X,a,debt=9)
        if fq: s.mine([fl,fq]); return (s.n(9)>1,n)
def w_unmarked(): # a new debt after a wipe, beside a lost plan to the same address
    s=S(); A,B=s.w; a=B.issue(); s.paid(A,a,gap=P.fin+2); s.pay(A,B.issue()); p,f=s.pay(A,a); A=s.wipe(0); q,fq=s.pay(A,a,maybe=False); s.mine([fq]); s.go(2); s.mine([f]); s.go(2*P.E); return s.cm(p) in s.tip.leaf and s.cm(p) not in B.notes
def both_lie(): W.Fake.both=1; r=splice(0); W.Fake.both=0; return r
def twin_memo():
    s=S(); A,B=s.w; y=A.issue(); f,_=W.hostile(None,[0],s.tip,s.g,m=0,i=0,z=0,v=500,off=True,ad=y); f.fake.forged=1; s.mine([f]); s.srv.swap={f.txid:f.fake}; s.go(3,A); only(s,A,f.pairs[0][0]); p,fp=s.pay(A,B.issue()); s.srv.clear(); s.mine([fp]); s.go(4); return fp.cmchg not in A.notes
def deep_loan(): # a loan whose final input a deep fork orphans: blocks till the named retry may go
    s=S(n=3,mints=1); A,B,C=s.w; a=B.issue(); x,fx=s.paid(C,A.issue(),v=500,gap=P.fin+2); only(s,A,s.cm(x)); p,f=s.pay(A,a,debt=9,lent=True); s.fork(P.fin+3); s.go(1,A); n=0
    while n<99 and not s.pay(A,a,debt=9)[1]: s.go(1,A); n+=1
    return n
def late_nf(): # one copy of a pending tag; sessions 4 blocks apart, span 8: is the cursor stuck 4 epochs later?
    s=S(); A,B=s.w; a=B.issue(); s.paid(A,a); p,f=s.pay(A,a); e=W.parse(f)[0][[t[0] for t in f.plan.sl].index('out')]; s.mine([f,W.advb(s.g,s.tip,lambda pl:[],lambda pl:W.mk([e,bytes(16)],[],b''),1)]); s.mine(); s.mine(); s.mine()
    for _ in range(P.E): s.sync(B); s.mine(); s.mine(); s.mine(); s.mine()
    return B.tip.l-B.cur.l>P.E
def two_cancels(): # two sent plans cancelled, no void; a new debt to that address, no other traffic, no new label
    s=S(); A,B=s.w; a=B.issue(); s.paid(A,a,gap=P.fin+2)
    for _ in range(2): s.pay(A,a)[0]['stop']=True
    n=0
    while n<99 and not s.pay(A,a)[1]: s.go(1,A); n+=1
    return n
def one_note():
    s=S(mints=1); A,B=s.w; s.pay(A,B.issue(),1900)[0]['stop']=True; n=0
    while n<99 and not s.pay(A,B.issue())[1]: s.go(1,A); n+=1
    return n
def mkp(s,A,go=6): A.aud=s.tip; r,fr=s.pay(A,None,0,post=True); s.mine([fr]); s.go(go); return fr
def post_cut(): s=S(); A,B=s.w; a=B.issue(); p,f=s.paid(A,a,gap=P.fin+3); mkp(s,B,0); B=s.wipe(1,0); s.fork(2); s.go(2*P.E); return s.cm(p) not in B.notes
def wipes(): # pay, post, wipe, over and over: outcome of each payment
    s=S(); A,B=s.w; a=B.issue(); o=[]
    for _ in range(5):
        p,f=s.pay(A,a,maybe=False)
        if not f: o.append(p); break
        s.mine([f]); s.go(P.fin+3); o.append('ok' if s.cm(p) in B.notes else 'MISS'); mkp(s,A); A=s.wipe(0)
    return ','.join(o)
def post_key(): # a vr holder posts a K that no opening gave and pays on it
    s=S(); A,B=s.w; a=B.issue(); K=W.chan(H('ov',0),a,0)[1]; X=copy.deepcopy(B); X.plant=(K,dict(a=0,i=0,seen={},top=0,s0={0})); s.mine([W.falsepost(None,X,s.tip,s.g,'none')]); s.go(6); B=s.wipe(1); s.mine([W.hostile(None,[0],s.tip,s.g,m=1,i=0,z=0,v=20,off=False,ad=a)[0]]); s.go(3)
    return any(n.cm not in s.rec(B) for n,_,_ in B.live())
def post_bits():
    s=S(); A,B=s.w; W.R.V=1; a=B.issue(); s.paid(A,a,2,gap=P.fin+3); s.paid(A,B.issue(),gap=P.fin+3); s.mine([W.falsepost(None,A,s.tip,s.g,'bits')]); s.go(6); A=s.wipe(0); p,f=s.paid(A,a,maybe=False); s.go(P.E); r=s.cm(p) not in B.notes; s.aud(B); return (r,s.cm(p) not in B.notes)
def revive(): # p judged dead, q paid; an older disk comes back and resends p
    W.R.stopfiles=0
    s=S(n=3); A,B,C=s.w; a=B.issue(); s.paid(C,B.issue()); p,f=s.pay(A,a,debt=9); old=copy.deepcopy(A); s.paid(A,C.issue(),gap=1); W.R.finfirst=0; s.fork(4); s.go(2); s.mine([A.form(A.plans[-1],2)]); s.go(3); s.paid(A,a,debt=9); old.sync(s.srv,s.tip); s.mine([old.form(old.plans[-1],2)]); return s.n(9)>1
def revive_orphan(): # the same, p's only input orphaned, back later
    s=S(n=3,mints=2); A,B,C=s.w; x,fx=s.paid(C,A.issue(),v=500); only(s,A,s.cm(x)); a=B.issue(); p,f=s.pay(A,a,debt=9); old=copy.deepcopy(A); s.fork(3); s.go(3,A); s.paid(A,B.issue(),debt=9); s.mine([fx]); s.go(3); old.sync(s.srv,s.tip); old.sync(s.srv,s.tip); s.mine([old.form(old.plans[-1],2)]); return s.n(9)>1
def paged_parent(): # a stranger copies the third pair of a burst of eight
    s=S(mints=4); A,B=s.w; a=B.issue(); s.paid(A,a); W.R.b=0; ps=[]
    for k in range(4):
        x=[s.pay(A,a) for _ in range(2)]; es=[W.parse(f)[0][[t[0] for t in f.plan.sl].index('out')] for p,f in x]; s.mine([f for p,f in x]+([W.advb(s.g,s.tip,lambda pl:[],lambda pl:W.mk(es+[bytes(16)],[],b''),2)] if k==2 else [])); s.sync(A); ps+=x
    s.go(2*P.E); return sum(s.cm(p) not in B.notes for p,f in ps)
def new_contact():
    n=0
    for sd in range(16): W.R.newc=0; s=S(sd); A,B=s.w; a=B.issue(); s.paid(A,a); W.R.newc=1; p,f=s.paid(A,a); s.go(P.E); n+=s.cm(p) not in B.notes
    return '%d of 16'%n
def w_omit(): # ONE server omits an old receipt at Restore only
    s=S(n=3,mints=1); A,B,C=s.w; W.R.Wphi=1; a=B.issue(); x,fx=s.paid(C,A.issue(),v=500,gap=W.R.TR+2); only(s,A,s.cm(x)); p,f=s.pay(A,a,debt=9); s.srv.omit={fx.txid}; A=s.wipe(0,0); s.srv.clear(); s.go(P.fin+3,A); q,fq=s.pay(A,a,debt=9); s.mine([fq,f]); return s.n(9)>1
def w_slow(): # a slow clock caps both servers' lengths by k blocks at the wipe
    o=[]
    for k in (P.fin+1,P.fin+3):
        s=S(n=3,mints=1,warm=12); A,B,C=s.w; W.R.Wphi=1; a=B.issue(); x,fx=s.paid(C,A.issue(),v=500); only(s,A,s.cm(x)); p,f=s.pay(A,a,debt=9); t=s.tip; s.tip=t.path[t.l-k]; A=s.wipe(0,0); s.tip=t; s.go(3); q,fq=s.pay(A,a,debt=9); s.mine([fq,f]); o.append(s.n(9)>1)
    return o
def pure_void():
    s=S(); A,B=s.w; W.R.home=W.R.merge=0; a=B.issue(); s.paid(A,a,gap=P.fin+2); s.pay(A,a,debt=9,lent=True); s.mine([s.pay(A,None,0,debt=9,lent=True)[1]]); s.go(2); s.paid(A,B.issue(),gap=P.fin+2); n=0
    while n<60 and not s.pay(A,a,debt=9,lent=True)[1]: s.go(); n+=1
    return n
def revive_other(): # q spends a note of another stopped file
    s=S(n=3,mints=1); A,B,C=s.w; x,fx=s.paid(C,A.issue(),v=500); s.pay(A,B.issue(),1900)[0]['stop']=True; a=B.issue(); p,f=s.pay(A,a,debt=9); assert len(p['plan'].ins)==1 and p['plan'].ins[0].v==500; old=copy.deepcopy(A); s.fork(3); s.go(3,A); s.paid(A,B.issue(),debt=9); s.mine([fx]); s.go(3); old.sync(s.srv,s.tip); old.sync(s.srv,s.tip); s.mine([old.form(old.plans[-1],2)]); return s.n(9)>1
def shut(back): # a clone keeps p's coins; this host has seen a foreign row; p's only input is orphaned
    s=S(n=3,mints=3); A,B,C=s.w; x,fx=s.paid(C,A.issue(),v=500); only(s,A,s.cm(x)); a=B.issue(); p,f=s.pay(A,a,debt=9); s.fork(3); s.go(1,A); X=copy.deepcopy(A); px=X.plans[-1]; W.R.eraseinv=0; s.mine([s.pay(X,C.issue())[1]]); s.go(3,A,X); n=0
    while n<(99 if not back else 1):
        q,fq=s.pay(A,B.issue(),debt=9,maybe=False)
        if fq: break
        s.go(1,A); n+=1
    if not back: return n
    s.mine([fx]); s.go(3,X); s.mine([fq,X.form(px,2)]); return s.n(9)>1
def shut_twice(): return shut(1)
def shut_stuck(): return shut(0)
def eighth():
    s=S(); A,B=s.w; a=B.issue(); s.paid(A,a,gap=P.fin+2); s.pay(A,a)[0]['stop']=True; s.paid(A,a,7); n=0
    while n<99 and not s.pay(A,a)[1]: s.go(1,A); n+=1
    return n
def high_loan(): # two liars: p lent at a lied-high e, mined below it and hidden; a trigger; the dates pass
    s=S(); A,B=s.w; a=B.issue(); lie(s,A,[],P.E+4); setT(None); p,f=s.pay(A,a,debt=9,lent=True); assert p['lent'] and p['x']==1; f=prove(p['plan'],s.tip,5); s.mine([f]); s.srv.omit={f.txid}; W.R.close=W.R.audit=0; p['stop']=True; p['shut']=1; back(s,A,5*P.E)
    for n in p['plan'].ins: A.gone.setdefault(n.cm,(s.tip,b'x'))
    q,fq=s.pay(A,B.issue(),debt=9); s.mine([fq]); return s.n(9)>1
def post_unaudited():
    s=S(n=3); A,B,C=s.w; a=B.issue(); p0,f0=s.paid(A,a)
    for _ in range(40):
        C2=copy.deepcopy(C); p,f=s.pay(C2,a)
        if p['i']&3==p0['i']&3: break
    s.w[2]=C2; s.mine([f]); s.go(P.fin+3); r,fr=s.pay(B,None,0,post=True); s.mine([fr]); s.go(6); s.aud(B); had=s.cm(p) in B.notes
    B=s.wipe(1); s.go(2*P.E); s.aud(B); return had and s.cm(p) not in B.notes
def post_fork(): # proot
    s=S(); A,B=s.w; a=B.issue(); p,f=s.pay(A,a); s.go(P.fin+4); B.aud=s.tip; r,fr=s.pay(B,None,0,post=True,lent=True); s.fork(P.fin+4,[f]); s.mine([prove(r['plan'],s.tip,5)]); s.go(6,A)
    return s.cm(p) not in s.wipe(1).notes
def post_shallow(): # pfin
    s=S(); A,B=s.w; B.aud=s.tip; r,fr=s.pay(B,None,0,post=True); s.fork(1,[fr]); s.go(6,A); return s.wipe(1).base==0
def off_memo():
    s=S(); A,B=s.w; a=B.issue(); f,_=W.hostile(None,[a],s.tip,s.g,m=0,v=7,off=True); s.mine([f]); s.srv.swap={f.txid:f.fake}; s.sync(B); s.srv.clear()
    return any(n.cm not in s.rec(B) for n,_,_ in B.live())
def text_flip():
    s=S(); A,B=s.w; a=B.issue(); p,f=s.pay(A,a); s.mine([f]); m=bytearray(f.memo); m[-9]^=1; s.srv.swap={f.txid:W.Fake(f,memo=bytes(m),forged=1)}; s.sync(B)
    return s.cm(p) in B.notes
def swap_body(forged):
    s=S(n=3); A,B,C=s.w; a=B.issue(); c=C.issue(); p,f=s.pay(A,a,debt=9); r,fr=s.pay(A,c); s.mine([f,fr])
    j=[t[0] for t in fr.plan.sl].index('in'); k=[t[0] for t in f.plan.sl].index('in'); pp=list(fr.pairs); pp[j]=f.pairs[k]
    s.srv.swap={f.txid:W.Fake(fr,pairs=pp,forged=forged)}; s.srv.omit={fr.txid}; s.go(3,A); q,fq=s.pay(A,a,debt=9); s.srv.clear(); s.mine([fq]); return s.n(9)>1
def swap_plain(): return swap_body(0)
def swap_head(): return swap_body(1)
def hidden_date(): # p mined, hidden from every session till its date passes
    s=S(); A,B=s.w; a=B.issue(); p,f=s.pay(A,a,debt=9); s.mine([f]); s.srv.omit={f.txid}; s.go(4*P.E,A)
    for n in p['plan'].ins: A.gone.setdefault(n.cm,(s.tip,b'x'))
    q,fq=s.pay(A,a,debt=9); s.mine([fq]); return s.n(9)>1
def orphan_open(): # cut: hostile opening orphaned, follow-up credited
    s=S(); A,B=s.w; a=B.issue(); f,_=W.hostile(None,[a],s.tip,s.g,m=0,i=0,z=0,v=7,off=False); s.mine([f]); s.go(1); s.fork(2); f,_=W.hostile(None,[a],s.tip,s.g,m=1,i=0,z=0,v=7,off=False); s.mine([f]); s.go(2)
    return any(n.cm not in s.rec(B) for n,_,_ in B.live())
def lent_return():
    s=S(n=3,mints=1); A,B,C=s.w; a=B.issue(); x,fx=s.pay(C,A.issue(),500); s.mine([fx]); s.go(2); hide=[n[0].cm for n in A.live() if n[0].cm!=s.cm(x)]
    for c in hide: A.gone[c]=(s.tip,b'x')
    p,f=s.pay(A,a,debt=9,lent=True); s.fork(3); s.go(3,B); A=s.wipe(0); q,fq=s.pay(A,a,debt=9); s.mine([fq,fx]); s.mine([adv(s,p)]); return s.n(9)>1
def w_return(): # Weach / Wview: held note orphaned after the wipe, returns
    s=S(n=3,mints=1); A,B,C=s.w; a=B.issue(); x,fx=s.pay(C,A.issue(),500); s.mine([fx]); s.go(2); hide=[n[0].cm for n in A.live() if n[0].cm!=s.cm(x)]
    for c in hide: A.gone[c]=(s.tip,b'x')
    p,f=s.pay(A,a,debt=9); A=s.wipe(0,0); old=s.fork(3); s.go(3); q,fq=s.pay(A,a,debt=9)
    if not fq: return 'waits'
    b=s.blk(old,[f])
    while b.l<=s.tip.l: b=s.blk(b)
    s.tip=b; s.srv.omit={f.txid}; A.sync(s.srv,s.tip); s.srv.clear(); s.mine([A.form(q,2)]); return s.n(9)>1
def wipe_pending():
    s=S(); A,B=s.w; a=B.issue(); s.paid(A,B.issue()); p1,f1=s.pay(A,B.issue()); p,f=s.pay(A,a,debt=9); A=s.wipe(0); q,fq=s.pay(A,a,debt=9); s.mine([fq,f]); return s.n(9)>1
def wipe_undated():
    s=S(); A,B=s.w; a=B.issue(); p1,f1=s.pay(A,B.issue()); p,f=s.pay(A,a,debt=9,lent=True); A=s.wipe(0); s.go(4*P.E); q,fq=s.pay(A,a,debt=9); s.mine([fq,adv(s,p)]); return s.n(9)>1
def roll_pending(): # Wfor
    s=S(); A,B=s.w; a=B.issue(); old=copy.deepcopy(A); p1,f1=s.pay(A,B.issue()); p,f=s.pay(A,a,debt=9); s.mine([f1]); s.w[0]=A=old; s.go(5); q,fq=s.pay(A,a,debt=9); s.mine([fq,f]); return s.n(9)>1
def wipe_gap(): # Waud: note on an address past na + G, spent alone in a pending plan
    s=S(n=3,mints=1); A,B,C=s.w; a=B.issue()
    for _ in range(2*W.R.G+3): y=A.issue()
    x,fx=s.paid(C,y,v=500); hide=[n[0].cm for n in A.live() if n[0].cm!=s.cm(x)]
    for c in hide: A.gone[c]=(s.tip,b'x')
    p,f=s.pay(A,a,debt=9); A=s.wipe(0); q,fq=s.pay(A,a,debt=9); s.mine([fq,f]); return s.n(9)>1
def reissue(): s=S(); A,B=s.w; a=B.issue(); return s.wipe(1).issue()==a
def wipe_label(): # does a wipe end the channel's numbering?
    s=S(); A,B=s.w; a=B.issue(); W.R.finfirst=0; s.paid(A,a,5); s.paid(A,B.issue()); s.go(P.fin); A.aud=s.tip; r,fr=s.pay(A,None,0,post=True); s.mine([fr]); s.go(3); A=s.wipe(0); p,f=s.pay(A,a); return isinstance(p,str) or p['m']!=5
def copies(k=6): # stranger copies a pending entry
    s=S(); A,B=s.w; a=B.issue(); s.paid(A,a); p,f=s.pay(A,a); e=W.parse(f)[0][[t[0] for t in f.plan.sl].index('out')]
    j=lambda n:W.advb(s.g,s.tip,lambda pl:[],lambda pl:W.mk([e]*n+[bytes(16)],[],b''),n); s.mine([j(1)]); s.sync(); s.mine([j(4) for _ in range(k)]); s.mine([f]); n=0
    while s.cm(p) not in B.notes and n<60: s.sync(); s.mine([j(1)]); n+=1
    return n
def voids():
    s=S(); A,B=s.w; a=B.issue()
    for _ in range(7):
        p,f=s.pay(A,a,debt=9)
        if not f: return p
        r,fr=s.pay(A,None,0,debt=9); s.mine([fr]); s.go(3)
    return False
def orphan_wait():
    s=S(n=3,mints=1,warm=P.lag+P.E-3); A,B,C=s.w; a=B.issue(); x,fx=s.pay(C,A.issue(),500); s.mine([fx]); s.go(2); hide=[n[0].cm for n in A.live() if n[0].cm!=s.cm(x)]
    for c in hide: A.gone[c]=(s.tip,b'x')
    p,f=s.pay(A,a,debt=9); s.fork(3); x['stop']=True; n=1
    while n<90:
        s.go(); n+=1
        if s.pay(A,a,debt=9)[1]: break
    return n
def bump_wait(): # deadO: a fork re-mines the lent maker of p's input at another fee; blocks till the retry goes
    s=S(mints=1); A,B=s.w; a=B.issue(); r,fr=s.paid(A,a,lent=True); p,f=s.pay(A,a,debt=9); s.fork(3,[prove(r['plan'],s.tip.path[s.tip.l-3],9)]); n=0
    while n<90:
        s.go(); n+=1
        if s.pay(A,a,debt=9)[1]: break
    return n
def displaced(): s=S(); A,B=s.w; p,f=s.pay(A,B.issue()); q,fq=s.pay(A,B.issue()); s.mine([fq,f]); return s.n(1)+s.n(2)<2
def lone_spend(): s=S(); A,B=s.w; p,f=s.pay(A,None,0); return len(f.pairs)==1
def omit_own(): # close / audnf
    s=S(); A,B=s.w; p,f=s.pay(A,B.issue()); s.mine([f]); s.srv.omit={f.txid}; s.go(W.R.TR+1); s.srv.clear(); s.go(2*P.E); return f.cmchg not in A.notes
def omit_own_aud():
    s=S(); A,B=s.w; p,f=s.pay(A,B.issue()); s.mine([f]); s.srv.omit={f.txid}; s.go(2*P.E); s.srv.clear(); s.aud(A,True); return f.cmchg not in A.notes
def deep_jump(flag,k=2): # linger / hitstay: top jumps in repeated rounds
    s=S(mints=4,warm=P.E); A,B=s.w; a=B.issue(); s.paid(A,a); W.R.b=0; ps=[]
    for _ in range(6):
        x=[s.pay(A,a) for _ in range(2)]; s.mine([f for p,f in x]); s.sync(A); ps+=x
    if flag=='omit': s.srv.omit={ps[0][1].txid}
    else: s.srv.spoil={ps[0][1].txid}; W.R.linger=0
    W.R.rows=20; s.go(k,B); s.srv.clear(); s.go(2*P.E,B); return s.cm(ps[0][0]) not in B.notes
def linger(): return deep_jump('omit')
def linger_once(): return deep_jump('omit',1)
def hitstay_once(): return deep_jump('spoil',1)
def wake_lie(): s=S(); A,B=s.w; a=B.issue(); p,f=s.paid(A,a,who=(A,)); s.go(W.R.TR+2,A); s.srv.omit={f.txid}; s.go(1,B); s.srv.clear(); s.go(3*P.E); return s.cm(p) not in B.notes
def hitstay(): return deep_jump('spoil')
def low_reuse(): # nearnum
    s=S(); A,B=s.w; W.R.V=1; a=B.issue(); s.paid(A,a)
    def vd(d): p,f=s.pay(A,a,debt=d); r,fr=s.pay(A,None,0,debt=d); s.mine([fr]); s.go(3)
    vd(90); s.paid(A,a,10); s.go(2*P.E); vd(91); vd(92); p,f=s.paid(A,a); s.go(2*P.E); return s.cm(p) not in B.notes
def starve(): # last: a stranger keeps copying six dropped names on three addresses; a payment on another address
    s=S(n=3,mints=6); A,B,C=s.w; es=[]
    for _ in range(3):
        a=B.issue(); s.paid(A,a)
        for _ in range(2): p,f=s.pay(A,a); es.append(W.parse(f)[0][[t[0] for t in f.plan.sl].index('out')])
    c=B.issue(); s.paid(C,c); j=lambda:W.advb(s.g,s.tip,lambda pl:[],lambda pl:W.mk(es+[bytes(16)],[],b''),len(es)); t=0
    for _ in range(4): s.mine([j()]); s.sync()
    for _ in range(5):
        p,f=s.pay(C,c); s.mine([f,j()])
        while s.cm(p) not in B.notes and t<99: s.sync(); s.mine([j()]); t+=1
        for _ in range(2): s.sync(); s.mine([j()])
    return (t/5,B.told)
def bad_parent(m):
    s=S(); A,B=s.w; W.R.V=1; a=B.issue()
    if m>9: s.paid(A,a)
    X=copy.deepcopy(A); p=X.build(None,a,5,0,m,[A.live()[0][0]],None,0,True,False,s.g,None,False,[],False); s.mine([adv(s,p)]); s.go(4); q,f=s.pay(A,a)
    if not f: return q
    s.mine([f]); s.go(3); s.aud(B,True); return s.cm(q) not in B.notes
def unopened(): return bad_parent(1)
def far_number(): return bad_parent(40)
def dust(k): # payer's dust on a1; sessions till a payment on a2 is credited
    s=S(); A,B=s.w; a=B.issue(); c=B.issue(); s.paid(A,c); s.mine([W.hostile(None,[a],s.tip,s.g,m=m,i=0,z=0,v=1,off=False)[0] for m in range(k)]); s.go(1); p,f=s.pay(A,c); s.mine([f]); t=0
    while s.cm(p) not in B.notes and t<99: s.sync(); s.mine(); t+=1
    s.go(2*P.E); return (t,B.told)
def dust8(): return dust(8)
def dust40(): return dust(40)
def gone_deep():
    s=S(); A,B=s.w; a=B.issue(); p,f=s.pay(A,a,debt=9); r,fr=s.pay(A,None,0,debt=9); s.mine([fr]); s.go(P.fin+2); A.gone[fr.cmchg]=(s.tip,b'x')
    for x in A.live():
        if A.mk.get(x[0].cm)==fr.txid: A.gone[x[0].cm]=(s.tip,b'x')
    q,fq=s.pay(A,a,debt=9); s.fork(P.fin+3,[f]); s.go(3); s.mine([A.form(q,2)]); return s.n(9)>1
def sizes():
    s=S(); A,B=s.w; a=B.issue(); p,f=s.paid(A,a,v=1500); p2,f2=s.paid(A,a,v=1200); r,fr=s.pay(A,None,0,post=True); return [(len(x.pairs),len(x.memo),x.size()) for x in (f,f2,fr)]
def spoil_fork(): # a payer's short fork swaps a good memo for a blank one, below the next table; does the credit stay on display?
    s=S(); A,B=s.w; a=B.issue(); f,_=W.hostile(None,[a],s.tip,s.g,m=0,v=7,off=True); good=copy.copy(f); good.memo=f.fake.memo; good.txid=H('good',f.txid); b=s.tip; s.mine([good]); s.go(2,B); s.sync(B); s.sync(B)
    assert f.pairs[0][0] in B.notes
    l=s.tip.l; s.tip=s.blk(b,[f])
    while s.tip.l<l+W.R.TR-1: s.mine()
    s.sync(B); return any(n.cm not in s.rec(B) for n,_,_ in B.live())
def doubt_pass(): # a doubted request is canceled unsent, another payment takes the lost plan's input and is held, and the retry only names the canceled one
    s=S(n=3,mints=2); A,B,C=s.w; s.go(P.fin); a=B.issue(); p,f=s.pay(A,a,debt=9); c=p['plan'].ins[0].cm; A=s.wipe(0)
    q=A.pay(9,a,20,s.g,text=W.mktext(9)); q['stop']=True; hide=[x[0].cm for x in A.live() if x[0].cm!=c]
    for h in hide: A.gone[h]=(s.tip,b'x')
    s.pay(A,C.issue(),maybe=False)
    for h in hide: del A.gone[h]
    r,fr=s.pay(A,a,debt=9,maybe=False); s.mine([fr,f]); return s.n(9)>1
def far_tip(): # a false tip three epochs ahead raises needs for future nullifiers; is the cursor stuck afterwards?
    s=S(); A,B=s.w; W.R.belief=1; W.R.stalehit=W.R.close=0; t=s.tip; v=s.blk(t,[W.advb(s.g,t,lambda p:[],lambda p:b'')])
    for _ in range(3*P.E): v=s.blk(v)
    A.sync(s.srv,v); s.go(4*P.E,A); return A.tip.l-A.cur.l>P.E
SC=dict(spoil_fork='chain',doubt_pass='inherit',far_tip='dropfut',void_fork='Mfile M each',maker_fee='',lent_deep='safe finalparent',lent_shallow='safe Bloan',reproof_orphan='each P0',held_hole='Plow',burst='xround gdouble',
  order='onreach',paged_parent='onreach',new_contact='',asleep='',week='xround twice',w_zero='',w_any='Wthis',w_hidden='Wabs',omit_both='close',w_shallow='Wfin',
  w_listed='Wlist',w_stale='Wmax',w_reborn='Wphi finalin',cascade='leaveasked',far_seen='step',post_unaudited='postaud',post_fork='proot',post_shallow='pfin',off_memo='tie',
  unmined='path',w_omit='both',w_slow='',pure_void='rival',revive='allnamed',revive_orphan='stopfiles',high_loan='shutlent',shut_twice='shut',shut_stuck='shut',eighth='lowshare',
  revive_other='trigD stopfiles',post_cut='redo cut',wipes='lbits',post_key='recpost',post_bits='',o_len='Olen',o_lent='Olent',o_loan='Oloan',o_erase='Oerase',w_lend='Wfinal',
  w_anc='Wanc',w_need='Wneed',w_turn='Wmax',two_cancels='',one_note='short',w_unmarked='Wmark',both_lie='placetest',late_nf='close',twin_memo='filednf',deep_loan='date',
  vr_splice='agreed',vr_splice_wipe='agreed',w_shift='wbind',own_chain='',zero_texts='zeroseen',all_labels='',clone_twice='',w_flood='',clone_rep='audit audseen',
  reuse_lab='audit audlab',tip_less='noless',w_add='Wadd',post_far='',copy_open='fitzero',w_dust='largein',text_flip='text',swap_plain='tie adj',swap_head='insmatch',tip_line='gone',
  tip_loan='Bloan',tip_cap='Bcap',tip_head='Bhead',tip_wswap='agreed',hidden_date='date',orphan_open='cut',lent_return='finalin',w_return='Weach Wview',wipe_pending='W',
  wipe_undated='E',roll_pending='Wfor Wheld',wipe_gap='Waud audlab',reissue='skip',wipe_label='',copies='chk classrow last',voids='',orphan_wait='deadO',
  bump_wait='deadO',displaced='lock',lone_spend='ownout',omit_own='close',omit_own_aud='audnf',linger='linger',hitstay='hitstay stalehit',linger_once='linger two leaveasked',
  hitstay_once='hitstay',wake_lie='',gone_deep='gone',low_reuse='nearnum',starve='last',unopened='P0',far_number='Preach',dust8='',dust40='',sizes='')
if __name__=='__main__':
    import traceback
    moved=set(); tried=set()
    for n,fl in SC.items():
        if len(sys.argv)>2 and n not in sys.argv[2].split(','): continue
        o=[]
        for f in ['']+fl.split():
            W.setR(**({f:int(not W.DEF[f])} if f else {}))
            try: r=globals()[n]()
            except Exception as e: r='ERR '+traceback.format_exc().strip().split('\n')[-3].strip()+repr(e)[:60]
            if not f: r0=r
            elif W.DEF[f]: tried.add(f); r!=r0 and moved.add(f)
            o.append('%s=%s'%(('rule' if not f else ('-' if W.DEF[f] else '+')+f),r))
        print(n,*o,flush=True)
    print('rule deletions that change an outcome:',len(moved),'| idle in these scenes:',len(tried-moved),' '.join(sorted(tried-moved)))
