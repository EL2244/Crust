# A signer without exclusive ownership. Each hostile place holds a mirror key: no secret, but it accepts what any honest key of the roster signed.
# (The plain model is wider: there a hostile key accepts everything.) Usage: traces | base | salt a b | auth a b | walk a b   [NOTLOST=1: count mirror places as sound]
import os, sys, chain, wallet
ver0,pair0,init0,bad0=chain.Par.ver,wallet.Dev.pair,wallet.Acct.__init__,wallet.Acct.bad
def ver(s,key,msg):
    m=getattr(s,'mir',{}).get(key); return ver0(s,key,msg) if m is None else any(ver0(s,k,msg) for k in m)
def pair(s,single,lb):
    y=pair0(s,single,lb); o=getattr(s,'of',None)
    if not o or single: return y
    ks=[pair0(d,0,lb)[0] for d in o]; k=s.P.H('mir',s.seed,*ks); s.P.__dict__.setdefault('mir',{})[k]=ks; return (k,y[1])
def init(s,P,honest=True,t=None,n=None,bad=None,devs=None,**k):
    if honest and devs is None:
        c=chain.CFG; n_,b_=[c[x] if v is None else v for x,v in(('n',n),('bad',bad))]; devs=[wallet.Dev(P,j>=b_) for j in range(n_)]
        for d in devs[:b_]: d.of=devs[b_:]
    init0(s,P,honest,t,n,bad,devs,**k)
chain.Par.ver,wallet.Dev.pair,wallet.Acct.__init__=ver,pair,init
from rule_attacks import *
import alarms, base_attacks, authority, walks
if os.environ.get('NOTLOST'):
    mon=alarms.monitor
    def M(P,*a,**k):
        wallet.Acct.bad=lambda s:[i for i in bad0(s) if s.ks[i][0] not in getattr(P,'mir',{})]
        try: return mon(P,*a,**k)
        finally: wallet.Acct.bad=bad0
    base_attacks.monitor=authority.monitor=walks.monitor=M
m=sys.argv[1]
if m not in('traces','base','salt','auth','walk'): sys.exit('usage: mirror_keys.py traces | base | salt a b | auth a b | walk a b')
a,b=(int(x) for x in (sys.argv[2:4] or (0,0)))
if m=='base':
    n=win=0
    for nm,c in base_attacks.CF:
        for name,off,fn,par in A:
            for dev in('whole','range'): CFG.update(c,dev=dev); n+=1; win+=bool(run(fn,(),dict(par),off)[1])
    print('base attacks: runs',n,'wins',win)
if m=='salt':
    r=[y for z in pmap(lambda s:[(bool(runat(fn,x,(),dict(par,salt=s),off)[1]),bool(runat(fn,x,off,dict(par,salt=s),off)[1])) for name,x,off,fn,par in ATK],range(a,b)) for y in z]; print('rule attacks: runs',len(r),'wins',sum(x for x,_ in r),'mutant wins',sum(y for _,y in r))
if m=='auth': r=pmap(lambda s:authority.trial(s,()),range(a,b)); print('auth trials',b-a,'mined',sum(x[2] for x in r),'alarms',sum(bool(x[0]) for x in r),sorted({y for x in r for y in x[0] or ()}))
if m=='walk':
    def one(s): c=collections.Counter(); return walks.walk(s,cnt=c),c
    r,c=zip(*pmap(one,range(a,b))); c=total(c); print('walks',b-a,'forms',c['forms mined'],'prove owed',c['prove owed'],'sweep owed',c['sweep owed'],'alarms',sum(map(bool,r)),sorted({y for x in r for y in x}))
if m=='traces':
    def T(name,fn,r='qu',**k):
        w=mk(r,(),**k); w.t=()
        try: x=fn(w)
        except Refuse as e: x='REFUSED '+str(e)
        print(name,r,x,sorted(w.alarms()))
    for r,ac in(('qu',(2,3,1)),('sp',(3,4,2)),('cy',(3,4,2))): T('enrolled with mirror keys; one approval',lambda w:(w.go(w.pay(w.give(w.al,20))),'mined, runs %d of t = %d'%(len([x for x in w.P.runs if x.avk==w.al.avk]),w.al.t))[1],r,acct=ac); T('no approval',lambda w:steal(w,2,{j:{'Q':w.al.Q()} for j in(0,1)}),r,acct=ac)
    T('approval reused on another tx',lambda w:w.go(w.redo(w.pay(w.give(w.al,20)),act=swap(w))),'cy',acct=(2,3,1))
    def swp(w):
        P=w.P; h=[Dev(P) for _ in range(3)]; x=Dev(P,False); x.of=h[:1]; a=Acct(P,t=2,devs=h[:2]+[x],label=257); h[2].enrol(a.ro); return 'all three enrol'
    T('host puts a mirror at the third member\'s place',swp)
    def sgl(w):
        P=w.P; a=w.al; k=P.H('mir',1); P.mir={k:[a.ks[0][0]]}; c,t=a.cards[0]; a.cards=[(c.cp(root=P.T('kn',P.dk,[P.kl(k,5)])),t)]; P.off=P.off|{'dMac'}
        try: w.pay(w.give(a,20)); return 'signed'
        finally: a.cards=[(c,t)]
    T('single card over a mirror key, tag test off',sgl)
    def dr(w): g=[i for i in range(4) if i not in B(w)]; w.go(w.al.pay([(0,w.give(w.al,20))],[],1,Q=g)); return 'honest places alone spend'
    for r in('sp','cy','e'): T('3 of 4, one mirror',dr,r,acct=(3,4,1),memo_on=True)
