# (1) Fixed traces, each under the rules and, where TR names one, with one clause left out; (2) tightness: equal L less one item, inequivalent real views
import term,env,func,sim,real,copy
from env import *
def mk(**k):
    m={(j,u):dict(bl=False,nk=False,dk=False) for j in range(2) for u in range(J)}
    for a,v in k.items(): m[(int(a[1]),int(a[2]))]={x:x[0] in v for x in('bl','nk','dk')}
    return m
class S(Env):
    def __init__(s,keep=False,**k): super().__init__(1,2,mk(**k),keep=keep);s.t0=(C(('tx',0)),)*2
    def tx(s): return s.t0
    def newid(s): s.nid+=1;return s.nid
    def sh(s,j,u): o=s.do('Show',j,u);return(o[0]['pk'],o[1]['pk']),(o[0]['ek'],o[1]['ek'])
    def gift(s,tip,*o): sp=s.fresh_spec(tip,list(o),len(o)+1,False);return sp,s.mine(tip,sp)
    def mine(s,tip,sp,fee=1,l=None,**k): return s.post(tip,[s.make(dict(sp,**k),tip,s.h[tip] if l is None else l,fee)])
    def idle(s,tip,k):
        for _ in range(k): tip=s.post(tip,[])
        return tip
    def P(s,j,tip,ins,out,w,op=False,rc=(0,0,0,0),n=2,tp=None,fr=0,bd=0,perm=None,cap=2,exp=0,lm=40):
        v={o[0]:o[2] for o in s.do('Scan',j,tip,quiet=True)};vb=sum(v[i] for i in ins)-sum(o[1] for o in out)-w
        return s.plan(j,tip,dict(n=n,out=[(o[0],o[1],o[2] if len(o)>2 else s.t0) for o in out],vbal=vb,exp=exp,tp=tp or((99,0) if vb<0 else(0,0)),w=w,cap=min(cap,w),lm=lm,**{'in':ins}),fr,bd,dict(plan=op,rcm=list(rc)),perm or(list(range(n)),list(range(n-1))))
    def cp(s,tip,f): return s.post(tip,[(f,None,'copy')])
    def own(s,sp): return dict(sp,vk=s.zvk,uw=s.zuw,sk=s.zsk)
def forkleaf():   # leaf, not credited, on a fork; a release mined there
    s=S();a=s.sh(0,1);sp,b=s.gift(0,s.pay(*a,5));c=s.mine(0,sp,ent=[(s.z(),s.z())]);h=s.P(0,b,[0],[],5);assert s.release(h,c,1,1) is None;f=s.release(h,b,1,1);assert s.cp(c,f)
def mauled():  # mauled ek, kind (a)
    s=S();a=s.sh(1,1);h=s.P(0,0,[],[(('str',*a,1),3)],2);b=s.cp(0,s.release(h,0,0,1));assert s.do('Scan',1,b)
def symshow():  # symbol, then Show string
    s=S();a=s.sh(1,1);h=s.P(0,0,[],[(('sym',1,1),3)],2);g=s.P(0,0,[],[(('str',*a,0),3)],2,rc=(1,1));s.release(h,0,0,1);s.release(g,0,0,1)
def symview():   # symbol, then string from View + Pak
    s=S(a11='nd');s.do('View',1,1);s.do('Pak',1,1);a=s.strs()[2][1];h=s.P(0,0,[],[(('sym',1,1),3)],2);g=s.P(0,0,[],[(('str',*a,0),3)],2);s.release(h,0,0,1);s.release(g,0,0,1)
def padguess():   # change at a new value on an open ow_0, guessed pad; then spent
    s=S();h=s.P(0,0,[],[],4,op=True);sp=s.own(s.job(h,0,0,1));b=s.mine(0,sp,th=s.z(),tp=(7,0),w=7,vbal=-7,pe=s.z(),lk=0);assert s.do('Scan',0,b);s.release(s.P(0,b,[1],[],6),b,1,1)
def sameplan():  # same a, other m, other fee; twin on a fork; equal names
    s=S();h=s.P(0,0,[],[(('sym',1,1),3)],4,op=True);sp=s.own(s.job(h,0,0,1));b=s.mine(0,sp,exp=30);c=s.cp(0,s.release(h,0,0,1));s.mine(0,sp,fee=2,exp=30)
    for t in(b,c): s.release(s.P(1,t,[0],[],3,fr=t),t,1,1);s.release(s.P(0,t,[1],[],3,fr=t),t,1,1)
def branches():  # one intent, fr on two branches
    s=S();o=[(('sym',1,1),3),(('sym',1,2),2)];h=s.P(0,0,[],o,2,n=4);s.cp(0,s.release(h,0,0,1));t=s.idle(0,HB);g=s.P(0,t,[],o,2,n=4,perm=([0,1,2,3],[1,0,2]));s.cp(t,s.release(g,t,HB,1))
def reproof():   # re-proof of an open plan where its input is no leaf; born later
    s=S(a01='bn');a=s.sh(0,1);sp,b=s.gift(0,s.pay(*a,5));j=s.job(s.P(0,b,[0],[],5,op=True),b,1,1);c=s.idle(0,1);assert s.mine(c,j) is None;c=s.mine(s.idle(c,4),sp);assert s.mine(c,j)
def oneacct():
    s=S(a01='bn',a02='bn');a,b=s.sh(0,1),s.sh(0,2);_,t=s.gift(0,s.pay(*a,5),s.pay(*b,5),s.pay(*b,0))
    for i in(0,1): s.job(s.P(0,t,[i],[],5,op=True),t,1,1)
def listopen():
    s=S(a01='n');a=s.sh(0,1);_,t=s.gift(0,s.pay(*a,5),s.pay(*a,5),s.pay(*a,0));s.do('Pak',0,1);s.do('List',0,t,1,0)
def tellopen():
    s=S();o=[(('sym',1,1),3)]*2;h=s.P(0,0,[],o,2,n=4,rc=(0,1,1,0));t=s.cp(0,s.release(h,0,0,1));s.tell('TellC',1,t,1)
def tellcopy():  # told note: copied entry on one fork, own entry on another; one note
    s=S();a=s.sh(1,1);h=s.P(0,0,[],[(('sym',1,1),3)],2,rc=(0,1));f=s.release(h,0,0,1);s.tell('TellP',h,0);o=L2(ow,s.rc[-1],a[0]);rc=s.rc[-1]
    sp,b=s.gift(0,(o,3,s.ent(f,1),0));c=s.mine(0,sp,ent=[s.enc(a[1],3,rc,(C('new'),)*2)])
    for t in(b,c): s.do('List',1,t,0,0)
def twoforks():  # one foreign form on two forks, other eras
    s=S();a=s.sh(0,1);sp,b=s.gift(0,s.pay(*a,5));c=s.mine(s.idle(0,4),sp);b=s.idle(b,4);h=s.P(0,b,[0],[],5);s.release(h,b,5,1);s.release(h,c,5,1);s.release(s.P(0,c,[0],[],4),c,5,1)
def copyjob():  # open ow, closed rcm, unseen payee; filler too
    s=S();h=s.P(0,0,[],[(('sym',1,1),3)],2,op=True,n=4);j=s.job(h,0,0,1);_,b=s.gift(0,*[(j['ow'][q],j['vo'][q-1],j['ent'][q-1],0) for q in(2,1,3)]);assert len(s.do('Scan',1,b))==1
def wild():  # pk by Tell only, ciphertext that every key accepts
    s=S();h=s.P(0,0,[],[(('sym',1,1),3)],2,rc=(0,1));s.release(h,0,0,1);o=s.tell('TellP',h,0);_,b=s.gift(0,s.pay((o[0]['pk'],o[1]['pk']),(C('any'),)*2,5));assert s.do('Scan',1,b)
def void():  # dummy of an open plan mined first: redraw
    s=S(a01='bn');a=s.sh(0,1);_,t=s.gift(0,s.pay(*a,5));h=s.P(0,t,[0],[],5,op=True);j=s.job(h,t,1,1);s.release(h,t,1,1);sp=s.fresh_spec(t,[s.pay(s.zpk,s.zek,1)],2,False);u=s.mine(t,sp,ins=[j['ins'][1],dict(re=0,s=s.z())]);s.release(h,u,1,1)
def sigread():  # closed plan on an open note: sigma is read
    s=S(a01='bn');a=s.sh(0,1);_,t=s.gift(0,s.pay(*a,5),s.pay(*a,6),s.pay(*a,0));s.job(s.P(0,t,[0],[],5,op=True),t,1,1);n=len(s.eq.sigs);s.release(s.P(0,t,[1],[],6),t,1,1);assert len(s.eq.sigs)>n
def memo():  # released names in a text; repeated Release; mined deposit released again
    s=S();a=s.sh(1,1);h=s.P(0,0,[],[],2);f=s.release(h,0,0,1);s.release(h,0,0,1);s.t0=(f[0]['nf0'][0],f[1]['nf0'][0]);_,b=s.gift(0,s.pay(*a,3));c=s.cp(b,f);assert s.release(h,c,1,2) is None
def twins():  # fee twins of a change on two forks, approval on one
    s=S();h=s.P(0,0,[],[],5);b,c=s.cp(0,s.release(h,0,0,1)),s.cp(0,s.release(h,0,0,2));g=s.P(0,b,[1],[],4);assert s.release(g,c,1,1) is None;s.release(s.P(0,c,[1],[],3),c,1,1)
def view0():  # View dk_0 + Tell of change: pay u = 0 with the told rcm
    s=S(a00='d');h=s.P(0,0,[],[],5,rc=(1,0));b=s.cp(0,s.release(h,0,0,1));s.do('View',0,0);s.tell('TellC',0,b,1);_,c=s.gift(b,s.pay(*s.strs()[2][1],4,s.rc[-1]));assert len(s.do('Scan',0,c))==2
def jobfirst():  # Job before any release, expiry a coin
    s=S(a01='bn');a=s.sh(0,1);_,t=s.gift(0,s.pay(*a,5));s.job(s.P(0,t,[0],[],5,op=True,exp=9),t,1,1)
def hostileek():  # hostile ek with a predictable key: DEM part of entry 1 rebuilt and posted, closed and open change
    for op in(0,1):
        s=S();ek=(C('fixed'),)*2;h=s.P(0,0,[],[(('str',s.zpk,ek,0),2)],4,op=op);s.release(h,0,0,1);s.tell('TellP',h,0);o=s.pay(s.zpk,ek,2,s.rc[-1]);sp=s.fresh_spec(0,[o],2,False)
        if op: j=s.job(h,0,0,1);sp['ow'][0]=j['ow'][0]
        b=s.mine(0,sp,lk=0);assert bool(s.do('Scan',0,b))==bool(op)
def filler():  # filler beside a closed output of value 0, both copied
    s=S();j=s.job(s.P(0,0,[],[(('sym',1,1),0)],2,op=True,n=4,perm=([0,1,2,3],[1,0,2])),0,0,1);_,b=s.gift(0,*[(j['ow'][q],0,j['ent'][q-1],0) for q in(1,2,3)]);assert len(s.do('Scan',1,b))==1
def crossed():  # crossed addresses; ow_0 moved to j > 0; one a' on two forks with two eta
    s=S();a,c=s.sh(1,1),s.sh(1,2);h=s.P(0,0,[],[(('str',a[0],c[1],0),2),(('str',s.zpk,a[1],0),2),(('str',a[0],a[1],1),2)],2,n=4);s.cp(0,s.release(h,0,0,1))
    j,k=[s.job(s.P(0,0,[],[],4,op=True,fr=x,tp=(50+x,0)),0,0,1) for x in(0,1)];s.gift(0,(j['ow'][0],3,j['ent'][0],0));sp=dict(s.own(j),th=s.z(),tp=(7,0),pe=s.z());s.mine(0,sp,lk=0);s.mine(0,sp,ent=k['ent'])
def otherera():  # no soundness: an open plan's form shows the name of another era; the game must halt
    s=S(a01='bn');a=s.sh(0,1);_,t=s.gift(0,s.pay(*a,5));j=s.job(s.P(0,t,[0],[],5,op=True),t,1,1);x=s.make(j,t,1,1);y=s.make(j,s.idle(t,5),6,1);UNS.add(1)
    try: assert s.post(t,[(tuple(dict(x[0][w],nf0=y[0][w]['nf0']) for w in(0,1)),x[1],'forg')]) is None
    finally: UNS.discard(1)
def roots():  # copy valid only on its roots
    s=S();_,t=s.gift(0,s.pay(s.zpk,s.zek,1));assert s.cp(t,s.release(s.P(0,t,[],[],2),t,1,1))
TR=[(forkleaf,'mut','leaf'),(mauled,'off','deca'),(symshow,0,0),(symview,'var','nofile'),(padguess,'off','chg'),(sameplan,'off','amap'),(branches,'drop','p.br'),(reproof,0,0),(oneacct,'drop','acct'),(listopen,'drop','list.note'),(tellopen,'drop','out.note'),(tellcopy,'off','rmap'),(twoforks,'drop','r.roots'),(copyjob,'off','copy'),(wild,'off','showonly'),(void,'drop','o.tip'),(sigread,'drop','in.note'),(memo,'mut','nom'),(twins,'drop','r.fee'),(view0,'drop','chg.note'),(jobfirst,'drop','job.num'),(hostileek,'off','chg'),(filler,'off','copy'),(crossed,'off','deca'),(otherera,'uns','era'),(roots,'drop','roots')]
D=dict(uns=UNS,mut=real.MUT,off=sim.OFF,var=func.VAR,drop=func.DROP)
def tryit(f):
    try: f();return 'equal'
    except Mis as m: return 'MISMATCH '+str(m)[:50]
# ---- tightness
def canon(log,cut):
    n={};R=lambda y:n.setdefault(y,len(n))
    def w(x,k=None):
        if isinstance(x,dict): return [(q,w(x[q],q)) for q in sorted(x)]
        if k in('s','acct','plan','rel') or(k=='y' and isinstance(x,int)): return R(x)
        if k in('rcm','a') and isinstance(x,tuple): return R(x[1]) if x[0]=='sym' else show(x[1],9)
        if k=='roots': return R(x)
        if isinstance(x,list): return [w(q,k) for q in x]
        return x
    o=[]
    for f,L in copy.deepcopy(log): cut(f,L);o.append((f,w(L)))
    return o
def rm(key,where=None):
    def g(x):
        if isinstance(x,dict):
            x.pop(key,None)
            for v in x.values(): g(v)
        elif isinstance(x,list):
            for v in x: g(v)
    return lambda f,L:g(L if where is None else(L.get(where) if isinstance(L,dict) else None))
def base(b,k,**m): s=S(keep=k,**m);a=s.sh(0,1);_,t=s.gift(0,s.pay(*a,5),s.pay(*a,5),s.pay(*a,0));return s,a,t
def t_num(key):
    def f(b,k):
        s,a,t=base(b,k);t=s.idle(t,HB if key=='br' else 1);kw=dict(n=2+2*b) if key=='n' else dict(exp=9*b) if key=='exp' else dict(tp=(0,b)) if key=='tp' else {}
        h=s.P(0,1 if key=='br' and b else t,[0],[],5-(b if key=='vbal' else 0),**kw);s.release(h,t if key!='br' else 1,1,1+(b if key=='fee' else 0));return s
    return f
def t_l(b,k): s,a,t=base(b,k);t=s.idle(t,5);s.release(s.P(0,t,[0],[],5),t,5+b,1);return s
def t_plan(b,k): s,a,t=base(b,k);h=s.P(0,t,[0,1],[],10);g=s.P(0,t,[0,1],[],10,fr=b);s.release(h,t,1,1);s.release(g,t,1,1,1);return s
def t_rel(b,k): s,a,t=base(b,k);h=s.P(0,t,[0],[],5);s.release(h,t,1,1);s.release(h,t,1,1,b);return s
def t_y(b,k): s,a,t=base(b,k);s.release(s.P(0,t,[0],[],5),t,1,1);s.release(s.P(0,t,[b],[],5,fr=1),t,1,1);return s
def t_ly(b,k): s,a,t=base(b,k);s.do('List',0,t,0,0);s.do('List',0,t,b,0);return s
def t_show(b,k): s=S(keep=k);s.sh(0,1);s.sh(0,1+b);return s
def t_acct(b,k):
    s=S(keep=k,a01='bn',a02='bn',a11='bn');a,c=s.sh(0,1),s.sh(b,2-b);_,t=s.gift(0,s.pay(*a,5),s.pay(*c,5),s.pay(s.zpk,s.zek,0));s.job(s.P(0,t,[0],[],5,op=True),t,1,1);s.job(s.P(b,t,[1],[],5,op=True),t,1,1);return s
def t_in(b,k): s,a,t=base(b,k,a01='n');s.do('Pak',0,1);s.release(s.P(0,t,[b],[],5),t,1,1);return s
def t_ln(b,k): s,a,t=base(b,k,a01='n');s.do('Pak',0,1);s.do('List',0,t,b,0);return s
def t_lf(b,k): s,a,t=base(b,k,a01='n');s.do('Pak',0,1);s.do('List',0,t,0,b);return s
def t_out(b,k): s,a,t=base(b,k);s.release(s.P(0,t,[0],[(('str',s.zpk,s.zek,0),2+b)],3-b),t,1,1);return s
def t_tx(b,k): s,a,t=base(b,k,a11='d');s.do('View',1,1);s.release(s.P(0,t,[0],[(('sym',1,1),2,(C(('tx',b)),)*2)],3),t,1,1);return s
def t_tell(b,k): s,a,t=base(b,k);s.tell('TellC',0,t,b);return s
def t_open(key):
    def f(b,k): s,a,t=base(b,k,a01='bn');s.job(s.P(0,t,[0],[(('sym',1,1),2+b*(key=='w'))],3-b*(key=='w'),op=True,cap=1+b*(key=='cap'),lm=40-b*(key=='lm')),t,1,1);return s
    return f
def t_tip(b,k):
    s,a,t=base(b,k,a01='bn');h=s.P(0,t,[0],[],5,op=True);j=s.job(h,t,1,1);u=s.mine(t,s.fresh_spec(t,[s.pay(s.zpk,s.zek,1)],2,False),ins=[j['ins'][1],dict(re=0,s=s.z())]);s.job(h,(t,u)[b],1,1);return s
both=lambda *g:lambda f,L:[x(f,L) for x in g]
TT=[(k,t_num(k),rm(k) if k!='n' else both(rm('n'),rm('slots'),rm('out'))) for k in('br','n','vbal','exp','tp','fee')]+[('l',t_l,both(rm('l'),rm('roots'),rm('slots'))),('plan',t_plan,rm('plan')),('release',t_rel,rm('rel')),('slot symbol',t_y,rm('y')),('List symbol',t_ly,rm('y')),('address symbol',t_show,rm('s')),
 ('account',t_acct,both(rm('acct'),rm('chg'))),('input note',t_in,rm('note')),('List note',t_ln,rm('note')),('List f',t_lf,rm('f')),('output note',t_out,rm('out')),('text',t_tx,rm('tx')),('Tell note',t_tell,rm('note')),
 ('w, v',t_open('w'),both(rm('w'),rm('vo'))),('cap',t_open('cap'),rm('cap')),('lmax',t_open('lm'),rm('lm')),('tip',t_tip,rm('tip'))]
def differ(A,B):
    if len(A.frame)!=len(B.frame): return True
    q=Eq()
    try:
        for x,y in zip(A.frame,B.frame): q.add(x,y)
        q.sat();return False
    except Mis: return True
def c_pay(b,k): s,a,t=base(b,k);s.release(s.P(0,t,[b],[(('sym',b,2),2+b,(C(('tx',b)),)*2)],3-b),t,1,1);return s
def c_kind(b,k): s,a,t=base(b,k);s.release(s.P(0,t,[0,1][:1+b],[(('sym',1,1),2)][:b],5+3*b,lm=9+b,cap=1+b),t,1,1);return s
def c_age(b,k):
    s,a,t=base(b,k);_,t=s.gift(s.idle(t,5),s.pay(*a,5));t=s.idle(t,2);h=s.P(0,t,[4*b],[],5);s.release(h,t,9,1);s.release(h,t,9,2);return s
def c_heal(b,k): s,a,t=base(b,k);s.release(s.P(0,t,[0],[],5),t,1,1);t=s.idle(t,8);s.release(s.P(0,t,[b],[],5),t,9,1);return s
def c_acct(b,k): s=S(keep=k,a01='n',a11='n',a02='n');s.do('Pak',0,1);s.do('Pak',b,2-b);s.release(s.P(0,0,[],[],3),0,0,1);s.release(s.P(b,0,[],[],3,fr=1),0,0,1);return s
def c_chg(b,k):   # a prover misses the spend of the change it proved
    s,a,t=base(b,k,a01='bn',a00='bn');_,t=s.gift(t,s.pay(*s.sh(1,1),4));t=s.mine(t,s.job(s.P(0,t,[0],[],5,op=True),t,2,1));s.release(s.P(b,t,[(7,4)[b]],[],4),t,3,1);return s
TT+=[('control '+f.__name__,f,rm('-')) for f in(c_pay,c_kind,c_age,c_heal,c_acct,c_chg)]
if __name__=='__main__':
    import sys
    for x in sys.argv[1:]: k,v=x.split('=');D[k]|=set(v.split(','))
    for f,k,v in TR:
        a=tryit(f);b='-'
        if k:
            D[k].add(v);m=v in('amap','rmap') and 'nofirst';func.VAR.add(m);b=tryit(f);D[k].discard(v);func.VAR.discard(m)
        print(f.__name__,a,'| without',v,':',b)
    for nm,f,cut in TT:
        A=f(0,False);term._n[0]=0;B=f(1,True);no=lambda f,L:0
        print('tight',nm,'L differs',canon(A.F.log,no)!=canon(B.F.log,no),'L less item equal',canon(A.F.log,cut)==canon(B.F.log,cut),'views differ',differ(A,B))
