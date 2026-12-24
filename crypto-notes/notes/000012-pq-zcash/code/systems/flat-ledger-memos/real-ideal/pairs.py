# pairs.py: two scripts, each run Real against Ideal in lock step; compare the leak L' and the answers that a wallet obeying rules (Cov) and (Cr) passes on
import env,func,real,pub,term,sys
from env import *
for m in sys.argv[1:]: real.MUT.add(m);pub.PM.add(m)
_do=Env.do
if 'loose' in sys.argv:      # controls: Real's answers only, equivalence test off
    def soft(g):
        def f(*a,**k):
            try: return g(*a,**k)
            except Mis: pass
        return f
    Eq.add=soft(Eq.add);Eq.sat=soft(Eq.sat)
    Env.do=lambda s,mv,*a,**k:s.W[0].Scan(*a) if mv=='Scan' else s.W[0].Peek(*[x(0) if callable(x) else x for x in a]) if mv=='Peek' else _do(s,mv,*a,**k)
class W(Env):
    def __init__(s,op=()):      # op: {(j,u): 'bl nk dk sa'}; all else closed
        Env.__init__(s,1,3);op=dict(op)
        for k in s.mk: s.mk[k].update({m:m in op.get(k,'').split() for m in('bl','nk','dk','sa')})
        s.L=[];s.ans=[];s.tip=0;s.T=(C(('tx',0)),)*2
        for f in('File','Show','View','Pak','Tell','List','Release','Job'): setattr(s.F.sim,f,(lambda g,f:lambda L:(s.F.quiet or s.L.append((f,L)),g(L))[1])(getattr(s.F.sim,f),f))
    def pl(s,j,ins,out,w,op=False,rcm=(0,0),chg='',dep=0,fr=0,cap=1,n=2,pt=None):
        I=dict(n=n,out=[o+(s.T[0],) for o in out],vbal=-dep,exp=0,tp=(s.nid+1 if dep else 0,0),w=w,cap=cap,lm=40,post=C(None),pt=pt,**{'in':ins});s.nid+=bool(dep);h=len(s.plans)
        g=lambda w_:dict(I,out=[(s.adw(o[0])(w_),)+o[1:] for o in I['out']])
        assert s.do('Plan',h,j,s.tip,g,fr,0,(list(range(n)),list(range(n-1))),dict(plan=op,rcm=list(rcm)+[0,0],chg=dict(bl='bl' in chg,nk='nk' in chg))),'plan'
        s.plans.append((j,I,fr,0));return h
    def opn(s,h,tip,g=9):      # rule (Cov) at l = height of tip; g: window on numbers
        j,I=s.plans[h][:2];R=s.W[0];c=R.ch[tip]
        for a,z,i,v,tx in I['out']:
            if i:
                ct,K=R.A[j].chan(R.st(s.adw(a)(0)),z);hit=[]
                for t,i0,f in c.allforms():
                    if s.do('Peek','out',j,s.adw(a),z,tip,i0,quiet=True): p=f['pa'][0];hit.append(0 if p[0]==C('f') else [n for n in range(NI) if tag(K,n)==p[1]][0])
                if 0 not in hit or max(hit)<i-g: return False
        return True
    def rel(s,h,tip=None,fee=1,say=None,g=9,cred=False,tr=0):
        tip=s.tip if tip is None else tip;ok=s.opn(h,tip,g);P=s.W[0].P[h]
        if cred: ok=ok and all(o['c'] in[x['c'] for x in s.W[0].scan(P['j'],s.W[0].ch[tip]).values()] for o in P['ins'] if o)
        f=ok and s.release(h,tip,s.h[tip],fee,0,0,tr)
        if say: s.ans.append((say,bool(f),len(s.L)-bool(f)))
        return f and(f,None,'copy')
    def mine(s,it,tip=None): tip=s.tip if tip is None else tip;b=s.post(tip,[x for x in it if x]);assert b,'block';s.tip=b;return b
    def note(s,j,v,tip=None): tip=s.tip if tip is None else tip;return [(tip,o[0]) for o in s.do('Scan',j,tip,quiet=True) if o[2]==v][0]
    def cr(s,say,*js): s.ans.append((say,sum(len(s.do('Scan',j,s.tip,quiet=True)) for j in js),len(s.L)))
    def start(s,w=((0,6),(0,8),(1,6),(1,8))): s.mine([s.rel(s.pl(j,[],[],x,dep=x,fr=i)) for i,(j,x) in enumerate(w)])
    def zf(s,o,v,p,ow0=None,p0=None,w=1):      # a deposit (a form funded by a transparent coin) of Z with one chosen output
        s.nid+=1;sp=dict(vk=s.zvk,uw=s.zuw,sk=s.zsk,br=branch(s.h[s.tip]),n=2,vbal=-v-w,exp=0,tp=(s.nid,0),th=s.z(),ow=[ow0 or L2(ow,s.z(),s.zpk),o],vo=[v],w=w,cap=w,lm=40,ins=[dict(re=0,s=s.z()) for _ in(0,1)],pa=[p],p0=p0 or sw([s.z(),s.z(),s.z()]+[(C(0),)*2]*12),d='z')
        return s.make(sp,s.tip,s.h[s.tip],1)
    def told(s,h): o=s.do('TellP',h,0);return L2(ow,(o[0]['rcm'],o[1]['rcm']),(o[0]['pk'],o[1]['pk']))
    def zch(s,j,u):
        s.do('Show',j,u);st=tuple(s.known()[j*J+u]);S=sw(st);e=L2(encaps,st[1],s.z());ct=(e[0][0],e[1][0]);return dict(st=S,z=0,ct=ct,K=tuple(chkey(S[w],0,ct[w],e[w][1]) for w in(0,1)),lb=st[3])
    def canon(s):
        M={};n=lambda k,x:M.setdefault((k,x),len(M))
        def c(x,k=None):
            if isinstance(x,dict): return tuple((q,c(x[q],q)) for q in sorted(x))
            if k in('rcm','a'): return (x[0],n(x[0],x[1]))
            if k=='roots': return n('r',x)
            if k=='str': return tuple(n('str',y) for y in x)
            if isinstance(x,(list,tuple)) and k!='tp': return tuple(c(y,k) for y in x)
            return n('sym',x) if k in('plan','rel','o','acct','d','lb','ch','t','y','row') else n('str',x) if k in('pk','tx') else x
        return [(f,c(L)) for f,L in s.L]
Q=lambda u:('sym',2,u)
def opened(s,b):      # accounts 0 and 1 each open a channel to (2,1)
    s.start();F=[s.pl(j,[s.note(j,5)],[(Q(1),j,0,2)],3,rcm=(0,1-j)) for j in(0,1)];R=[s.rel(h) for h in F];s.mine(R[:1]);s.mine([s.rel(F[1])]);return F,R
def copythin(b):
    s=W();opened(s,b);h=s.pl(b,[s.note(b,7)],[(Q(1),b,1,3)],4,rcm=(0,1));r=s.rel(h,say='thin');s.mine([r]);s.cr('before',2);s.mine([]);s.mine([s.zf(s.told(h),3,s.pa(r[0],1))]);s.cr('copy credited',2);return s
def copyboth(b):
    s=W();F,R=opened(s,b);h=s.pl(b,[s.note(b,7)],[(Q(1),b,1,3)],4,rcm=(0,1));r=s.rel(h);base=s.blk[s.blk[s.tip][0]][0];s.tip=base
    s.mine([s.zf(s.told(F[0]),2,s.pa(R[0][0],1))]);s.mine([s.zf(s.told(h),3,s.pa(r[0],1))]);s.cr('copies on a fork',2);return s
def two(s):      # account 0 has opened (2,2); Y opens (2,1)
    s.start(((0,6),(0,8),(0,10)));s.mine([s.rel(s.pl(0,[s.note(0,9)],[(Q(2),0,0,2)],7))]);return s.pl(0,[s.note(0,5)],[(Q(1),0,0,2)],3)
def hold(b): s=W();Y=two(s);s.rel(Y);s.mine([]);s.rel(s.pl(0,[s.note(0,7)],[(Q(1+b),0,1,2)],5),say='follow-up');return s
def forkopen(b):
    s=W();Y=two(s);t=s.tip;s.mine([s.rel(Y)]);X_=s.pl(0,[s.note(0,7)],[(Q(1+b),0,1,2)],5);s.rel(X_);s.mine([],t);s.rel(X_,say='re-proof');return s
def retry(b,keep):
    s=W();s.start();x=s.note(0,5);s.rel(s.pl(0,[x],[(Q(1),0,0,2)],3));s.mine([s.rel(s.pl(0,[s.note(0,7)],[(Q(1+b),1,0,2)],5))])
    h=s.pl(0,[x],[(Q(1),1,1,2)],3,fr=1);h=h if not keep and s.opn(h,s.tip) else s.pl(0,[x],[(Q(1),0,0,2)],3,fr=1);s.rel(h,say='retry');return s
def window(b):
    s=W();Y=two(s);s.mine([s.rel(Y)]);s.rel(s.pl(0,[s.note(0,7)],[(Q(1),0,1,2)],5));s.mine([]);s.rel(s.pl(0,[s.note(0,6)],[(Q(1+b),0,2-b,2)],4),say='next number',g=1);return s
def realin(b):
    s=W();s.start();z=('str',)+s.zst;s.mine([s.rel(s.pl(0,[s.note(0,5)] if b else[],[(z,0,0,2)],2+5*b,dep=4))]);s.rel(s.pl(0,[s.note(0,7)],[(z,0,1,2)],5),say='thin');return s
def spoil(b,cred,drop=False):
    s=W({(0,1):'sa'});s.start(((0,6),(0,8)));c=s.zch(0,1);x=Lz(c,'f',c['lb'],5,s.T);t=s.tip;own=s.note(0,5);z=s.zf(x,5,x);s.mine([z]);zn=(s.tip,len(s.W[0].ch[t].lv))
    h=s.pl(0,[own if b else zn],[(Q(1),0,0,2)],3);r=s.rel(h);s.tip=t;s.mine([] if drop else[s.make(dict(z[3],pa=[s.junk()]),t,s.h[t],1)])
    s.ans.append(('released form valid',bool(s.post(s.tip,[r])),len(s.L)));r=s.rel(h,say='re-proof',cred=cred)
    if r: s.mine([r]);s.ans.append(('balance',sum(o[2] for o in s.do('Scan',0,s.tip,quiet=True) if o[4]),len(s.L)))
    return s
def tracer(b,op,chg=False):
    s=W({(0,1):'bl nk '+op});s.start(((1,6),(1,8)));m=s.rel(s.pl(1,[s.note(1,5)],[(('sym',0,1),0,0,3)],2,rcm=(0,1)));s.mine([m]);x=s.note(0,3)
    if chg: m=s.rel(s.pl(0,[x],[],3,rcm=(1,0),chg='bl nk'));s.mine([m]);x=s.note(0,2)
    v=3-chg;sp=s.job(s.pl(0,[x],[],v,op=True),s.tip,s.h[s.tip],1,0);i=sp['ins'][0];o=L2(ow,i['rcm'],L2(pk,L2(ak,i['bl'],L2(kd,sp['vk'],sp['uw'])),i['nk']));s.cr('before',0)
    if b: s.mine([s.zf(s.z(),0,s.junk(),o,(m[0][0]['p0'],m[0][1]['p0']),3) if chg else s.zf(o,v,s.pa(m[0],1))] if not op else[(lambda c:(lambda y:s.zf(y,4,y))(Lz(c,'f',c['lb'],4,s.T)))(s.zch(0,1))])
    else: op and s.do('Show',0,1);s.mine([])
    s.cr('planted',0);return s
def twindrop(b):
    s=W();s.start(((0,6),(0,8)));s.mine([s.rel(s.pl(0,[s.note(0,7)],[(Q(2),0,0,2)],5))]);sp=s.job(s.pl(0,[],[(Q(1),0,0,2)],2,op=True,dep=4),s.tip,s.h[s.tip],1,0)
    s.mine([s.make(dict(sp,vk=s.zvk,uw=s.zuw,sk=s.zsk,pa=[s.junk()]),s.tip,s.h[s.tip],1)]);s.cr('change kept',0);s.rel(s.pl(0,[s.note(0,5)],[(Q(1+b),0,1,2)],3),say='follow-up');return s
def lent(b):
    s=W();s.mine([s.rel(s.pl(0,[],[],x,dep=x,fr=x,rcm=(1,0),chg='bl nk')) for x in(6,)]+[s.rel(s.pl(0,[],[],x,dep=x,fr=x)) for x in(8,10)]);t=s.tip
    r1,r2=s.rel(s.pl(0,[s.note(0,7)],[(Q(1),0,0,2)],5)),s.rel(s.pl(0,[s.note(0,9)],[(Q(2),0,0,2)],7));s.mine([r1,r2]);h=s.pl(0,[s.note(0,5)],[(Q(1+b),0,1,2)],3,op=True);assert s.opn(h,s.tip)
    sp=s.job(h,s.tip,s.h[s.tip],1,0);s.mine([r2],t);s.mine([s.make(sp,s.tip,s.h[s.tip],1)]);s.cr('credits',2);return s
def reopen(b,op):      # one label twice: the same payer after a wipe, or another payer
    s=W({(2,1):op});s.start();op and s.do('Show',2,1);s.mine([s.rel(s.pl(0,[s.note(0,5)],[(Q(1),0,0,2)],3))]);s.mine([s.rel(s.pl(b,[s.note(b,7)],[(Q(1),0,0,2)],5))]);s.cr('credits',2);return s
def refee(b):
    s=W();s.start(((0,6),(0,8)));t=s.tip;h=s.pl(0,[s.note(0,7)],[(Q(1),0,0,1)],6,cap=2);r1,r2=s.rel(h),s.rel(h,fee=2);old=s.note(0,5);s.mine([r1]);ch=[(s.tip,o[0]) for o in s.do('Scan',0,s.tip,quiet=True) if o[2]==5][-1]
    k=s.pl(0,[old if b else ch],[(Q(2),0,0,2)],3);s.rel(k);s.mine([r2],t);s.rel(k,say='re-proof');return s
def persona(b):      # a payee hands one string to two personas; one account or two
    s=W();s.start();z=('str',)+s.zst;s.mine([s.rel(s.pl(0,[s.note(0,5)],[(z,0,0,2)],3))]);h=s.pl(b,[s.note(b,7)],[(z,0,1,2)],5);s.rel(h if s.opn(h,s.tip) else s.pl(b,[s.note(b,7)],[(z,0,0,2)],5));return s
def payee(b): s=W();Y=two(s);s.mine([s.rel(Y)]);s.mine([s.rel(s.pl(0,[s.note(0,7 if b else 6)],[(Q(1+b),0,1+b,2+b)],4),say='thin')]);s.cr('credits',2);return s
def viewer(b):      # a holder of the viewing key and the string
    s=W({(2,1):'dk sa',(2,2):'dk sa'});Y=two(s);s.mine([s.rel(Y)]);s.do('View',2,1);s.mine([s.rel(s.pl(0,[s.note(0,7)],[(Q(1+b),0,1,2+b)],5-b))]);return s
def tellpair(b):      # two told changes: one account or two
    s=W();s.start();hs=[s.pl(j,[s.note(j,v)],[],v,rcm=(1,0)) for j,v in((0,5),(b,7))];s.mine([s.rel(h) for h in hs]);s.do('TellC',0,*s.note(0,4));s.do('TellC',b,*s.note(b,6));return s
def late(b):      # a hostile payer opens late, then the opening is forked out; the note was spent or not
    s=W({(0,1):'sa'});s.start(((0,6),(0,8)));c=s.zch(0,1);own=s.note(0,5);x=Lz(c,'t',L2(tag,c['K'],1),5,s.T);n=len(s.W[0].ch[s.tip].lv);s.mine([s.zf(x,5,x)]);t=s.tip;y=Lz(c,'f',c['lb'],0,s.T);s.mine([s.zf(y,0,y)])
    h=s.pl(0,[own if b else(s.tip,n)],[(Q(1),0,0,2)],3);s.rel(h);s.mine([],t);s.rel(h,say='re-proof, path only');s.rel(h,say='re-proof, credit retested',cred=True,fee=1);return s
def plant(b,scope):      # Z pays A on a far number (Sync's window g = 1 misses it, Resync finds it), then B's payer asks for a Resync, or B's owner is wiped
    s=W({(0,1):'sa',(0,2):'sa',(1,2):'sa'});c=s.zch(0,1);d=s.zch(b,2);P=[Lz(c,'f',c['lb'],1,s.T),Lz(d,'f',d['lb'],1,s.T),Lz(c,'t',L2(tag,c['K'],2),3,s.T)];s.mine([s.zf(x,x.v,x) for x in P])
    seen=lambda full:sum(o[1]==1 and(full or o[5]<=1) for o in s.do('Scan',0,s.tip,quiet=True))
    rescanned={(b,u) for u in range(J)} if scope else {(b,2)}      # the wallet's policy: all of B's account, or B alone. A is address (0,1) and B is (b,2)
    s.ans.append(('acks on A',seen(0),len(s.L)));s.ans.append(('after Resync for B',seen((0,1) in rescanned),len(s.L)));return s
def filler(b): s=W();Y=two(s);s.mine([s.rel(Y)]);s.mine([s.rel(s.pl(0,[s.note(0,7)],[(Q(1),0,1,2)] if b else[],7-2*b))]);return s
def clone(b,k):      # a copy repeats a number, on other notes and values
    s=W();Y=two(s);s.mine([s.rel(Y)]);s.mine([s.rel(s.pl(0,[s.note(0,7)],[(Q(1),0,1,2)],5))]);s.mine([s.rel(s.pl(0,[s.note(0,6)],[(Q(1+b*k),0,1,2+b*(1-k))],4-b*(1-k)))]);s.cr('credits',2);return s
def inform(b):      # a lent deposit holds opening and follow-up; its twin drops the opening (b = 0) or keeps it
    s=W();sp=s.job(s.pl(0,[],[(Q(1),0,0,2),(Q(1),0,1,3)],2,op=True,dep=7,n=4),0,0,1,0);s.mine([s.make(dict(sp,vk=s.zvk,uw=s.zuw,sk=s.zsk,exp=30,pa=[sp['pa'][0] if b else s.junk()]+sp['pa'][1:]),0,0,1)])
    s.ans.append(('payer reads thin as mined',bool(s.do('Peek','out',0,s.adw(Q(1)),0,s.tip,1,quiet=True)),len(s.L)));s.cr('payee credits',2);return s
def postname(b,rep_): s=W();s.start();s.mine([s.rel(s.pl(0,[s.note(0,5)],[],5,pt=0))]);s.mine([s.rel(s.pl(b,[s.note(b,7)],[],7,pt=1-rep_))]);return s
def stale(b): s=W();s.start(((0,6),(0,6)));S=[(s.tip,o[0]) for o in s.do('Scan',0,s.tip,quiet=True)];s.mine([s.rel(s.pl(0,S[:1],[],5))]);s.rel(s.pl(0,[S[b]],[],5,fr=1),say='stale');return s
def filed(b,m): s=W({(2,1):m,(2,2):m});s.do('File',2,1);s.start();s.mine([s.rel(s.pl(0,[s.note(0,5)],[(Q(1+b),0,0,2)],3))]);return s
def fakefat(b):      # a viewer who saw the held opening posts a fat part under K with a junk ct; opening rule by trial alone (b = 0) or by rebuilding the part
    s=W({(2,1):'dk sa'});s.start();s.do('Show',2,1);s.do('View',2,1);s.rel(s.pl(0,[s.note(0,5)],[(Q(1),0,0,2)],3));s.used=[(0,Q(1),0)];c=s.hon();x=Lz(c,'f',c['lb'],0,s.T,s.z());s.mine([s.zf(x,0,x)])
    h=s.pl(0,[s.note(0,7)],[(Q(1),0,1,2)],5);f=s.W[0].ch[s.tip].forms[0];ok=not b or f['pa'][0][4]==X(c['ct'][0],mask(c['st'][0],f['a'],1))
    r=ok and s.rel(h);s.mine([r]);s.ans.append(('thin mined',bool(r),0));s.cr('payee credits',2);return s
def ctswap(b):      # Z lacks the string but has pk and the parts of a lent deposit; its twin keeps label and check over a junk ct (b = 0) or Z's own
    s=W({(2,1):'nk'});sp=s.job(s.pl(0,[],[(Q(1),0,0,2)],2,op=True,dep=4),0,0,1,0);s.do('Pak',2,1);p=sp['pa'][0];st=[x if x is not None else s.z() for x in s.known()[2*J+1]];y=peek(p[0][4])
    if y[0]=='kem': st[1]=(y[1],st[1][1])      # as in env.py: the premise is IND-CCA, so a readable ciphertext is taken to show ek
    S=sw(st);e=L2(encaps,st[1],s.z());ct=(e[0][0],e[1][0]);c=dict(st=S,ct=ct,K=tuple(chkey(S[w],0,ct[w],e[w][1]) for w in(0,1)))
    x=Lz(c,'f',st[3],2,s.T,ct if b else s.z(),(p[0][5],p[1][5]));s.mine([s.make(dict(sp,vk=s.zvk,uw=s.zuw,sk=s.zsk,pa=[x],ow=[sp['ow'][0],x]),0,0,1)]);s.cr('payee credits',2);return s
def otip(b):      # opening tested on the tip with an older anchor (b = 0), or under the anchor used
    s=W();s.start();t=s.tip;s.mine([s.rel(s.pl(0,[s.note(0,5)],[(Q(1),0,0,2)],3))]);h=s.pl(0,[s.note(0,7)],[(Q(1),0,1,2)],5);assert s.opn(h,s.tip)
    f=s.release(h,s.tip,s.h[t]+b,1,0,0,0);s.mine([],t);x=s.post(s.tip,[(f,None,'copy')]);s.ans.append(('thin mined without opening',bool(x),0));return s
def mutree(b):      # mu out of the tree (b = 0) or in: a twin of a lent opening keeps cm, spoils the part
    b or pub.PM.add('nolamrt');s=W();s.start();t=s.tip;sp=s.job(s.pl(0,[],[(Q(1),0,0,2)],2,op=True,dep=4),t,s.h[t],1,0);s.mine([s.make(sp,t,s.h[t],1)]);r=s.rel(s.pl(0,[s.note(0,7)],[(Q(1),0,1,2)],5))
    s.mine([s.make(dict(sp,vk=s.zvk,uw=s.zuw,sk=s.zsk,pa=[s.junk()]),t,s.h[t],1)],t);x=s.post(s.tip,[r]);s.ans.append(('thin mined without opening',bool(x),0));pub.PM.discard('nolamrt');return s
def shift(b):      # closed change of w = 4 or 6; a liar serves pad + 2, fee + 2 under made-up roots
    s=W();s.start();f=s.rel(s.pl(0,[s.note(0,7)],[(Q(1),0,0,3-2*b)],4+2*b))[0];g=tuple(dict(x,fee=3,p0=x['p0'][:2]+(X(x['p0'][2],C(2)),)+x['p0'][3:]) for x in f)
    s.do('Fake','f',s.tip,lambda w:[[g[w]]],[],());n=len(s.W[0].ch['f'].lv)-1;s.ans.append(('credited',bool(s.W[0].Serve(1,0,'f',n,n)),len(s.L)));return s
if __name__=='__main__':
  for nm,f in [('pad and fee shifted',shift),('opening on tip | under anchor',otip),('mu out of | in the tree',mutree),('fake fat: trial | rebuild',fakefat),('twin splits one form',inform),('twin swaps ct, sa closed',ctswap),('post names fresh',lambda b:postname(b,0)),('post name repeated',lambda b:postname(b,1)),('stale copy',stale),('stored row, sa closed',lambda b:filed(b,'')),('stored row, sa open unshown',lambda b:filed(b,'sa')),('plant, wallet-wide Resync',lambda b:plant(b,1)),('plant, Resync of B only',lambda b:plant(b,0)),('control: filler or payee',filler),('clone: same number or not',lambda b:clone(b,1)),('clone: value stays shut',lambda b:clone(b,0)),('copy of a told thin',copythin),('copies of fat, thin',copyboth),('hold opening',hold),('fork out opening',forkopen),('retry keeps (z,i)',lambda b:retry(b,1)),('retry repicks kind',lambda b:retry(b,0)),('hold g numbers',window),('real input',realin),
    ('spoil, path only',lambda b:spoil(b,0)),('spoil, credit retested',lambda b:spoil(b,1)),('fork note out',lambda b:spoil(b,0,1)),('tracer, sa closed',lambda b:tracer(b,'')),('tracer on change',lambda b:tracer(b,'',1)),('tracer with string',lambda b:tracer(b,'sa')),
    ('twin drops opening',twindrop),('lent thin on fork',lent),('reopen, sa closed',lambda b:reopen(b,'')),('reopen, holder',lambda b:reopen(b,'sa')),('fee swap',refee),('one string, two personas',persona),('control: payee, value, number',payee),('viewing key',viewer),('two told changes',tellpair),('late opening forked out',late)]:
      try:
          r=[]
          for b in(0,1): s=f(b);s.eq.sat();r.append((s.canon(),s.ans))
          d=next((i for i,(x,y) in enumerate(zip(r[0][1],r[1][1])) if x[:2]!=y[:2]),None);n=r[0][1][d][2] if d is not None else None
          Le=r[0][0][:n]==r[1][0][:n];print('%-30s %-22s %s'%(nm,'L differs' if not Le else 'SAME' if d is None else 'L equal, ANSWER differs',[(x[0],x[1],y[1]) for x,y in zip(r[0][1],r[1][1])]))
      except(Mis,AssertionError,IndexError) as e: print('%-30s ERROR %r'%(nm,str(e)[:150]))
      pub.PM.discard('nolamrt')      # set by mutree, and left on if that script stops early
