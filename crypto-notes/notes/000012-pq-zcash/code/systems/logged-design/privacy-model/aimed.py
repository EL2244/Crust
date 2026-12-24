# Aimed scripts for the changes under which controls.out and mutants.out show no difference. A script runs intact and with the change.
# Some run twice more, under further changes that remove what stands in for the rule. A script wins if the views differ or it returns True:
# on a halting event with sound proofs (twice, pasted), or on a test of the real world's hidden state (altered, shifted, coins, pads).
import re
from environment import *
class Aim(Env):
    def __init__(s):
        Env.__init__(s,next(i for i in range(99) if Env(i).cf[0][3][3]==2));s.tip=0
        for k,v in s.F.mk.items(): s.F.mk[k]=dict(bl=1,nk=1,sa=1) if k[0]!='K' else 0      # viewing keys closed, addresses open
    def show(s,j,u): o=s.do('Show',j,u);return o['pk'],o['ek'],0,o['lb'],o['sa'],o['par']
    def mine(s,*it,tip=None): b=s.post(s.tip if tip is None else tip,list(it));assert b;s.tip=b
    t=property(lambda s:s.R.ch[s.tip].t)
    def form(s,sp): return s.make(sp,s.tip,s.t,1)
    def pay(s,*outs): return s.spec(s.tip,[o or dict(ow=s.z(),v=0,pa=s.junk()) for o in outs],len(outs)+1)
    def gift(s,j,u,v=6): sp=s.pay(dict(st=s.show(j,u),v=v,tx=O(),co=s.z()));s.mine(s.form(sp));return sp,(s.tip,len(s.R.ch[s.tip].lv)-1)
    def new(s,j,ins=(),out=(),n=2,w=4,fr=0,**k):
        vb=6*len(ins)-sum(o[1] for o in out)-w;h=len(s.plans)
        I=dict({'n':n,'in':list(ins),'out':list(out),'vbal':vb,'exp':0,'tp':(s.nid_()*(vb<0),0),'w':w,'cap':3,'lm':40,'S':(0,1,2),'bid':(1,1,1),'lent':0,'par':0},**k)
        assert s.do('Plan',h,j,s.tip,I,fr,1,(list(range(n)),list(range(n-1))),dict(plan=1,chg=dict(bl=1,nk=1,sa=1),rcm=[1]*n));s.plans.append((j,I,fr,1));return h
    def rel(s,h): o=s.do('Release',h,s.tip,s.t,2,1,0,0,1);return o['f'],None,o['ap'],None
    def lend(s,x):
        h=s.new(0,[x],w=6,lent=1);o=s.do('Job',h,s.tip,s.t,2,1,0,1);s.do('Reply',h,0);f,w=o['f'],o['w']
        return dict(w,**f,o0=w['ow'][0],out=[dict(ow=a,pa=p,v=v) for a,p,v in zip(w['ow'][1:],f['pa'],w['vo'])],ins=w['in'],d='job')
    def told(s,*a): o=s.do(*a);return L2(ow,o['rcm'],o['pk'])
    def lists(s,j,u): return any(x['u']==u and x['t']==s.t-1 for x in s.R.scan(j,s.R.ch[s.tip]).values())      # in the last block
T=C(('tx',0))
def two(s): s.rel(s.new(0));s.rel(s.new(0))      # two deposits
def copied(s): h=s.new(0,out=[(('sym',1,0),2,T)]);f=s.rel(h)[0];s.mine(s.form(s.pay(dict(ow=s.told('TellP',h,1),v=2,pa=f['pa'][0]))))      # a told output, in a bundle of Z
def doubled(s): o=dict(st=s.show(0,0),v=2,tx=T,co=s.z());s.mine(s.form(s.pay(o,0,o)))      # one output in two groups
def twice(s): o=dict(ow=s.z(),v=0,pa=s.junk());s.mine(s.form(s.pay(o,0,o)));return bool(s.halt([s.tip]))      # one owner and value in two groups
def closed(s): h=s.new(0,out=[(('sym',1,0),2,T)]);s.F.rm['R',s.F.H[h],1]=0;return h      # a payment to an address that Z has not seen
def pasted(s): f=s.rel(closed(s))[0];s.mine(s.form(s.pay(dict(ow=s.z(),v=0,pa=f['pa'][0]))));return bool(s.halt([s.tip]))      # its part, in a bundle of Z
def ahead(s): h=closed(s);f,w,ap,_=s.form(s.pay(0));s.mine((dict(f,cm=[Pr((s.R.P[h]['f']['cm'][0],N('guess')))]),1,ap,dict(d='forge')));s.rel(h)      # Z guesses its commitment before the release
def crossed(s): a,b=s.show(0,0),s.show(0,1);s.mine(s.form(s.pay(dict(st=a[:1]+b[1:2]+a[2:],v=2,tx=T,co=s.z()))))      # one address under the key of another
def taken(s):      # a release merged from its handle, and from its bytes
    x=s.gift(0,0)[1];h=s.new(0,[x],w=6);s.do('RelC',1,h,s.tip,s.t,2,1,0,0,1);o=s.do('Publish',('L',1,0))['rel'][0];s.do('Take',2,o,Pr(w.ch[s.tip].roots(s.t) for w in s.W))
    s.do('Merge',3,[[('L',1,0)]],s.tip);s.do('Merge',4,[[('T',2,0)]],s.tip);s.do('Unite',('N',3,0,()),('N',4,0,()))
def older(s):      # an older build reads a payment from and to a format that it does not list
    PM.add('short');a=('str',)+s.zs[0][:5]+(2,);s.mine(s.rel(s.new(0,[s.gift(0,3)[1]],[(a,2,T)])));BD[0]=0;s.do('Scan',0,s.tip);s.do('Peek','reb',0,a,s.tip,len(s.R.ch[s.tip].lv)-1)
def unborn(s):      # a lent spend is mined on a fork before its input, which follows in the next epoch
    g,x=s.gift(0,0);sp=s.lend(x);s.mine(tip=0);s.mine(s.form(sp))
    while s.t<E: s.mine()
    s.mine(s.form(g))
def again(s):      # a lent spend is mined in two epochs
    sp=s.lend(s.gift(0,0)[1]);s.mine(s.form(sp))
    while s.t<=E: s.mine()
    s.mine(s.form(sp))
def change(s,x): c=post(s.R.ch[s.tip],[W(x[:3],0)],[],s.R.box);return bool(c) and any(o['u']=='c' for o in s.R.scan(0,c).values())
def altered(s): sp=s.lend(s.gift(0,0)[1]);p=sp['p0'];return change(s,s.form(dict(sp,p0=p[:3]+(s.z(),)+p[4:])))      # the borrower alters a send record, and the wallet lists the change
def shifted(s): f,_,ap,_=s.rel(s.new(0));p=f['p0'];return change(s,(dict(f,fee=4,p0=(p[0],L2(X,p[1],C(2)))+p[2:]),None,ap))      # w and the fee are both raised by 2
def guessed(s):      # Z copies a told change into its own bundle, and guesses the 7 bytes of pad on w but no more
    r=s.rel(s.new(0));s.mine(r);o=s.told('TellC',0,s.tip,0);pw=real.Acct.pw;real.Acct.pw=lambda A,a,r,n:pw(A,a,r,n) if n==1 else N('junk')
    try: x=s.form(dict(s.pay(0),o0=o,p0=r[0]['p0'],w=4,cap=4,vbal=-4,lk=(0,0)))
    finally: real.Acct.pw=pw
    s.mine(x)
def coins(s): p=[s.R.P[s.new(0,out=[(('sym',1,u),2,T)],tp=(1,0))]['f']['pa'][0][2] for u in(0,1)];return peek(p[0])[2]==peek(p[1])[2]      # one coin under two keys
def pads(s): x=s.gift(2,0)[1];p=[s.R.P[s.new(2,[x],n=6,w=6,S=S)]['w']['seat'][0] for S in((0,1,2),(1,0,2))];return p[0]['k']==p[1]['k']      # one pad on two keys
def script(seed,steps,opt=''):      # one random script, from a picked seed
    def f(s): OPT.add(opt);return bool(run(seed,steps)[0])
    return f
PLAYS={'mut:conostr':(coins,'mut:nostr'),'mut:etanorec':(altered,'pm:am.nom'),'mut:etanow':(shifted,'uns:1'),'mut:knoY':(pads,'mut:noS'),'mut:nopz':(guessed,''),
  'mut:pw.nor':(two,'mut:pw.noa'),'mut:snom':(two,'mut:snoth'),'mut:snoth':(two,'mut:snom'),'mut:scan.noi':(crossed,''),
  'pm:hd.noa':(pasted,''),'pm:pad.noa':(copied,'pm:hd.noa pm:rc.noa'),'pm:rc.noa':(copied,'pm:hd.noa pm:pad.noa'),
  'pm:noalg':(twice,''),'pm:nolam':(doubled,'pm:noalg pm:rc.noj'),'pm:rc.noj':(doubled,'pm:noalg pm:nolam'),
  'pm:hd.noj':(doubled,'pm:noalg pm:pad.noj pm:rc.noj'),'pm:pad.noj':(doubled,'pm:noalg pm:hd.noj pm:rc.noj'),
  'var:notake':(taken,''),'var:sureall':(older,''),'var:reball':(older,''),'uns:leaf':(unborn,''),'uns:show':(ahead,''),'uns:rplan':(again,'uns:rcm uns:rspend'),
  'uns:rcm':(script(142,260),''),'uns:rspend':(script(116,260),''),'uns:guess':(script(5,220,'luck'),''),'uns:early':(script(76,220,'luckstr'),''),'uns:blind':(script(12,220,'luckstr'),'')}
def play(f,uns,cuts):
    for v in SETS.values(): v.clear()
    for c in cuts+['uns:1']*uns: k,v=c.split(':');SETS[k].add(v)
    BD[0]=1;s=Aim()
    try: r=f(s);return 'wins' if r else r is None and s.eq.sat() or 'fails'
    except Mis: return 'fails' if uns and s.halt(s.tips[1:]) else 'wins'
    except AssertionError: return 'fails'
for x in re.findall(r' ((?!opt)\w+:\S+) 0 of',open('mutants.out').read()+open('controls.out').read()):
    if x not in PLAYS: print('LIVE',x+': no attack');continue
    f,more=PLAYS[x];r=[play(f,x[:3]=='uns',c) for c in[[],[x]]+[more.split(),[x]+more.split()]*bool(more)];assert r[0]=='fails'
    print('killed' if r[1]=='wins' else 'LIVE',x+': intact',r[0]+', changed',r[1]+('; under %s %s, and changed %s'%(more,*r[2:]) if more else''))
