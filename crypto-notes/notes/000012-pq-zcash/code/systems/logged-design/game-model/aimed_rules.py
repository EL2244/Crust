# one attack for each rule, or set of rules, that the other attackers leave standing; the option case names it
from moves import *
import founding
A={}
def case(*ks):
    def f(g):
        for k in ks: A[k]=g
        return g
    return f
BIG=Cap(9999,12,9,2,30,9999,5)
def rl(par=None,t0=0,g0=1,L=3,cuts=tuple(range(4,29,4)),depth=5,room=12,cap=CAP): return mkrule(par,t0,'M',g0,L,cuts,depth,(1,3,6),2,1,room,cap)
class Aim(Run):
    def begin(s,*rs):      # notes for a solo account, two rosters and the adversary; a clear coin each for the solo account and the adversary
        s.tip=start(rs or (rl(),)); s.tips=[s.tip]; h=s.h=s.hon[0]; s.S=('s',h,HAC); s.X=s.roster('x',2,s.hon[:2]+s.rev[:1]); s.V=s.roster('v',2,s.hon[:1]+s.rev); s.founded=[s.X[1]]
        s.blk(mints=[mkhan(s.file(x),'pA',new())+(100,) for x in (s.S,s.X,s.V)]+[s.mint(100,3)],take=((s.ak,60),(clear(h,HAC),60))); s.to(3)
    def roster(s,nm,t,mem): return ('r',Ros(nm,t,tuple(sorted((entry(m,nm) for m in mem),key=lambda e:e[0].rnd))))
    def mint(s,v,i,k=None): k=k or (fkd(s.AF),new(),new(),new()); s.own.append(Op(*k,v,*mintal(s.tip.t,i))); return H('ow',k[3],mkpk(*k[:3])),new(),v
    def blk(s,o=NOOBJ,mints=(),take=None): n=ok(s.tip,close(s.tip,o,mints,take,force=True)); n and s.adopt(n); return n
    def to(s,t):
        while s.tip.t<t: s.blk()
    def rich(s):      # a pool above the modulus of sums
        for _ in range(8): s.blk(mints=[s.mint(198,i) for i in range(3)])
        s.to(s.tip.t+MD)
    def coin(s,o): k,c=[x for x in s.tip.utxo.items() if x[1][0] is o][0]; return ((k+(c[2],),),()),(c[:2],)
    def place(s,src,sd): return s.file(src).lv.index(kleaf(sd,('m',src[1].name)))
    def ask(s,src,n=2,seats=(0,),ins=None,outs=(),tp=None,cv=(),**k):
        st=s.tip; r=rule(st,st.t); F=s.file(src); C=C_(n); R_=max(F.t,min(C,r.Rs)); ins=[c.inp for c in s.notes(F,st)[:1]] if ins is None else ins
        outs=tuple(outs)+tuple(s.filler() for _ in range(n-1-len(outs))); vb=sum(v for _,v in (tp or ((),()))[1])-sum(v for _,v in cv)
        return Req(src[2] if src[0]=='s' else None,src[1] if src[0]=='r' else None,'pA',r.name,s.bid(r,True),n,R_,vb,0,tp,cv,tuple(ins)+(None,)*(n-len(ins)),outs,sum(i.v for i in ins)-sum(o[3] for o in outs)-vb,
            fbytes(n,R_,1,tp,[n]+[1]*(n-1)),st.t+9,(new(),new()),tuple(new() for _ in range(C)),(tuple(seats)+(None,)*C)[:C],0,new(),fkd(s.AF),())._replace(**k)
    def press(s,sd,q,g=0): return Approve(sd,q._replace(g=g)) and w.log[-1]
    def forged(s,sd,nm,q,g,uw=UW): z=kz(sd,nm) if sd else new(); k=new(); return (Fk(z),uw,k)+aprove(q.br,s.plan(s.h,q).m,g,z,k,new())
    def freeze(s,rep,kind='full'):
        if not all(rep.values()): return
        e=rep[0]; st=s.tip
        if Frz(st,e,st.t,e.q.cap,s.sigs(st,e.q.tp,e.pl.m),rep,NOOBJ,[],0,[[(kind,'own',g) for g in range(C_(e.q.n))]])=='WIN': s.win.add('Frz')
    def send(s,q,rep):
        for _ in range(6): s.emit(s.tip,s.plan(s.h,q),q,rep,True)
    def ring(s,o,F=None,n=2,l=None,**k): p=s.plain(s.tip,[o] if o else [],F or s.AF,n,s.tip.t if l is None else l,**k); F or s.seat(p['G'][0],s.AF,0); return p
    def held(s,q): P=s.plan(s.h,q); st=s.tip; se,ap=s.flat({0:s.press(s.h,q)},q.R,C_(q.n),q.br,P.m); return s.obj(*finish(st,P,st.t,q.cap,collections.defaultdict(new),se),ap)
    def node(s,o,*ch): n,b=mknodes([((rule(s.tip,s.tip.t).name,3,len(ch)),list(ch))])[0]; return Obj(o.forms,(n,),{**o.mat,**{('head',)+x[5][1:]:head(x[6][0]) for x in ch if x[0][0]=='L'},nname(n):b})
    def kids(s,o): c=joint(s.tip,o.forms); return [child(o,c,t) for t in o.tops]
    def restores(s):
        for _ in range(60): s.restore(s.tip)
# requests that the device should refuse
@case('A.inkd')
def _(s):
    s.begin(); F=s.file(s.S); m=s.mint(90,0,(fkd(s.AF),*keys(F.vr,'pA','a','L'),new())); s.blk(mints=[m]); s.to(6); o=s.own[-1]
    s.freeze({0:s.press(s.h,s.ask(s.S,ins=[Inp('pA','a','L',*o[3:])],over=((('kd',0),o.kd),)))})
@case('A.capg')
def _(s): s.begin(); s.freeze({0:s.press(s.h,s.ask(s.S,4,over=((('cap',1),50),)))})
@case('A.br')
def _(s): a=rl(); s.begin(a,rl(a,2)); s.freeze({0:s.press(s.h,s.ask(s.S,bid=s.bid(a,True)))})
@case('A.t')
def _(s): s.begin(); s.freeze({0:s.press(s.h,s.ask(s.X,4,(s.place(s.X,s.h),)))})
@case('A.dist')
def _(s): s.begin(); q=s.ask(s.X,4,(s.place(s.X,s.h),)*2); s.freeze({g:s.press(s.h,q,g) for g in (0,1)})
@case('A.V1+G:V1.Rlo')
def _(s): s.begin(); s.freeze({0:s.press(s.h,s.ask(s.S,4,R=1))})
@case('A.floor+G:V1.floor')
def _(s): s.begin(); s.freeze({0:s.press(s.h,s.ask(s.S,cap=1))})
@case('A.tbal+G:Tr.bal')
def _(s): s.begin(); q=s.ask(s.S,tp=((),((s.ak,5),))); s.freeze({0:s.press(s.h,q._replace(vbal=3,w=q.w+2))})
@case('A.at+Z.g')
def _(s): s.begin(); s.freeze({0:s.press(s.h,s.ask(s.S,4),1)})
@case('A.own+Z.key')
def _(s): s.begin(); q=s.ask(s.X,4,[s.place(s.X,x) for x in s.hon[:2]]); s.freeze({g:s.press(s.h,q,g) for g in (0,1)})
@case('A.pN+Z.open')
def _(s): s.begin(); q=s.ask(s.X,4,(s.place(s.X,s.h),3)); s.freeze({0:s.press(s.h,q),1:s.forged(0,0,q,1)})
@case('A.noprove+Z.real')
def _(s): s.begin(); tp,cv=s.coin(clear(s.h,HAC)); s.freeze({0:s.press(s.h,s.ask(s.S,ins=[],tp=tp,cv=cv))})
@case('tape.req+tape.g+A.at')
def _(s): s.begin(); q=s.ask(s.S,4); [s.press(s.h,q,g) for g in (0,1)]
# addresses that the device should not give
@case('Ad.par')
def _(s): s.begin(); o=Addr(s.h,s.bid(s.tip.rules[0],True),'pX',new(),acct=HAC,handle=True); o and s.blk(mints=[o+(50,)]); s.to(7)
@case('A.t2+c5.odd')
def _(s):      # a roster with threshold 0. Free: a spend with no seat
    s.begin(); src=s.roster('z',0,[s.h,s.rev[0]]); ro=src[1]; F=s.file(src); o=Addr(s.h,s.bid(s.tip.rules[0],True),'pA',new(),Xb=ro,pl=s.place(src,s.h),ta=tau(s.h,'z',Wd(ro,ro)),handle=True)
    if not o: return
    s.blk(mints=[o+(100,)]); s.to(6); s.all=True; w.inH=lambda *a: False
    if s.fire(s.ring(s.notes(F,s.tip)[0].o,F,6,R_=2),s.tip): s.win.add('Free')
@case('F.X','F.kd','F.write+A.own')
def _(s): s.win|={'F.'+x for x in founding.sitting(2,2,0,0)[2]}; s.begin()
# premises of freezing and of restoring
@case('Z.held')
def _(s):
    s.begin(); F=s.file(s.V); q=s.ask(s.V,4,[s.place(s.V,x) for x in (s.h,s.rev[0])]); rep={0:s.press(s.h,q),1:s.forged(s.rev[0],('m','v'),q,1)}
    p=s.ring(s.notes(F,s.tip)[0].o,F,4); [s.seat(p['G'][g],F,s.place(s.V,x),('m','v')) for g,x in enumerate(s.rev)]; s.fire(p,s.tip); s.freeze(rep)
@case('Z.open')
def _(s): s.begin(); q=s.ask(s.X,4,[s.place(s.X,x) for x in (s.h,s.rev[0])]); s.freeze({0:s.press(s.h,q),1:s.forged(s.rev[0],('m','x'),q,1,new())})
@case('Z.full+G:V6.every+G:V6.head1')
def _(s): s.begin(); s.freeze({0:s.press(s.h,s.ask(s.S))},'head')
@case('R.K')
def _(s): s.begin(); s.to(30); s.restores()
@case('R.sum')
def _(s): s.begin(); s.blk(mints=[mkhan(s.file(s.S),'pA',new())+(200,)]); s.to(7); s.restores()
@case('m.vbal+D.w+Tr.bal')
def _(s): s.begin(); q=s.ask(s.S); e=s.press(s.h,q); s.send(q._replace(vbal=5,w=q.w-5,over=(('part0',e.pl.f.parts[0]),('ow0',e.pl.wits[0].ow[0]))),{0:e})
# upgrades: short epochs, then a long life and lag
def twice(s,later):
    a=rl(); b=rl(a,5,0,1,tuple(range(4,11))); c=rl(b,9,3,4,(4,5,6,7,8,16,23)); s.begin(a,b,c,*[rl(c,10,3,4,c.cuts)]*later); s.to(9+later)
    for _ in range(2): s.fire(s.ring(s.own[0],l=9),s.tip)
@case('B.idx')
def _(s): twice(s,0)
@case('B.later')
def _(s): twice(s,1)
@case('m.br')
def _(s): a=rl(); b=rl(a,4); s.begin(a,b); tp,cv=s.coin(clear(s.h,HAC)); q=s.ask(s.S,ins=[],tp=tp,cv=cv); s.press(s.h,q); s.to(4); q=q._replace(br=b.name); s.send(q,s.replies(s.plan(s.h,q),q,s.h,b,False))
@case('m.br+a.ty')
def _(s): a=rl(); b=rl(a,4); s.begin(a,b); q=s.ask(s.S); e=s.press(s.h,q); s.to(4); s.send(q._replace(br=b.name),{0:e})
@case('m.a+cm.al')
def _(s): s.begin(); q=s.ask(s.S); e=s.press(s.h,q); s.send(q._replace(th=(new(),),over=(('part0',e.pl.f.parts[0]),('ow0',e.pl.wits[0].ow[0]))),{0:e})
# the validator
@case('V1.n')
def _(s): s.begin(rl(room=40,cap=BIG)); s.anchor=lambda st: st.t; s.inflate(s.tip,12)
@case('V1.vbal')
def _(s): s.begin(); s.rich(); s.anchor=lambda st: st.t; s.inflate(s.tip,8)
@case('V1.fee+c3.w')
def _(s): s.begin(); s.rich(); p=s.ring(s.own[0]); g=p['G'][0]; p['fee']+=MOD; g['w']+=MOD; g['cap']+=MOD; s.fire(p,s.tip)
@case('mint.fmt')
def _(s): s.begin(); s.blk(mints=[(new(),new(),-100)],take=((s.ak,SUB+100),)); s.to(7)
@case('V10.room')
def _(s): s.begin(rl(room=6)); s.blk(join(s.make(s.ring(s.own[0],n=6),s.tip),s.held(s.ask(s.S)))); s.to(5); s.restores()
@case('V10.t')
def _(s): s.begin(rl(depth=3)); s.to(8); s.blk(s.held(s.ask(s.S))); s.to(10); s.restores()
@case('V7.lst')
def _(s):      # a slot whose kind names no approval proof checks none
    s.begin(); F=s.file(s.S); p=s.ring(s.notes(F,s.tip)[0].o,F); s.seat(p['G'][0],F,0,('s',HAC)); o=s.make(p,s.tip); c=joint(s.tip,o.forms)[o.tops[0][1:]]._replace(ra=None); x=s.kids(o)[0]
    s.blk(s.node(o,(clist(c),)+x[1:4]+(okcontent(c,x[6][0],None,False),)+x[5:]))
@case('V7.pi')
def _(s): s.begin(); o=s.make(s.ring(s.own[0],n=6),s.tip); o=s.node(o,*s.kids(o)); x=s.kids(o)[0]; s.blk(s.node(o,x[:1]+(9,)+x[2:]))
@case('V7.name')
def _(s):      # one header over two children, on two forks
    s.begin(); t=s.tip; nm=new()
    for _ in range(2): s.tip=t; o=s.make(s.ring(s.own[0]),t); x=s.kids(o)[0]; y=s.node(o,x[:2]+(nm,)+x[3:6]+((Body(0,0,0,0,0),),)); y.mat[('head',)+x[5][1:]]=head(x[6][0]); s.blk(y)
def play(seed): s=Aim(seed); s.why=''; A[OPT['case']](s); s.win|=events(s.tip); return s
