# Requests for the tests: honest ones of every kind, one bad request for each check, and random damage. Keys are those of signer_toy.c.
import copy; from wallet import *; from Crypto.Hash import KMAC256
class Seed:
  """What a device derives, for the toy signer; lane_key(sk_seed, pk_seed) is the transparent key generation."""
  def __init__(s,seed,lane_key=lambda a,b:b+a): s.seed,s.core,s.gen=seed,T(303,seed),lane_key
  def pair(s,shared,label):
    sk=H(208,s.core,shared,label); ask=KMAC256.new(key=T(307,s.seed),data=n(0,8)+CHAINID+n(shared,8)+n(ALG,8)+W(label),mac_len=64,custom=b'pq eo').digest()
    return blake3(H(31,sk,5,ALG)).digest(),H(201,ask)
  def lane(s,label,less): lab=L(88,label,*less); return s.gen(L(84,s.seed,lab,1,0)[:16],L(84,s.seed,lab,1,2)[:16])
  def card(s,single,label,t,members,place,rt,vr,key,lz):
    view=H(31,H(208,s.core,0,label),4,0) if single else vr; avk=H(192,limbs(t,ALG,4),rt,H(210,view)); tag=H(208,H(208,s.core,3),3,single,avk,label,members,place,key,lz)
    a=Account(bytes([single])+W(label)+n(t,8)+n(members,2)+n(place,2)+rt+vr+key+W(lz)+tag,avk,view); a.single,a.t=single,t; return a
  def single(s,i,**k):
    key,tk=s.pair(0,i); f=dict(single=1,label=i,t=1,members=1,place=0,rt=root(193,4,[H(194,key,tk)]),vr=Z,key=key,lz=ALG); f.update(k)
    a=s.card(**f); a.own=Terms(1,1,0,0,[s.lane(f['label'],[1,1,0,0,1])]); a.terms=None; return a
class Roster:
  def __init__(s,seeds,label,t,less=None):
    m=sorted(seeds,key=lambda x:I(x.pair(1,label)[0])); s.seeds,s.label,s.t=m,label,t; s.pairs=[x.pair(1,label) for x in m]
    s.terms=Terms(*less,[x.lane(label,list(less)+[len(m)]) for x in m]) if less else None; s.seal()
  def seal(s,lz=None): s.lz=lz or (s.terms.lz if s.terms else Z); s.parts=[H(208,x.core,2,s.label,s.lz,s.t,*[H(194,*p) for p in s.pairs]) for x in s.seeds]; return s
  def wire(s): return s.label+s.lz+n(s.t,8)+bytes([len(s.pairs)])+b''.join(a+b for a,b in s.pairs)+bytes([len(s.parts)])+b''.join(s.parts)
  def account(s,me,**k):
    i=s.seeds.index(me); f=dict(single=0,label=s.label,t=s.t,members=len(s.pairs),place=i,rt=root(193,4,[H(194,*p) for p in s.pairs]),vr=H(209,s.label,s.lz,*s.parts),key=s.pairs[i][0],lz=s.lz); f.update(k)
    a=me.card(**f); a.own=a.terms=s.terms; return a
class Maker:
  def __init__(s,k,lane_key=lambda a,b:b+a,proof=False):
    s.proof=proof; s.R=R=random.Random(k); s.seeds=[Seed(R.randbytes(32),lane_key) for _ in range(17)]; s.me=s.seeds[0]; s.others=[stranger(R).address(idx(R.randbytes(32))) for _ in range(20)]
  def w(s): return s.R.randbytes(32)
  def roster(s,m=None,t=None,less=0):
    R=s.R; m=m or R.choice([2,2,3,3,5,16]); t=t or R.randint(2,m)
    if less==0: less=R.choice([None,(1,t,0,0),(1,t,0,0)]+[(1,t,t-1,500)]*(t>2))
    return Roster(s.seeds[:m],b'\1'+R.randbytes(31),t,less)
  def account(s): return s.me.single(s.R.randrange(8)) if s.R.random()<.6 else s.roster().account(s.me)
  def text(s): R=s.R; return R.choice([b'',b'rent',bytes([12,92,65,0,200]),R.randbytes(64),b'x'*64])
  def section(s,a,vbal=0,sign=None,free=False,kept=None):
    R=s.R; outs=[[0,R.randint(1,900),R.getrandbits(96),s.w()] for _ in range(R.randint(0,3))]
    for _ in range(R.choice([0,0,1,2]) if kept is None else kept):
      d=R.getrandbits(96); outs.append([0,R.randint(1,900),d,(a.own or Terms(0,0,1,0,[])).address(a.vr,d)])
    for _ in range(R.choice([0,0,1])): d=R.getrandbits(96); outs.append([1,R.randint(1,900),d,R.choice([a.kappa(d+2**96),s.w()])])
    if R.random()<.05: outs.append([2,5,1,s.w()])
    R.shuffle(outs); need=sum(o[1] for o in outs)-vbal; k=R.randint(1,3) if free or need>0 or R.random()<.5 else 0
    sign=(k and a.own and R.random()<.7) if sign is None else sign
    return Section(max(need,0)+R.choice([0,0,7]),R.randint(1,9999),[s.w() for _ in range(k)],outs,R.choice([b'',b'',s.text(),R.randbytes(R.randint(1,100))]),a.terms,[R.randint(0,bool(a.own and a.own.th2))] if sign else [],R.randbytes(16))
  def plan(s,a=None,ins=None,pay=None,own=None,lane=None,big=False,**k):
    R=s.R; a=a or s.account(); lane=R.random()<.3 if lane is None else lane; v=lambda:R.choice([0,1,R.getrandbits(20),R.getrandbits(50)]+[R.getrandbits(61)]*big)
    ys=[Payee(x,v(),s.text(),s.w()) for x in R.choices(s.others,k=R.choice([0,1,1,1,2,3]) if pay is None else pay)]
    ys+=[Payee(a.own_address(s.w()),v(),b'',s.w(),1) for _ in range(R.choice([0,0,0,1,2]) if own is None else own)]
    change,w=v(),v(); cap=R.choice([w,w//2,min(w,9)]); i=R.choice([1,2,2,3,6]) if ins is None else ins; out=sum(y.v for y in ys)+change+w
    vbal=(R.choice([0,300,-min(out,500)]) if i else -out) if lane else 0; cuts=[0]+sorted(R.randint(0,out+vbal) for _ in range(i-1))+[out+vbal]
    f=dict(vbal=vbal,section=s.section(a,vbal) if lane else None,groups=max(R.choice([0,0,0,2]),-(-a.t//16)),aux=R.choice([b'',b'aux']),**R.choice([dict(till=R.randint(1,2**32-1)),dict(last=R.getrandbits(24)),dict(till=5,last=6)]))
    if not i and R.random()<.8: f['temp']=s.w()
    if s.proof: f.update(aux=b'',proof=n(R.choice([7]*19+[8]))+s.w()+s.w())
    f.update(k); return Plan(a,R,[coin(a,R,cuts[j+1]-cuts[j]) for j in range(i)],ys,change,w,cap,**f)
  def honest(s,kind):
    R=s.R; a=s.account()
    if kind==0: return (s.plan(ins=0,lane=True) if R.random()<.1 else s.plan(big=R.random()<.1)).close().request()
    if kind==1: return ask(1,a.card,s.section(a,free=True).wire())
    if kind==2: return ask(2,a.card,n(idx(s.w()),16))
    if kind==3: return ask(3,a.card,n(R.getrandbits(96)+2**96,16))
    if kind==4: return ask(4,a.card,opt(a.terms),n(R.getrandbits(96),16))
    if kind==5: return ask(5,a.card)
    if kind==6: l=R.choice([[],[1,2,0,0,3],[1,3,2,9,4],[s.w()]]); return ask(6,b'\1'+R.randbytes(31),bytes([len(l)]),*map(W,l))
    if kind==8: return ask_single(R.randrange(8))
    r=s.roster(); return ask(7,r.wire()) if kind==7 else ask(9,r.wire(),opt(r.terms))
  def damaged(s,q):
    R=s.R; q=bytearray(q); t=R.random()
    if t<.75:
      for _ in range(R.choice([1,1,1,2])): i=R.randrange(len(q)) if R.random()<.7 else R.randrange(min(len(q),260)); q[i]=R.choice([q[i]^1<<R.randrange(8),0,1,255,(q[i]+1)%256])
    elif t<.85: del q[R.randrange(len(q)):]
    elif t<.9: q+=R.randbytes(R.randint(1,40))
    else: i=R.randrange(len(q)); del q[i:i+R.choice([1,32])]
    return bytes(q)
  def bad(s):
    """[(name, refusal code, request)]: each breaks one check and is otherwise honest. Code 0: an odd request that passes."""
    R,me,o=s.R,s.me,[]; one=lambda **k:me.single(2,**k)
    def P(name,code,before=None,after=None,raw=lambda q,p:q,**k):
      k=dict(dict(a=one(),ins=2,pay=1,own=0,lane=False,groups=0,till=9,last=M64),**k); p=s.plan(**k); before and before(p); p.close(); after and after(p); o.append((name,code,raw(p.request(),p)))
    act=lambda p,f:next(a for g in p.groups for a in g.acts if f(a)); spend=lambda p:act(p,lambda a:a[0]==1); paid=lambda p:act(p,lambda a:id(a[1]) in p.paid); void=lambda p:act(p,lambda a:a[1].pk==Z)
    S=setattr; flip=lambda b,i=0:b[:i]+bytes([b[i]^1])+b[i+1:]
    def memo(i,k=0): return lambda p:p.memo.__setitem__(i,flip(p.memo[i],k))
    def addr(f):
      def g(p):
        y=p.payees[0]; a=copy.copy(y.a); f(a); y.a=Address(a.j,a.pk,a.tau,a.ek); x=paid(p); m=y.note(x[1].psi); x[1].pk,x[1].rcm=m.pk,m.rcm
      return g
    P('honest',0); P('branch',121,lambda p:S(p,'branch',2)); P('no group',111,after=lambda p:S(p,'groups',[])); P('three blinding words',111,lambda p:p.groups[0].betas.pop())
    P('descriptor',112,after=lambda p:S(p.groups[0],'sigma',p.groups[0].sigma^1),groups=2); P('range in the descriptor',112,after=lambda p:p.cells.__setitem__(0,p.groups[0].cell(p.acct.avk,0,3)),groups=2)
    P('spend under a host key',113,temp=s.w()); P('no end',77,till=0); r=s.roster(16,16,None); P('16 of 16',0,a=r.account(me)); P('threshold 17',78,a=r.account(me,t=17),groups=2)
    P('range from 1',80,lambda p:S(p,'lo',1)); P('half of the groups',80,after=lambda p:p.groups.pop(),groups=2)
    P('net value',114,lambda p:S(spend(p)[1],'v',spend(p)[1].v+1)); P('net value modulo 2^64',114,lambda p:[S(a[1],'v',a[1].v+2**63) for a in p.groups[0].acts if a[0]])
    P('an action not shown',75,lambda p:p.groups[0].acts.remove(void(p)),ins=1); P('no fee note',75,lambda p:S(p.groups[-1],'fee',None))
    P('n below 4c',86,lambda p:(S(p,'n',3),p.groups[0].acts.remove(void(p))),ins=1); P('long memo',86,after=lambda p:p.memo.append(Z)); P('short memo',86,after=lambda p:p.memo.pop())
    P('virtual action',115,lambda p:void(p).__setitem__(0,2),ins=1); P('memo version',115,after=memo(0))
    P('change record, rcm',92,after=memo(1)); P('change record, w',92,after=memo(2)); P('fee note to a stranger',92,lambda p:p.groups[0].fee.__setitem__(0,s.w()))
    P('change to a stranger',89,lambda p:S(act(p,lambda a:a[1].pk==p.acct.pk(p.j))[1],'pk',s.w())); P('void with value',89,lambda p:(S(void(p)[1],'v',1),S(spend(p)[1],'v',spend(p)[1].v+1)),ins=1)
    P('void with a key',89,lambda p:S(void(p)[1],'pk',s.w()),ins=1); P('payee missing',89,after=lambda p:p.payees.pop()); P('other text',89,after=lambda p:S(p.payees[0],'text',flip(p.payees[0].text)))
    P('inner index, not own',87,addr(lambda a:S(a,'j',a.j+2**127))); P('public index, own',87,lambda p:S(p.payees[0],'own',1)); P('index of another version',120,addr(lambda a:S(a,'j',a.j+2**120)))
    P('first word of the address',120,after=lambda p:S(p.payees[0].a,'string',lambda a=copy.copy(p.payees[0].a):flip(Address.string(a),20)),before=addr(lambda a:0))
    P('KEM key out of range',88,addr(lambda a:S(a,'ek',b'\1\x0d'+a.ek[2:])))
    for i in range(8): P('entry word %d'%i,90,after=memo(3+i,31))
    P('ciphertext',90,after=memo(59,31)); P('own payee with a foreign key',91,addr(lambda a:S(a,'pk',s.w())),pay=0,own=1)
    def five(p):
      for y in p.payees: x=act(p,lambda a:p.paid.get(id(a[1])) is y)[1]; d=1-x.v; y.v=1; m=y.note(x.psi); x.v,x.rcm=1,m.rcm; spend(p)[1].v+=d
      f=p.groups[-1].fee; spend(p)[1].v+=5; f[2]+=5
    P('five notes return',81,five,pay=0,own=4,ins=1); P('five actions in a group',0,lambda p:p.groups[0].acts.append([0,Note(Z,s.w(),s.w(),0),s.w()]))
    P('fee note below its cap',0,lambda p:p.groups[0].fee.__setitem__(3,p.groups[0].fee[2]+1)); P('fee note in the first group',0,lambda p:S(p.groups[0],'fee',[s.w(),s.w(),5,5]),groups=2)
    P('17 payees listed',122,after=lambda p:S(p,'payees',p.payees*17)); P('16 payees listed',0,after=lambda p:S(p,'payees',p.payees*16)); P('14 payees',0,pay=14,ins=1); P('15 payees, too long',120,pay=15,ins=1); P('tag',69,lambda p:S(p.acct,'card',flip(p.acct.card,200))); P('key',72,a=one(key=s.w())); P('root',72,a=one(rt=s.w()))
    P('algorithm, single',84,a=one(lz=2)); P('threshold 1, shared',84,a=r.account(me,t=1)); P('256 members',84,a=one(members=256)); P('seat 256',84,a=one(place=256)); P('account 8',103,a=me.single(8))
    P('digest with no section',73,lambda p:S(p,'lane',s.w())); P('id with no section',73,lambda p:S(p,'id',s.w())); P('value with no section',73,lambda p:(S(p,'vbal',1),S(spend(p)[1],'v',spend(p)[1].v+1)))
    a=one(); sec=lambda **k:s.section(a,**dict(dict(free=True,kept=0),**k))
    P('other section',73,after=lambda p:S(p.section,'exp',p.section.exp+1),section=sec(),vbal=0); P('other id',73,lambda p:S(p,'id',s.w()),section=sec(),vbal=0)
    x=sec(); x.ids.append(Z); P('id 0',73,section=x,vbal=0); x=sec(); x.outs.append([0,x.vin+1,0,s.w()]); P('unfunded, bundle',126,section=x,vbal=0)
    put=lambda q,i,b,k=None:q[:i]+b+q[i+(len(b) if k is None else k):]   # the flags of a bundle are at byte 212
    P('owed 2',120,lambda p:S(p.groups[0],'owed',2)); P('expiry 0 sent',120,raw=lambda q,p:put(q,225,bytes(4)),last=7); P('id 0 sent',120,raw=lambda q,p:put(put(q,212,b'\3'),229,Z,0)); P('digest 0 sent',120,raw=lambda q,p:put(put(q,212,b'\5'),229,Z,0))
    P('129 outputs',122,lambda p:p.groups[0].acts.extend([0,Note(Z,Z,Z,0),Z] for _ in range(127))); P('section flag 2',120,raw=lambda q,p:put(q,q.rfind(p.section.wire())-1,b'\2'),section=sec(),vbal=0)
    x=sec(); x.outs=[[1,0,0,Z]]*129; o.append(('129 payouts',122,ask(1,a.card,x.wire()))); x=sec(); x.terms=a.own; q=x.wire(); o.append(('terms flag 2',120,ask(1,a.card,put(q,q.find(a.own.wire())-1,b'\2')))); o.append(('terms flag 2, address',120,ask(4,a.card,b'\2',a.own.wire(),n(1,16))))
    def X(name,code,f=None,a=a,**k): x=s.section(a,**dict(dict(free=True,kept=0),**k)); f and f(x); o.append((name,code,ask(1,a.card,x.wire())))
    X('section',0); X('no expiry',125,lambda x:S(x,'exp',0)); X('unfunded',126,lambda x:x.outs.append([1,x.vin+1,0,s.w()])); X('three kept',81,kept=3); X('two policies',128,lambda x:S(x,'ks',[0,0]))
    X('policy 1 of 1',128,lambda x:S(x,'ks',[1])); X('memo',129,lambda x:S(x,'mw',s.w())); X('seat 1 of a single account',0,a=one(place=1),sign=True)
    r2=s.roster(3,3,(1,3,2,50)); b=r2.account(me); X('later policy',0,lambda x:S(x,'ks',[1]),a=b); X('no terms',127,lambda x:S(x,'terms',None),a=b); X('other terms',127,lambda x:S(x,'terms',Terms(1,3,2,51,r2.terms.keys)),a=b)
    X('other seat',127,a=r2.account(me,place=(r2.seeds.index(me)+1)%3)); r0=s.roster(2,2,None); X('no terms, signs',127,a=r0.account(me),sign=True); X('no terms, keeps',127,a=r0.account(me),kept=1); X('no terms, reads',0,a=r0.account(me))
    P('own output beside a later policy',0,a=b,section=s.section(b,free=True,kept=2),vbal=0)
    o+=[('inner address',93,ask(2,a.card,n(idx(s.w(),1),16))),('address of version 4',93,ask(2,a.card,n(idx(s.w(),0,4),16))),('mint of kind 2',100,ask(3,a.card,n(2**97,16))),('long index',120,ask(4,a.card,b'\0',n(2**96,16))),
      ('view, tag',69,ask(5,flip(a.card,180))),('pair, label',84,ask(6,s.w()[:0]+b'\2'+bytes(31),b'\0')),('pair, one key',127,ask(6,b'\1'+bytes(31),b'\1',n(1))),('single 8',103,ask_single(8)),('kind 10',120,ask(10,a.card)),('branch 2',121,b'\5'+n(2,4)+a.card)]
    def J(name,code,f=None,kind=9,seal=True,**k):
      r=s.roster(**dict(dict(m=3,t=2,less=(1,2,0,0)),**k)); f and f(r); seal and r.seal(); o.append((name,code,ask(kind,r.wire(),opt(r.terms)*(kind==9))))
    J('join',0); J('part, threshold 1',83,kind=7,t=1); J('part, not a member',130,lambda r:r.pairs.__setitem__(r.seeds.index(me),(s.w(),s.w())),kind=7); J('threshold 1',83,t=1); J('4 of 3',65,t=4,less=None); J('17 members',65,m=17,less=None)
    J('part missing',65,lambda r:r.parts.pop(),seal=False); J('keys fall',66,lambda r:(r.pairs.reverse(),r.seeds.reverse()),less=None); J('token key twice',66,lambda r:[r.pairs.__setitem__(i,(r.pairs[i][0],Z)) for i in range(3) if r.seeds[i] is not me])
    J('not a member',68,lambda r:r.pairs.__setitem__(r.seeds.index(me),(r.pairs[r.seeds.index(me)][0],Z))); J('other part',68,lambda r:r.parts.__setitem__(r.seeds.index(me),s.w()),seal=False); J('label',84,lambda r:S(r,'label',n(2)))
    J('terms missing',74,lambda r:S(r,'terms',None),seal=False); J('terms of another threshold',74,less=(1,3,0,0)); J('later threshold 1',74,less=(1,2,1,5)); J('version 2',74,less=(2,2,0,0)); J('height without threshold',74,less=(1,2,0,5))
    J('height 2^32',74,t=3,less=(1,3,2,2**32)); J('later threshold not lower',74,less=(1,2,2,5)); J('key twice',74,lambda r:[r.terms.keys.__setitem__(i,Z) for i in range(3) if r.seeds[i] is not me])
    J('own key missing',74,lambda r:r.terms.keys.__setitem__(r.seeds.index(me),s.w())); J('digest',74,lambda r:r.seal(s.w()),seal=False); J('two keys for three',74,lambda r:r.terms.keys.pop())
    return o
