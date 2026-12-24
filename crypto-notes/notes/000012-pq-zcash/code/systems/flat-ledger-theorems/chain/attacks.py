# attacks.py: each attack with all rules, then with the named rule left out
from wallet import *
import random,sys
r=random.Random(9); R=r.randbytes
class Ac:
    def __init__(s): s.d=Device(R(32)); s.h=Host(*s.d.enrol())
class Net:      # twin for wallets, pruned node for verdicts
    def __init__(s,d=3): s.V=Full(); s.P=Pruned(d); s.A,s.T,s.W=Ac(),Ac(),Ac(); s.blk()
    def sub(s): return [q for q,c in s.V.ut.items() if c==(s.T.d.to,SUB)][-1:]
    def blk(s,*rs):
        B=block(s.P,rs,s.T.d.to); p=s.P.add(B)
        if type(p) is str: s.why=p; return False
        s.V=Full(s.V,B,p.un[-1][3]); return True
    def to(s,t):
        while s.V.t<t: assert s.blk()
    def gp(s,A,v=100,**k): return s.T.h.seal(s.T.h.request(dict(dict(ins=[],to=A.h.addr(1)+(v,b''),vbal=-SUB,tr=(s.sub(),[]),cap=9,lmax=999),**k),R(8)),s.T.d)
    def fm(s,A,P,l=None,fee=1,**k): return A.h.release(s.V,P,s.V.t if l is None else l,fee,k.pop('fr',None) or R(8),force=True,**k)
    def gift(s,k=1,A=None):
        for _ in range(k): assert s.blk(s.fm(s.T,s.gp(A or s.A)))
        return (A or s.A).h.scan(s.V)
    def pay(s,N,A=None,**k): A=A or s.A; return A.h.seal(A.h.request(dict(dict(ins=N,to=s.W.h.addr(1)+(5,b''),cap=3,lmax=999,keep=1),**k),R(8)),A.d)
    def go(s,N,l=None,**k): return s.blk(s.fm(s.A,s.pay(N),l,**k))
    def coin(s,A,v=50): N=s.gift(1,A)[-1:]; P=s.pay(N,A,vbal=v,tr=([],[(A.d.to,v)])); assert s.blk(s.fm(A,P)); return oid(P['m'],0)
    def dup(s): l=[x for y in s.V.path for x in y.lv]; m=[txid(parse(b)) for y in s.V.path[1:] for b in y.B['f']]; return len(set(l))<len(l) or len(set(m))<len(m)
def own(T,ed,x={},ts=1,cm=1):      # edit, then sign again with the attacker's own keys
    def m(f,W):
        W.update(vk=T.h.vk); ed(f,W); f['a']=name(ports(dict(e=0,p=0,idw=idw(f)),W,x)['B'])
        if cm: f['cm1']=cmf(W['ow'][1],x.get('a',f['a']),1,W['vo'][1]%LIM)
        W['sig']=sign(T.d.k,txid(f))
        if ts: f['ts']=[tsig(T.d.tk,txid(f)) for q in (f['tr'] or [[]])[0]]
    return m
up=lambda **k:lambda f,W:W.update(k); i0=lambda **k:lambda f,W:W['in'][0].update(k); fu=lambda **k:lambda f,W:f.update(k); pt=lambda g:lambda f,W:g
def twice(t1,l1,t2,l2,d=3,back=0,m1=None,m2=None):
    def a():
        s=Net(d); N=s.gift(); s.to(t1)
        if not s.go(N,l1,mut=m1): return False
        s.to(t2+back)
        for _ in range(back): s.P.undo()
        s.V=s.V.path[t2]; return s.go(N,l2,mut=m2 and m2(s,N[0]))
    return a
def near(s,o):      # the gap just below the filed name
    def m(f,W): F=s.V.file(0); W['in'][0]['rd'][0]=1,F.read(0,F.k.index(s.A.h.nf(o,0))-1)
    return m
def one(mut,fee=1,wait=0,k=1,**kw):      # a prover who holds the victim's plan edits it
    def a(): s=Net(); N=s.gift(k); P=s.pay(N[:1],**kw); s.to(s.V.t+wait); return s.blk(s.fm(s.A,P,fee=fee,mut=mut(s,N)))
    return a
mine=lambda ed:one(lambda s,N:own(s.A,ed))      # the owner cheats on its own note
def inblk(): s=Net(); N=s.gift(); return s.blk(s.fm(s.A,s.pay(N)),s.fm(s.A,s.pay(N)))
def inform(): s=Net(); N=s.gift(); return s.go(N*2)
def sort():
    s=Net(); N=s.gift(5)
    for o in N: s.go([o])
    s.to(40); return any(s.go([o]) for o in N)
def fake(): s=Net(); s.gift(); return s.go([dict(u=1,rcm=R(32),v=500,a=R(32),j=1)])
def thief(): s=Net(); N=s.gift(); x=dict(kd=s.A.h.kd); return s.blk(s.fm(s.A,s.pay(N),mut=own(s.T,up(ow=[R(64),R(64)]),x),x=x)) and not s.A.h.live(s.V,N[0])
def nosig(s,N):
    def m(f,W): vk=W['vk']; g=W['sig']; own(s.T,up(ow=[R(64),R(64)],vk=vk))(f,W); W['sig']=g
    return m
def burn(how):
    def a():
        s=Net(); o=s.gift()[0]; c=cw(s.A.h.cm(o)); k=kxf(s.A.h.ks(o)[1],o['rcm'],c); y=h('nf',k+PID,c,0); nf=[[name(y),name(R(64))],[]]
        m=dict(dm=i0(s=k),nf=fu(nf=nf),y=lambda f,W:(f.update(nf=[[name(y),name(h('dm',W['in'][1]['s']+PID))],[]]),lambda p:dict(p,y=[[y,p['y'][0][1]],p['y'][1]]))[1])[how]
        s.blk(s.fm(s.T,s.gp(s.T),mut=m,x=dict(c=c))); return not s.go([o])
    return a
def unread(k,j):      # can the reduction read the signature from the victim's note and the ports?
    def a():
        s=Net(); N=s.gift(2); o={}; g=lambda p:o.setdefault('p',dict(p,**{k:R(SL) if k=='ct' else [R(32) if i==j else v for i,v in enumerate(p['wr'])]})); P=s.pay(N)
        return s.blk(s.fm(s.A,P,mut=pt(g))) and esc(s.A.h,N[j],j,o['p'])!=P['sig']
    return a
esc=lambda H,o,j,p:X(p['ct'],stream(wrf(p['wr'][j],kxf(H.ks(o)[1],o['rcm'],cw(H.cm(o))),H.ks(o)[0],p['nu'],j+1)))
def swap(): s=Net(); N=s.gift(2); P=s.pay(N[:1]); P['q']=dict(P['q'],**{'in':[N[1],None]}); return s.blk(s.fm(s.A,P))
def keepB(s,N):
    def m(f,W): B=ports(dict(e=0,p=0,idw=idw(f)),W)['B']; W['ow'][0]=R(64); return lambda p:dict(p,B=B)
    return m
def noid(): s=Net(); P=s.gp(s.A); s.blk(s.fm(s.T,P)); s.blk(s.fm(s.T,P,mut=own(s.T,lambda f,W:(f.update(tr=(s.sub(),[])),[i.update(s=R(32)) for i in W['in']])))); return s.dup()
def noj(): s=Net(); s.blk(s.fm(s.T,s.gp(s.A,499),fee=2,mut=own(s.T,lambda f,W:W.update(ow=W['ow'][1:]*2)))); return s.dup()
def noa():      # a twin in a later era under the first maker's a: the approval runs twice
    s=Net(); rc=R(32); P=s.gp(s.A,rcm=rc); s.blk(s.fm(s.T,P)); Q=s.pay(s.A.h.scan(s.V)); s.blk(s.fm(s.A,Q)); s.to(40); x=dict(a=P['f']['a']); g=s.fm(s.T,s.gp(s.A,rcm=rc),mut=own(s.T,up(),x),x=x)
    if not on('a'): AX[parse(g[0])['a']]=x['a']
    s.blk(g); return s.blk(s.fm(s.A,Q,last=True))
def zero(): s=Net(); P=s.pay([],to=None,cap=0); s.blk(s.fm(s.A,P,fee=0)); s.to(40); return s.blk(s.fm(s.A,P,fee=0))
def once(): s=Net(); P=s.pay([],vbal=-50,tr=([s.coin(s.A)],[])); s.blk(s.fm(s.A,P)); s.to(40); return s.blk(s.fm(s.A,P))
def tsg(): s=Net(); return s.blk(s.fm(s.T,s.pay([],s.T,vbal=-50,tr=([s.coin(s.A)],[]))))
def trbal(): s=Net(); return s.blk(s.fm(s.T,s.pay([],s.T,vbal=-50)))
def deposit():      # the prover re-makes a deposit with another change
    s=Net(); P=s.pay([],vbal=-50,tr=([s.coin(s.A)],[])); x=dict(a=P['f']['a']); return s.blk(s.fm(s.A,P,mut=own(s.T,lambda f,W:W.update(ow=[R(64),W['ow'][1]]),x,ts=0,cm=0),x=x))
def bind(): s=Net(); g=s.fm(s.A,s.pay(s.gift())); s.to(3); return s.blk((ser(dict(parse(g[0]),l=3)),)+g[1:])
def flood():
    CAP[0],RM[0]=4,2; s=Net(); N=s.gift(3); P=s.gp(s.T,3,vbal=-100,tr=(s.sub(),[(s.T.d.to,20)]*45)); assert s.blk(s.fm(s.T,P)); l=[s.pay([],s.T,vbal=-20,tr=([oid(P['m'],i)],[])) for i in range(45)]
    if not s.blk(*[s.fm(s.T,p) for p in l]):
        while s.V.t<E: assert s.blk(s.fm(s.T,l.pop()))
    s.to(40); w=not all([s.go([o]) for o in N]); CAP[0],RM[0]=DF,ROOM; return w
def link(): s=Net(); N=s.gift(); a,b={},{}; s.fm(s.A,s.pay(N),out=a); s.to(20); s.fm(s.A,s.pay(N),out=b); return a['po']['y'][1][0]==b['po']['y'][0][0]
def bump(): s=Net(); P=s.pay(s.gift()); return parse(s.fm(s.A,P)[0])['nf']!=parse(s.fm(s.A,P,fee=2)[0])['nf']
def race(): s=Net(); P=s.pay(s.gift()); g=s.fm(s.A,P); s.blk(s.fm(s.T,s.gp(s.T),mut=i0(s=G('s',s.A.h.hk,b'',P['m'],2,0,b'')))); return not s.blk(g)
def redraw(): s=Net(); P=s.pay(s.gift()); o={}; g=s.fm(s.A,P,out=o); assert s.blk(s.fm(s.T,s.gp(s.T),mut=i0(s=o['W']['in'][1]['s']))) and not s.blk(g); return not s.blk(s.fm(s.A,P))
def eta(): H=Ac().h; k=R(1088); return H.rcm0(k+R(80))==H.rcm0(k+R(80))
def dev(ed,who):      # a hostile host edits the request; does the owner's Scan miss value?
    def a():
        s=Net(); N=s.gift(); q=s.A.h.request(dict(ins=N,to=s.W.h.addr(1)+(5,b''),cap=3,lmax=99),R(8)); ed(q); P=s.A.h.seal(q,s.A.d)
        return P and s.blk(s.fm(s.A,P)) and not getattr(s,who).h.bal(s.V)
    return a
def moved():      # the input is mined again at another place and era: same names, one approval, one run
    s=Net(); P=s.pay([],s.T,to=s.A.h.addr(1)+(40,b''),vbal=-50,tr=([s.coin(s.T)],[])); s.to(15); s.blk(s.fm(s.T,P)); Q=s.pay(s.A.h.scan(s.V)); a=parse(s.fm(s.A,Q)[0])['nf']; s.P.undo(); s.V=s.V.path[15]; s.to(16)
    s.blk(s.fm(s.T,s.gp(s.W)),s.fm(s.T,P)); g=s.fm(s.A,Q); return parse(g[0])['nf']==a and s.A.h.scan(s.V)[0]['b']==1 and s.blk(g) and not s.blk(s.fm(s.A,Q)) and len(s.A.d.log)==1
def copyout():      # a prover copies ow, v and the entry: a gift, another leaf; both spend
    s=Net(); P=s.pay(s.gift()); s.blk(s.fm(s.T,s.gp(s.W,5),mut=own(s.T,lambda f,W:(f.update(memo=P['f']['memo']),W.update(ow=[W['ow'][0],P['ow'][1]]))))); s.blk(s.fm(s.A,P)); N=s.W.h.bal(s.V); return len(N)==2 and not s.dup() and s.blk(s.fm(s.W,s.pay(N,s.W)))
def readsig(): s=Net(); N=s.gift(2); o={}; P=s.pay(N); s.fm(s.A,P,out=o); return all(esc(s.A.h,N[j],j,o['po'])==P['sig'] for j in(0,1))
def same(): s=Net(); P=s.pay(s.gift()); return s.fm(s.A,P,fr=b'a')==s.fm(s.A,P,fr=b'a')!=s.fm(s.A,P,fr=b'b')
def fblk(s,**k):      # a block with edited fields; the header follows unless it is the edit
    B=dict(block(s.P,(),s.T.d.to),**k); B['h']=k.get('h') or head(B); a,p=s.V.add(B),s.P.add(B); assert (type(a) is str)==(type(p) is str)
    if type(p) is not str: s.V=a; return True
def oldhead():      # a block names itself as an old one, the subsidy returns, one approval runs twice
    s=Net(); s.blk(); H=s.V.path[1].hd; P=s.gp(s.A,tr=([oid(H,256)],[])); assert s.blk(s.fm(s.T,P)); Q=s.pay(s.A.h.scan(s.V)); assert s.blk(s.fm(s.A,Q)); s.to(40)
    return fblk(s,h=H) and fblk(s) and s.blk(s.fm(s.T,P)) and s.blk(s.fm(s.A,Q,last=True))
def lens(ed,bad):      # approved with a field of another length
    def a():
        s=Net(); q=s.A.h.request(dict(ins=s.gift(),to=s.W.h.addr(1)+(5,b''),cap=3,lmax=999,keep=1),R(8)); ed(q,s); P=s.A.h.seal(q,s.A.d)
        if not P: return False
        try: g=s.A.h.release(s.V,P,s.V.t,1,R(8))
        except AssertionError: g=None
        return bad(s,q,g)
    return a
lost=lambda s,q,g:g and s.blk(g) and not s.W.h.bal(s.V)
def filler():      # can our fillers be told from entries to payees? Counts 10-bit words with four preimages, the known bias of ML-KEM's compression that the Kemeleon encoding removes (Guenther, Stebila and Veitch, ePrint 2024/1086, Section 2.4)
    import collections; c=collections.Counter((x*2048+3329)//6658%1024 for x in range(3329)); s=Net(); N=s.gift(); H=s.A.h
    def sc(to): v=num(H.make(H.request(dict(ins=N,to=to,cap=3,lmax=999),R(8)))[0]['memo'][:960]); return sum(c[v>>10*i&1023]==4 for i in range(768))>214
    a,b=(sum(sc(t) for _ in range(500)) for t in(s.W.h.addr(1)+(5,b''),None)); print('  called payee, of 500:',a,b); return abs(a-b)>60
def heavy(): s=Net(); g=s.fm(s.T,s.gp(s.A,tr=(s.sub(),[(s.T.d.to,0)]*150))); WT[0]=4096; w=s.blk(g); WT[0]=1<<24; return w
def nokey(): s=Net(); P=s.pay(s.gift(1,s.T),s.T,vbal=50,tr=([],[(R(32),50)])); assert s.blk(s.fm(s.T,P)); Q=s.pay([],s.T,vbal=-50,tr=([oid(P['m'],0)],[])); Q['f']['ts']=[tsig(b'',Q['m'])]; return s.blk(s.fm(s.T,Q))
def longf():      # a form that relays admit above the 8,000 B that the block proof's validator reads
    s=Net(); o=set(OFF); OFF.add('fcap'); g=s.fm(s.T,s.gp(s.A,tr=(s.sub(),[(s.T.d.to,0)]*255))); OFF.intersection_update(o); return admit(s.V,[g])
tr=lambda f:'wins' if f() else 'IDLE'
T=E+LAG+LA-2; c=lambda m:lambda s,N:m
VAL=[('same era','test0',twice(3,3,5,5)),('both over the seam','test1',twice(17,15,18,17)),('filed under the old date','file',twice(17,15,19,19)),('p late','plate',twice(16,13,19,19)),("prover's p",'pown',twice(17,15,19,19,m1=fu(p=0))),
 ('dead anchor','life',twice(3,3,40,5)),('early drop','hold',twice(3,3,T,17,0)),('early drop, undo 3','hold',twice(3,3,T,17,3,3)),('one block','inblk',inblk),('one form','inblk',inform),('byte order','sort',sort),
 ('zero-fee replay','fee0',zero),('coin twice','once',once),('foreign coin','tsig',tsg),('no coin','trbal',trbal),('payout moved','mtr',one(lambda s,N:fu(tr=([],[(s.T.d.to,9)])),vbal=9,tr=([],[(b'w'*32,9)]))),
 ('memo swap','mmemo',one(c(fu(memo=bytes(EL+7))))),('branch','branch',mine(fu(br=2))),('expired','exp',one(c(None),wait=3,exp=3)),('flood','room',flood),('bump shows dummy','sdet',bump),('dummy race','sth',race),('dummy filed','redraw',redraw),('constant KEM part','eta',eta),
 ('junk entry','dentry',dev(lambda q:q['out'].update(en=R(EL)),'W')),('change moved','dchg',dev(lambda q:q.update(ow0=R(64)),'A')),('valued filler','dfill',dev(lambda q:q.update(out=dict(ow=R(64),en=R(EL),v=5)),'W')),
 ('long form','fcap',longf),('old head','hdr',oldhead),('long miner field','hto',lambda:fblk(Net(),to=b'x'*100000)),('false roots in head','hrt',lambda:fblk(Net(),rt=R(32))),('weight','wt',heavy),('coin of no key','town',nokey),('filler shows','fill',filler),
 ('rcm 33 B','dlen',lens(lambda q,s:q['out'].update(rcm=R(32)+b'\1',text=bytes(23)),lost)),('rcm 31 B','dlen',lens(lambda q,s:q['out'].update(rcm=R(31),text=b'x'*25),lost)),('th 33 B','dlen',lens(lambda q,s:q.update(th=R(32)+b'\1'),lambda s,q,g:not g)),
 ('owners 40, 24 B','dlen',lens(lambda q,s:q.update(vbal=50,w=q['w']-50,tr=([],[(s.T.d.to+le(40),1),(R(24),10)])),lambda s,q,g:g and s.blk(g) and parse(g[0])['tr']!=q['tr']))]
REL=[('first read','first',twice(3,3,40,40)),('last read','last',twice(20,20,40,40)),('idle read','root',twice(3,3,40,40)),('gap','gap',twice(3,3,40,40,m2=near)),('free birth','leafb',twice(3,3,40,40,m2=c(i0(b=2)))),('no leaf','path',fake),
 ('mint','bal',mine(up(vo=[94,900]))),('wrap','int',mine(up(w=101,vo=[100,LIM-1]))),('valued dummy','v0',mine(lambda f,W:(W['in'][1].update(v=7),W.update(vo=[94,12])))),('long value','vin',mine(lambda f,W:(W['in'][0].update(v=LIM+100),W.update(w=101,vo=[100,LIM-1])))),
 ('change above w - fee','chg',one(c(up(vo=[500,5])))),('free cm0','cm0',one(c(fu(cm0=R(OM))))),('free cm1','cm1',one(lambda s,N:own(s.A,fu(cm1=R(OM)),cm=0))),('fee over cap','cap',one(c(None),fee=9)),('cap raised','Bcap',one(c(up(cap=9)),fee=9)),
 ('late','lmax',one(c(None),wait=9,lmax=4)),('lmax raised','Blmax',one(c(up(lmax=99)),wait=9,lmax=4)),('change stolen','Bow',one(c(lambda f,W:W.update(ow=[R(64),W['ow'][1]])))),('same, Tie','ta',one(c(lambda f,W:W.update(ow=[R(64),W['ow'][1]])))),('same, port','B',one(keepB)),
 ('input swap','Bc',swap),('foreign key','kd',thief),('old signature','sig',one(nosig)),('burn by dummy','dmtag',burn('dm')),('burn by name','tnf',burn('nf')),('burn by port','y',burn('y')),('wrap 1','wr1',unread('wr',0)),('wrap 2','wr2',unread('wr',1)),('escrow','ct',unread('ct',0)),
 ('twin, two coins','id',noid),('twin, one form','j',noj),('twin, old a','a',noa),('deposit','ma',deposit),('deposit','a',deposit),('deposit','ma a',deposit),('stub moved','bind',bind),('next word shown','y1',link)]
FM=dict(first='read root',last='read root',root='read root',gap='name < hi',leafb='root gate',path='root gate',bal='balance',int='balance',vin='balance',v0='dummy v',chg='change value',cm0='out cm',cm1='out cm',a='out cm',cap='fee <= cap',lmax='l <= lmax',B='port B',sig='sig root',y='port y0',wr1='wrap gate in',wr2='wrap gate in')
def ctl(rule,f):      # real proofs: the family of rows left out in prover and Check
    if rule not in FM or not os.environ.get('FAMS'): return '-'
    PF.L.pay_del(open(os.environ['FAMS']).read().split('\n').index(FM[rule])); OFF.intersection_update('a'); w=f(); PF.L.pay_del(-1); return ('wins' if w else 'IDLE')+' without '+FM[rule]
real=type(PF) is not Ideal; k,n=(int(sys.argv[1]),int(sys.argv[2])) if sys.argv[2:] else (0,1)
for f in (moved,copyout,readsig,same)[k::n]: print('valid trace',f.__name__,bool(f()),flush=True)
for i,(nm,rule,f) in list(enumerate(VAL+REL))[k::n]:
    if real and rule=='room': continue
    OFF.clear(); Ideal.db.clear(); a=bool(f())
    for z,(stm,po,wit,x) in enumerate(Ideal.db.values() if os.environ.get('DUMP') else ()):
        u=ustm(stm); bad=rel(u,uwit(wit),uport(po))+tie(u,uport(po))
        for e,d in dict(stm=stm,wit=wit,po=po).items() if bad else (): open('%s/%02d_%d_%s.%s'%(os.environ['DUMP'],i,z,'+'.join(sorted(set(bad))),e),'wb').write(d)
    OFF.update(rule.split()); b=ctl(rule,f) if real and i>=len(VAL) else tr(f); print('%-26s %-7s on: %s | out: %s'%(nm,rule,'WINS' if a else 'refused',b),flush=True)
