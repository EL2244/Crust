# pool_cases.py: cases on pool.py, with their rules on and, where a rule is named, off as control. Unless REAL holds s, seals are stubs with a cap on items and a length that grows with the list. ONLY=cases.
import os,sys; sys.path.insert(1,os.path.dirname(os.path.abspath(__file__))+'/../../systems/logged-design/chain')
for k,v in dict(BR='0:M:64' if os.environ.get('REAL') else '0:M:64+128+256',E=64,LA=32,LF=32,BACK=3).items(): os.environ.setdefault(k,str(v))
from hostile import *
import pool as po
from pool import Net,Node,It,swire,band,bf,wf,ask,use,weigh,only,U,K_,Wt,WS,tg
C_=[0,0,0]; Q=isQ(0); ONLY=os.environ.get('ONLY','').split(','); W0_=dict(K_); P=lib(1); P=getattr(P,'L',[P])[0]; c0,v0=P.close,P.verify; CAP=1129; ln=lambda I:19000+7000*len(I).bit_length()
if 's' not in pf.REAL: P.close=lambda I,x,any_=0:(lambda s:s and z(s,ln(I)))(sum(i[0]<1 for i in I)<=CAP and c0(I,x,any_)); P.verify=lambda I,x,b,same=0:sum(i[0]<1 for i in I)<=CAP and len(b)==ln(I) and v0(I,x,b[:32])
def case(n,off='',m=0,real=0,**k):      # m: stage 2 only; k: lowered W, ws in units
    def d(f):
        if ONLY[0] and n.split()[0] not in ONLY or m and Q or RE and not real: return
        r=[]; K_.update({a:v*U for a,v in k.items()}); g=f()
        for o in [[]]+[x.split() for x in off.split('|') if x]:
            OFF.update(o); po.BREACH.clear()
            try: x=g()
            except Bad as e: x=dict(good=0,void=str(e))
            OFF.clear(); x['good']=bool(x['good'] and not po.BREACH); r.append(x)
        K_.update(W0_); ok=r[0]['good'] and not any(x['good'] for x in r[1:]); print('   caps',n,'| off:',off or 'none',r,'ok' if ok else 'FAILED',flush=True); C_[not ok]+=1; C_[2]+=len(r)-1
    return d
da,db,dz=Device(rb(32)),Device(rb(32)),Device(rb(32)); A,Zh=Host(da,4),Host(dz,4); V0=10**9; W=Twin(); M=[H.a.handle(rb(12))+(V0,) for H,k in((A,60 if RE else 320),(Zh,100 if RE else ev('NZ',700))) for i in range(k)]
raws=[W.mine(mint=M[j:j+1000],to=dz.tkey(4)) for j in range(0,len(M),1000)]; raws+=[W.mine() for _ in range(MD+4)]; NA,NZ=A.notes(W.F),Zh.notes(W.F); S=W.F; ad=db.addr(0,1)
def hon(i,b=0,n=2,w=0,S=S,**k): ins=NA[i:i+1]; A.notes=lambda *a:ins; p=A.ask(A.plan(S,[(ad,5,b'x')],rb(32),ins=ins*(not k),n=n,cap=99,**k)); by=size(n,p.f.R,p.f.br,pb(S.t-BACK),extra(p.q)); return A.release(p,A.prove(p,S,rb(32),fee=ask(max(w,by+128*p.f.C,U*po.ntag(p.f)//2),b)),S)
def frm(i,n,k,b=0,w=0,up=0,exp=0):      # on notes i: n actions, parts of k bytes, band b at weight w or its own
    ins=[NZ[j] for j in(i if type(i) is list else [i])]; Zh.notes=lambda *a:ins; p=Zh.plan(S,[],rb(32),ins=ins,n=n,exp=exp,cap=V0//2//size(n,2,1,1)); fl=size(n,p.f.R,1,pb(S.t-BACK),extra(p.q))-sum(len(x)+len(leb(len(x)))-k-len(leb(k)) for x in p.f.parts); r=zrel(Zh,p,S,lambda f,X:f.but(parts=[bytes(k)]*n),fee=fl+up if b is None else ask(max(w,fl+128*p.f.C,U*p.f.C),b)+up); assert r.f.floor==PRC*fl; return r
def many(f,xs): return list(map(rrel,pmap(lambda x:(rnd.seed(repr(x)+str(C_)),f(x).wire())[1],xs)))
def lone(r): o=ob(r); return swire(o,seal(S,o,0))
def net(*x):
    n=Net(); N=[Node(n,*y) for y in x]
    for y in N: y.move(0,raws)
    n.q.clear(); return n,N
def put(z_,R,k=0):      # a hostile chosen peer offers what it likes
    X=[It(0,r.f,0,r,0) for r in R]; z_.tip=lambda *a:0; z_.pool.update((x.id,x) for x in X); z_.offer(X,z_.sub)
def run(x,R,k=3,act=lambda:0,j=0,dt=75,cut=0):      # k blocks by x: (honest mined, left, others' fees in kB); good: none left, or a full block at band j is paid
    H={r.f.wid for r in R}; o=[]; g=1
    for _ in range(k): act(); x.net.step(dt); b=x.found(to=Z32); m={f.wid for f in b.fs}&H; H-=m; o.append((len(m),len(H),sum(f.fee for f in b.fs if f.wid not in m)//1000)); g&=not H or sum(f.fee for f in b.fs)>=(Wt()-WS()-cut)*PRC*(1+4**j/10)
    return dict(good=g and not x.n['halved'],blocks=o,n={a:v for a,v in x.n.items() if v and a[:2] in('ba','tr','fe','no','la')})
def solo(R,X,mode='merge',k=1,**kw):      # honest R, then hostile wires X of kind k, at one fat closer
    def g(): n,(x,)=net(('x',1,1,mode)); [x.submit(r.wire()) for r in R]; a=sum(x.submit(y,k) for y in X); return dict(run(x,R,**kw),taken=a)
    return g
R8=[hon(i) for i in range(8)]; SZ='r.size r.offer r.lone r.half'
@case('1 junk signatures on an empty tp: the twin pins nothing',real=1)
def _():
    r=hon(9,1); t=Rel(r.f.but(ts=[bytes([3])+rb(31),rb(32),rb(32)]),r.b,r.ab).wire()
    def g(): n,(x,)=net(('x',1,1)); return dict(good=not x.submit(t) and x.submit(r.wire()))
    return g
@case('2 a pulled cover holds no name, ousts nothing, is not passed on',real=1)
def _():
    r=hon(9,0,w=Wt()//60+1); s_=lone(r); t=hon(9)
    def g(): n,(x,y,z_)=net(('x',0,1),('y',0,1),('z',1,1,'merge')); y.link(x); x.link(z_); x.from_=[z_]; x.submit(s_,1); n.q.clear(); [z_.submit(q.wire()) for q in R8+[t]]; z_.put(z_.make()); x.make(); n.run(); return dict(good=list(x.live)==[r.f.wid] and x.n['pulled']==1 and not y.got['cov']+y.got['have'] and len(Blk(x.block()).fs)==9)
    return g
@case('3 lone seals of four slow items','r.w')
def _(): return solo(R8,[lone(r) for r in many(lambda i:frm(i,8,1830,1,WS()),range(60))],'direct')
@case('4 lone seals of 128, 129 tops',SZ+' r.w',m=1)
def _(): return solo(R8,[lone(merge(S,bare(frm(i,256+2*i,0,2,Wt())),ty=3)) for i in(0,1)])
@case('5 a lone seal over the byte cap',SZ+' r.w r.far')
def _():
    y=lone(frm(0,10,(1<<19)-1,2))
    def g(): n,(x,)=net(('x',1,1)); x.submit(y,1); return dict(good=not why(valid,S,x.cur()) and not x.pool)
    return g
@case('6 forms no template can hold','r.size r.offer r.two',W=40,ws=16)
def _(): return solo(R8,[r.wire() for r in many(lambda i:frm(i,32,4000,2),range(6))],k=0)
@case('7 an orphan with a moved head',m=1,real=1)
def _():
    a,b=frm(0,2,0),frm(1,2,0); bad=forge(S,[merge(S,bare(a),ty=3),b],mv=[(0,1)]); w=fork(W); w=[w.mine(),w.mine()]
    def g(): n,(x,)=net(('x',1,1,'merge')); [x.submit(r.wire()) for r in R8+[a]]; x.move(S.t,[bad]); x.move(S.t,w); return dict(run(x,R8+[a],k=1),back=x.n['back'])
    return g
def thin2(R,L,mode=0,lane=1,k=2,hm='merge',**kw):      # a thin closer that chose an honest closer and peers that serve L
    def g():
        n,(x,h_,*Z_)=net(('x',0,1,mode,lane),('h',1,1,hm),*[('z',1,1)]*len(L)); x.link(h_,*Z_); x.from_=Z_+[h_]; [h_.submit(r.wire()) for r in R]
        for y,l in zip(Z_,L): y.out=l
        return run(x,R,k,lambda:(h_.merge(),h_.put(h_.make())),**kw)
    return g
@case('8 two cuts of one node, from two peers, one 16 deep','r.twin',m=1,real=1)
def _():
    d=bare(R8[0])
    for _ in range(15): d=merge(S,d,ty=3)
    u=join([d,R8[1]]); u=node(S,u,u.tops); o1=join([only(u,{R8[1].f.wid})]+R8[2:5]); return thin2([],[[(node(S,o1,o1.tops),None)],[(only(u,{R8[0].f.wid}),None)]],'merge')
@case('9 a top of a far K step at a merger','r.join',m=1)
def _():
    o=merge(S,join(R8[:4])); o=node(S,o,o.tops,ty=11)
    def g(): n,(x,)=net(('x',1,1,'merge')); [x.submit(r.wire()) for r in R8[:5]]; x.top=[o]; OFF.add('r.tight'); return run(x,R8[:5],1)
    return g
@case('10 DL + 1 true blocks and a false one','r.prefix',real=1)
def _():
    def g():
        n,(x,z_)=net(('x',0),('z',1,1)); [z_.found() for _ in range(DL+1)]; b=Blk(mine(z_.S,to=Z32,more=1)); z_.bk[b.hd]=b; x.hear(z_,('b',b.hd,b.t)); y=Node(n,'y',1,1); y.move(0,[c.raw for c in z_.ch]); y.link(x)
        try: y.found()
        except Exception: pass
        return dict(good=x.S.hd==y.S.hd==x.ch[-1].hd and len(x.ch)==x.S.t and z_ in x.ban)
    return g
@case('11 malformed answers, flags from the wire','r.safe',real=1)
def _():
    big=frm(0,80,0,1); s_=lone(hon(9,0,w=Wt()//60+1))
    def g():
        n,(x,y,z_)=net(('x',1,1),('y',0,1,0,1),('z',1,1,'merge')); [z_.submit(r.wire()) for r in R8]; z_.submit(s_,1); z_.put(z_.make()); n.now=99; c=b=0; y.from_=[z_]; o=[q.of for q in z_.pool.values()]
        for k in'rel have cov lane blk'.split():
            for j in b'\0',b'L',enc(7),enc([7]),enc([[1]]*4),enc([None]*4),enc([S.hd,[b'a'],b'',[]]),b'L\1\0\0\0'*5000,enc({'a':1}):
                z_.lie=lambda a,v:j if a==k else v
                for q,f in(x,lambda:(x.hear(z_,('o',S.hd,o)),x.pump())),(y,y.make),(x,lambda:x.hear(z_,('b',rb(32),S.t))),(x,lambda:x.submit(j)+x.submit(j,1)),(x,lambda:x.hear(z_,('o',S.hd,[j]))),(x,lambda:z_.get(x,k,j,j,w=1)):
                    [d.clear() for d in(q.ban,z_.ban,q.cnt,q.ref,z_.told)]; x.cho,z_.sub,y.from_,z_.from_=[z_],[x],[z_],[x]; q.kn.clear(); q.ln.clear(); [q.leave(v) for v in list(q.pool.values())]
                    try: f()
                    except Exception: c+=1
        for m in('o',S.hd,o,1),('o',S.hd,[It(0,big.f,0,big,0).of]),('o',S.hd,[[b'\2'+o[0][0][1:]]+o[0][1:]]),('r',S.hd,o):
            x.ban.clear()
            try: x.hear(z_,m); b+=z_ in x.ban
            except Bad: c+=1
        return dict(good=c==0 and b==4 and not x.submit(big.wire()),crashes=c,bans=b)
    return g
ring=lambda i,k,b=1:frm(i,32,k,b)
def weave(a,b):      # tight in every subtree, bursts the node cap once cut
    o=join(a+b); c=o.ct(S); assert all(y.ok() for y in c.values()); k0=[(r.f.wid,0) for r in a]; ka=[(r.f.wid,g) for r in a for g in range(1,16)]; kb=[(r.f.wid,g) for r in b for g in range(16)]; L=[k0[i:i+4] for i in range(0,len(k0),4)]+[[k]+kb[i*len(kb)//len(ka):(i+1)*len(kb)//len(ka)] for i,k in enumerate(ka)]
    jb=[(Nd(2,None,None,l+[None]*(4-len(l))),[(P.leafrec(c[k]),8,c[k]) for k in l]+[(None,0,None)]*(4-len(l))) for l in L]
    for i in range(0,len(jb),256): assert P.merge(jb[i:i+256])
    return merge(S,Obj(o.fs,[x for x,_ in jb],{k:y.head for k,y in c.items()}))
RH=[] if RE else many(hon,range(10,310))
@case('12 wrapped groups, fillers reused, three peers; real caps','r.far r.paid',m=1)
def _(): b=merge(S,join(many(lambda i:ring(i,0,0),range(200,230)))); return thin2(RH,[[(merge(S,join([merge(S,merge(S,merge(S,join(many(lambda i:ring(i,0,0),range(20*j,20*j+14))),ty=3),ty=3)),b])),None)] for j in range(3)],k=1)
@case('13 woven objects, whole and half size, fillers shared; real caps','r.far r.paid',m=1)
def _(): b=many(lambda i:ring(i,0,0),range(290,317)); return thin2(RH[:30],[[(weave(many(lambda i:ring(i,0,0),range(56*j,56*j+k)),b[:k//2]),None)] for j,k in enumerate((56,54,28,26))],k=2)
@case('14 a lone seal on two groups, a deposit of 24 coins; both outlast a flood','r.two',W=40,ws=16)
def _():
    Zh.notes=lambda *a:NZ[600:601]; w=fork(W); b=[w.mine([bare(Zh.pay(S,[],rb(32),ins=NZ[600:601],tout=[(da.tkey(4),10**5)]*24)[0])])]+[w.mine() for _ in range(BACK+1)]; r=hon(0,S=w.F,tin=[(4,q,c[1]) for q,c in w.F.ut.items() if c[0]==da.tkey(4)]); s_=lone(hon(1,0,3,16*U)); X=many(lambda i:frm(i,2,0,1),range(250))
    def g(): n,(x,y)=net(('x',1,1),('y',1,1)); y.link(x); x.move(S.t,b); a=x.submit(r.wire())+x.submit(s_,1); [x.submit(q.wire()) for q in X]; n.run(); return dict(good=a==2==sum(q.w>3*U for q in y.pool.values()),w=wf(r.f)/U,pool=len(y.pool))
    return g
@case('15 shared roots: cut and joined logs stay under the charge',m=1)
def _():
    R=RH[:112]; o=merge(S,join(R),levels=1); y=o.tops[1]; c=o.ct(S); y.r=y.r[:1]+[(d,rb(64),p,k) for d,_,p,k in y.r[1:]]; y.body=pf.tok(1,P.noderec(y,[(P.leafrec(c[k]),8) for k in y.s],1).name); v=[]
    for _ in range(300): T=rnd.sample(o.tops,rnd.randrange(2,9))+[y]; T=[only(Obj(o.fs,[t],o.x),{k[0] for k in t.live() if rnd.random()<.7}) for t in dict.fromkeys(T)]; T=[t for t in T if t.tops]; rnd.shuffle(T); v.append(sum(len(t.log())+40+2*len(t.keys()) for t in T)-len(join(T).log()))
    return lambda:dict(good=min(v)>=0,least_slack=min(v))
@case('16 a ring over a list cap, by hand','r.split')
def _():
    b=frm(0,2*CAP+2,0,1); c=frm(1,40,0,1)
    def g(): n,(x,)=net(('x',1,1,'direct')); [x.submit(r.wire()) for r in RH]; a=x.submit(b.wire()),x.submit(c.wire()),x.give(b.wire()),x.give(c.wire()); r=run(x,RH+[b,c],2); return dict(r,good=r['good'] and a==(0,0,1,1) and r['blocks'][-1][1]==0,C=b.f.C)
    return g
@case('17 a ring of 20 groups by hand, lists of 8',real=1)
def _():
    c=frm(1,40,0,1)
    def g(): n,(x,t)=net(('x',1,1,'direct'),('t',0,1)); t.from_=[x]; K_['cap']=23; [x.submit(r.wire()) for r in R8[:3]]; a=x.give(c.wire()); x.block(); b=t.found(); return dict(good=a and len(b.fs)==4 and len(b.seals)==3)
    return g
def liars(ch,host,cl=0):      # nine peers offer a payment's tags and serve nothing; ch of them are chosen. (seconds till it enters, muted)
    r=R8[0]; n,(x,h_,*Z_)=net(('x',1,1),('h',1,1),*[('z',1,1)]*9); x.link(*Z_[:ch]); t=0; lie=lambda:[x.hear(y,('o',S.hd,[[b'\0'+rb(32),U,9*U,tg(r.f),1]])) for y in Z_]; lie(); x.pump()
    if host: h_.link(x); h_.pay(r.wire())
    else: x.link(h_); h_.submit(r.wire())
    n.run()
    while not x.pool and t<30: lie(); n.step(); t+=1
    return t,sum(y in x.ref for y in Z_[:ch])
@case('18 offers with no body on a payment\'s tags: strangers hold nothing, a chosen liar','r.lock|r.mute',real=1)
def _(): return lambda:(lambda v:dict(good=v[:2]==[(0,0)]*2 and v[2][1]==3 and max(v[2][0],v[3][0])<15,wait_closed=v))([liars(c,h_) for c in(0,3) for h_ in(0,1)])
@case('19 asks by outsiders, thrice; pulls unlisted; too many offers, on any tip','r.once|r.list|r.ids',real=1)
def _():
    def g(): n,(x,*Z_)=net(('x',1,1),*[('z',1,1)]*4); Z_[1].link(x); x.submit(R8[0].wire()); i=b'\0'+R8[0].f.wid; a=[bool(y.get(x,'rel',i,w=1)) for y in Z_[:1]+Z_[1:2]*3]; Z_[2].get(x,'lane',9*U,[S.hd],w=1); x.hear(Z_[3],('o',Z32,[[b'\0'+rb(32),U,2*U,tg(R8[0].f),1] for _ in range(300)])); return dict(good=a==[0,1,1,0] and len(x.ban&set(Z_))==2,served=a)
    return g
@case('20 fillers sealed alone, thin seals take the slow places; real caps','r.w r.two')
def _():
    X=[lone(r) for r in many(lambda i:frm(i,32,1890,2,107000),range(330))]; Y=[lone(r) for r in many(lambda i:frm(i,8,0,3,WS()),range(400,528))]
    def g(): n,(x,y)=net(('x',1,1,'direct'),('y',1,1)); x.link(y); k=iter(range(9)); [y.submit(r.wire()) for r in RH]; return run(x,RH,4,lambda:[y.submit(u,1) for u in X+Y[32*next(k):][:32]]+[y.submit(r.wire()) for r in RH])
    return g
@case('21 the same at fixed tips',real=1)
def _(): return solo(R8,[lone(frm(i,8,0,None,up=36000)) for i in range(2)]+[lone(frm(9,8,0,0,WS())),lone(frm(8,2,0,0,Wt()//60+1))],'direct',dt=1)
@case('22 tips rising by one','r.grace',W=8,ws=3,real=1)
def _():
    X=many(lambda i:frm(i,2,0,i//60,up=i),range(90 if RE else 400))
    def g(): n,(x,y)=net(('x',1,1,'direct'),('y',1,1)); x.link(y); [(y.submit(r.wire()),n.run()) for r in X]; n.step(40); return dict(good=len(x.pool)+len(x.gr)<=49 and x.n['in']<=48*(len(X)//60+1) and run(x,[],1)['good'],sent=len(X),entered=x.n['in'])
    return g
@case('23 thin rings: at the floor, at band 1; real caps','r.u r.offer')
def _():
    X=many(lambda i:ring(i,0,None if i<12 else 1),range(512))
    def g(): n,(x,)=net(('x',1,1,'direct')); [x.submit(r.wire()) for r in RH+X]; b=Blk(x.block()); r=run(x,RH,2,j=1); return dict(r,good=r['good'] and po.grp(b.fs)<=Wt()//U,groups=po.grp(b.fs),seals=len(b.seals))
    return g
LW=dict(W=48,ws=16); fill=lambda b,k=97:many(lambda i:frm(i,6,0,b),range(k))      # 6 W of light forms
@case('24 fill, evict, withdraw by cheaper rivals','r.sum|r.band r.sum',**LW)
def _(): X=fill(1); K1=[frm(list(range(i,i+6)),6,0,2) for i in range(0,96,6)]; K2=[frm(list(range(i,min(i+36,96),6)),6,0,3) for i in range(0,96,36)]; return solo(R8,[r.wire() for r in X+K1+K2+[frm([0,36,72],4,0,4)]],'direct',0,j=1,dt=30)
@case('25 a heavy rival of a lower band, an equal one','r.band',real=1)
def _():
    a,b,c=frm(0,2,0,2),frm(0,8,0,0),frm(0,2,0,2,up=9)
    def g(): n,(x,)=net(('x',1,1)); return dict(good=[x.submit(r.wire()) for r in(a,b,c)]==[1,0,0])
    return g
def wall(*L,k=1):      # a chain from the miner outward, each node first given its list; hosts offer at the far end
    def g():
        n,N=net(('x',1,1,'direct'),*[('y',1,1)]*(len(L)-1))
        for a,b in zip(N,L): [a.submit(r.wire()) for r in b]
        n.step(30); [a.link(b) for a,b in zip(N,N[1:])]; return run(N[0],R8,k,lambda:[([N[-1].submit(r.wire()) for r in R8],n.step(10)) for _ in range(3)],dt=1)
    return g
def walls(n,b,e):      # n fillers; rivals of all (one input each); rivals with one more input; their rivals
    m=Wt()//(16*U); k=m+-(-(n-31*m)//5); return fill(b,n),many(lambda i:frm(list(range(i,min(i+32,n))),32 if i<32*m else 6,0,b),range(0,n,32)),many(lambda i:frm(list(range(31*i,31*i+31))+[e+i],32,0,b) if i<m else frm(list(range(26*m+5*i,min(26*m+5*i+5,n)))+[e+i],6,0,b),range(k)),[frm(list(range(e+i,min(e+i+32,e+k))),min(32,k-i+1),0,b) for i in range(0,k,32)]
@case('26 a full relay between host and miner parks the payment','r.park',**LW)
def _(): X,K1,K2,K3=walls(97,1,200); return wall(K3,K2,X)
@case('27 a wall next to the miner: the host two out, rivals at the miner; next block','r.two',**LW)
def _(): X,K1,K2,K3=walls(97,1,200); Y=many(lambda i:ring(i,0),range(18)); a=wall(K1,X,[],k=2); b=wall([frm(list(range(18)),18,0,1)],Y,[]); return lambda:(lambda x,y:dict(x,good=x['good'] and y['good'] and x['blocks'][1][1]==0,rings=y['blocks']))(a(),b())
@case('28 NOT bounded: one full node two hops from the miner, the host behind it',**LW)
def _(): X,K1,K2,K3=walls(97,1,200); a=wall(K3,K2,X,[]); return lambda:(lambda x:dict(x,good=not x['good'],full=Wt()//1000))(a())
@case('29 the walls at real caps (NZ=3700)')
def _():
    if len(NZ)<3700: return lambda:dict(good=1,skipped=1)      # a skip, which the totals count; NZ=3700 runs the case
    NZ[:]=NZ[700:]; X,K1,K2,K3=walls(2819,1,2850); return lambda:(lambda x,y,v:dict(x,good=x['good'] and y['good'] and not v['good'],parked=y['blocks'],far=v['blocks']))(wall(K1,X,[],k=2)(),wall(K3,K2,X)(),wall(K3,K2,X,[])())
@case('30 chosen peers stream higher bands at 20 Mbit/s, 30 strangers too: a host gets its turn','r.turn',**LW)
def _():
    X=many(lambda i:frm(i,2,0,1),range(280))
    def g():
        n,(x,h_,*Z_)=net(('x',1,1,0,0,2500000),('h',0,1),*[('z',0,1)]*34); x.link(*Z_[:4]); [y.link(x) for y in Z_[4:]+[h_]]; x.bud=0; [put(y,X[30+i::4]) for i,y in enumerate(Z_[:4])]; [y.pay(r.wire()) for y,r in zip(Z_[4:],X)]; n.step(); h_.pay(R8[0].wire()); t=0
        while R8[0].f.wid not in x.live and t<30: n.step(); t+=1
        return dict(good=t<15,wait=t,entered=x.n['in'])
    return g
@case('31 strangers stream higher bands, a chosen peer lower ones: three bytes in four go by band','r.share|r.order',**LW)
def _():
    X=many(lambda i:frm(i,2,0,2*(i<80)),range(200)); R=many(lambda i:hon(i,1),range(40))
    def g(): n,(x,h_,v,*Z_)=net(('x',1,1,0,0,12500000),('h',1,1),('v',1,1),*[('z',0,1)]*80); x.link(v,h_); x.kap,x.bud=1,-99; [(y.link(x),y.pay(r.wire())) for y,r in zip(Z_,X)]; put(v,X[80:]); n.step(); put(h_,R); n.step(); x.bud=12500000; n.flow(); n.step(4); k=sum(r.f.wid in x.live for r in R); return dict(good=k==40,of_40=k,entered=x.n['in'])
    return g
@case('32 a stranger\'s rival lands while chosen asks are open','r.yield',real=1)
def _():
    X=[frm(i,2,0,1) for i in range(4)]; k=frm([0,1,2,3],4,0,1)
    def g(): n,(x,h_,y)=net(('x',1,1),('h',1,1),('z',0,1)); x.link(h_); y.link(x); y.hk=1<<30; y.pay(k.wire()); n.step(); put(h_,X); n.step(6); return dict(good=len(x.pool)==4 and not x.ban,lost=x.n['lost'])
    return g
@case('33 a chosen peer serves a small list that overlaps the honest one','r.best'*Q,real=1)
def _(): o=join([R8[0],frm(0,2,0,2)]); return thin2(R8,[[(o,seal(S,o,0))]],lane=0,k=1)
@case('34 a chosen peer omits payments and makes up their fees: the lane','r.lane',real=1)
def _(): o=join(R8[2:]+[frm(0,2,0,3)]); L=[(o,seal(S,o,0))]; return lambda:thin2(R8,[L],lane=on('r.lane'),k=1,hm='direct')()
@case('35 two lone seals on cuts of one node','r.dead',m=1,real=1)
def _(): R=[frm(i,2,0,0,Wt()//60+1) for i in(0,1)]; o=merge(S,join(R)); return solo(R8,[lone(only(o,{r.f.wid})) for r in R],dt=1)
@case('36 evicted, then offered again at the tick','r.again',**LW)
def _():
    X=fill(1); k=forge(S,[[frm(list(range(i,i+32)),32,0,None) for i in(0,32,64)]])
    def g(): n,(x,y)=net(('x',1,1,'direct'),('y',1,1)); [x.submit(r.wire()) for r in X]; n.q.clear(); x.link(y); [y.submit(r.wire()) for r in R8]; n.run(); a=len(x.pool); y.move(S.t,[k]); n.run(); return dict(run(x,R8,1,dt=1),before=a)
    return g
@case('37 random floods, rivals, seals, splits, slow links, hostile blocks: Keep at each entry, Relay, Full, Fit at each template, no honest ban','r.sum|r.u r.offer',W=32,ws=16)
def _():
    X=[(r.wire(),0,bf(r.f)) for r in many(lambda i:frm(rnd.sample(range(190),rnd.choice([1,1,1,2,4,6])),rnd.choice([6,6,6,6,8,16]),rnd.choice([0,0,300,900]),rnd.choice([0,1,1,2,2,3]),up=rnd.choice([0,0,999])),range(ev('NX',1000)))]+[(lone(r),1,1) for r in many(lambda i:frm([i,i+50],2,0,i%3,11*U),range(50))]; po_,en=po.holds,Node.enter
    def g():
        bad=[]; po.holds=lambda ok,w:ok or bad.append(w); c=0; V=lambda s:[sum(x.f.fee for x in s.pool.values() if x.b>=j) for j in range(5)]
        def chk(s,x,O): a=V(s); e=s.n['trim']; en(s,x,O); b=V(s); all((p<=q or e<s.n['trim'] and q>=ask(Wt(),j)-1) and q+1>=s.owed(j) for j,(p,q) in enumerate(zip(a,b))) or bad.append('Keep')
        Node.enter=chk
        for sd in range(ev('NS',4)):
            q=random.Random(sd); k=sd%2*1500000; n,N=net(('x',1,1,'direct',0,k),('y',1,1,'few',0,2*k),('v',1,1,'merge'),('t',0,1,'merge',1)); x,y,v,t=N; n.lat=sd//2; x.link(y,t); y.link(v,x); v.link(y); t.link(x); t.from_=[x,v]; Y=sorted(X,key=lambda r:q.random()+sd%3*r[2])
            for i,r in enumerate(Y):
                q.choice(N[:3]).submit(*r[:2]); q.random()<.3 and n.step()
                if i%40==39: v.least=4; v.merge(); v.build(quick=1); K_['cap']=34; x.put(x.build(quick=1)); c+=4; n.step(10); B_=[Blk(m.block()) for m in N]; len({m.S.hd for m in N})<2 or bad.append('tip'); all(po.grp(b.fs)<=(Wt()+K_['lane'])//U for b in B_) or bad.append('groups'); sum(f.fee for f in B_[3].fs)>=max(sum(f.fee for f in b.fs) for b in(B_[0],B_[2])) or bad.append('thin')
                if i%400==399: q.choice(N).found(**q.choice([{},dict(keep=lambda f:f.m[0]&1)]))
            any(a in b.ban or b.n['late'] for a in N for b in N) and bad.append('ban')
        po.holds,Node.enter=po_,en; return dict(good=not bad,templates=c,bad=collections.Counter(bad),n={a:x.n[a] for a in('in','trim','repl','parked')})
    return g
@case('38 on the clock: slow link, latency, streams through the chosen peer and strangers, liars','r.sum r.band',W=48,ws=8)
def _():
    X=many(lambda i:frm(rnd.sample(range(120),rnd.choice([1,1,2,2])),rnd.choice([2,2,2,6,16]),0,rnd.choice([0,0,1,1,2,3])),range(600)); X2=many(lambda i:frm(rnd.sample(range(28),rnd.choice([1,1,2])),2,0,1),range(500)); R=[hon(j,j) for j in range(2)]; k=1000000
    def g():
        o=[]
        for sd in range(ev('NS',24)):
            q=random.Random(sd); j=sd%2; r=R[j]; n,(x,h_,*Z_)=net(('x',1,1,'direct',0,k),('h',1,1),*[('z',1,1)]*9); Y=sorted((X,X2)[sd//2%2],key=lambda y:bf(y.f)*(sd%3-1)+q.random()); [h_.submit(y.wire()) for y in Y[:150*(sd%4)]+[r]]; [y.link(x) for y in Z_[3:8]]; x.link(h_,*Z_[:3],Z_[8]); x.sub=[]; n.lat=1; h_.tick(); t=0; F=(Wt()-WS())*(1+4**j/10); a=sum(1/(1+4**i/10) for i in range(j,40))
            while t<2+2*po.DUE[1]+4/3*(a*F*188000/U+3.2e6)/k:      # one chosen liar; liars send no byte here
                [put(y,q.sample(Y,3)) for y in Z_[:3]]; [y.pay(q.choice(Y).wire()) for y in Z_[3:6]]; [x.hear(y,('o',S.hd,[[b'\0'+rb(32),U,9*U,tg(r.f),1]])) for y in Z_[6:]]; n.step(); t+=1; h_.submit(r.wire())
            b=Blk(x.block()); o.append(2*(r.f.wid in{f.wid for f in b.fs}) or int(sum(f.fee for f in b.fs if bf(f)>=j)>=F))
        return dict(good=all(o),short_full_mined=[o.count(i) for i in range(3)],t_f=t)
    return g
@case('39 a node that nobody chose passes nothing on; its hosts dial a chosen node',real=1)
def _():
    def g(): n,(x,y,v,h_)=net(('x',1,1,'direct'),('y',1,1),('N',1,1),('h',0,1)); x.link(y); v.link(y); [v.submit(r.wire()) for r in R8]; a=run(x,R8,1); h_.link(y); h_.move(S.t,[x.ch[-1].raw]); [h_.pay(r.wire()) for r in R8]; return dict(run(x,R8,1),through_N=a['blocks'])
    return g
@case('40 two seals on one form','r.id',m=1)
def _():
    f=frm([0],2,20000,1,75000); a,b=lone(f),lone(merge(S,bare(f),ty=3)); R=[(lambda r:frm(i,2,k,None,up=f.f.fee-r.f.fee))(frm(i,2,k,None)) for i,k in(([0,1],15000),([1],5000))]
    def g(): n,(x,y)=net(('x',1,1,0,0,1),('y',1,1)); x.link(y); x.bud=-99; e=[y.submit(a,1)]; n.step(2); e+=[y.submit(r.wire()) for r in R]+[y.submit(b,1)]; n.q.clear(); x.bud=1; n.run(); return dict(good=all(e) and not x.ban and len(x.pool)==1)
    return g
@case('41 an ask over a tip, a pull over a rebuild','r.bind|r.cross',real=1)
def _():
    z0,z1=frm(0,2,0,0),frm(0,2,0,1); k=forge(S,[R8[:1]])
    def g():
        n,(x,y,t)=net(('x',1,1),('y',1,1,'direct'),('t',0,1)); x.link(y); [y.submit(r.wire()) for r in R8[:3]+[z0]]; n.step(); x.move(S.t,[k]); n.q.clear(); n.run(); y.put(y.build()); t.from_=[y]; g_=t.get
        t.get=lambda p,a,*b:(a=='cov' and p.submit(z1.wire()) and p.put(p.build()),g_(p,a,*b))[1]; t.pull(y); return dict(good=not x.ban and len(x.pool)==3 and t.n['pulled']==1 and t not in y.ban)
    return g
@case('42 a thin merger is given sixteen tops that join nothing','r.tops',m=1)
def _():
    T=join(node(S,r,r.tops+[('D',T4(P),16000,rb(32),rb(16))]) for r in(bare(frm(i,2,0,0)) for i in range(16)))
    def g(): n,(t,m,z_,h_)=net(('t',0,1),('m',0,1,'merge'),('z',1,1),('h',1,1,'merge')); t.link(m); m.link(z_,h_); t.from_=[m]; m.from_=[z_,h_]; [h_.submit(r.wire()) for r in RH]; z_.out=[(T,None)]; return run(t,RH,1,lambda:(h_.put(h_.make()),m.put(m.make(sl=0))))
    return g
@case('43 seven peers, sixteen tops each','r.tops r.ntop r.paid',m=1)
def _():
    T=[]
    for i in range(112):
        r=bare(frm(i,2,0,0,30*U)); d=node(S,r,r.tops+[('D',T4(P),6000,rb(32),rb(16))])
        for _ in range(3*(i<84)): d=merge(S,d,ty=3)
        T.append(d)
    return thin2(R8[:1],[[(join(T[j::7]),None)] for j in range(7)],'merge',k=1)
@case('44 junk from new addresses at 100 Mbit/s','r.turn')
def _():
    def g():
        n,(x,h_)=net(('x',1,1,0,0,12500000),('h',1,1)); x.link(h_); x.bud=0; [h_.submit(r.wire()) for r in RH]
        for t in range(10):
            for c in[16]*3+[3]*6: y=Node(Net(),'s',1,2); y.serve=lambda *q:b'j'*99; x.hear(y,('o',S.hd,[[b'\0'+rb(32),c*U,10**8,[rb(12)],c]]))
            n.step()
        return dict(good=len(x.pool)==300,pool=len(x.pool),bans=len(x.ban))
    return g
@case('45 forms that die with the block flush a pool just before its tip','r.back',**LW)
def _():
    X=many(lambda i:frm(i,6,0,1,exp=S.t),range(97))
    def g(): n,(x,)=net(('x',1,1,'direct')); [x.submit(r.wire()) for r in R8+X]; a=len(x.pool); n.step(12); x.move(S.t,[mine(S)]); return dict(run(x,R8,1,dt=1),before=a)
    return g
@case('46 a heavy wall one relay out; real caps','r.park')
def _():
    X=many(lambda i:frm(i,2,74600,0),range(25)); k=frm(list(range(25)),25,0,0); R=[hon(i,0,8) for i in range(4)]; L=[hon(i,0,w=Wt()//60+1) for i in(8,9)]; Y=[(r.wire(),0) for r in R]+[(lone(r),1) for r in L]
    def g(): n,(x,m)=net(('N',1,1),('m',1,1,'direct')); m.submit(k.wire()); [x.submit(r.wire()) for r in X]; m.link(x); return run(m,R+L,1,lambda:[x.submit(*y) for y in Y],dt=11)
    return g
@case('47 a block note with a false height','r.high',real=1)
def _():
    def g(): n,(x,z_)=net(('x',1,1),('z',1,1)); [x.found() for _ in range(DL+2)]; b=Blk(mine(S,to=rb(32))); z_.bk[b.hd]=b; x.hear(z_,('b',b.hd,x.S.t)); return dict(good=z_ in x.ban)
    return g
@case('48 a chosen peer serves a coin\'s maker and its spender','r.alone',real=1)
def _():
    Zh.notes=lambda *a:NZ[40:41]; a=Zh.pay(S,[],rb(32),ins=NZ[40:41],tout=[(da.tkey(4),10**7)])[0]; w=fork(W); w.mine([bare(a)])
    with off('h.deep'): b=hon(9,1,S=w.F,tin=[(4,q,10**7) for q,c in w.F.ut.items() if c[0]==da.tkey(4)])
    return thin2(R8,[[(ob(r),seal(S,ob(r),0)) for r in(a,b)]],k=1)
@case('49 a chosen peer adds seals and forms that pay the floor only','r.paid')
def _():
    L=[(ob(r),seal(S,ob(r),0)) for r in many(lambda i:frm(i,2,0,0),range(40))]; o=join(many(lambda i:frm(i,2,0,None),range(50,99))); g=thin2(R8,[L,[(o,seal(S,o,0))]],k=1); return lambda:(lambda x:dict(x,good=x['blocks']==[(8,0,0)]))(g())
@case('50 under backlog the first list is mined alone, then kept',real=1)
def _():
    def g(): n,(x,)=net(('x',1,1,'direct')); K_['cap']=20; [x.submit(r.wire()) for r in R8]; x.put(x.build(quick=1)); a=Blk(x.cur()); x.submit(hon(9).wire()); b=x.found(); return dict(good=len(a.fs)==4 and len(b.fs)==9 and b.seals[0]==a.seals[0] and len(b.seals)==2)
    return g
@case('51 twelve nodes, skewed ticks, latency, expiry, twin seals, long forms, forks, slow links: no breach, void, honest ban or mute','r.cross',W=32,ws=16)
def _():
    X=[(r.wire(),0) for r in many(lambda i:frm(rnd.sample(range(190),rnd.choice([1,1,1,2,4,6])),rnd.choice([6,6,6,6,8,16]),rnd.choice([0,0,300,900]),rnd.choice([0,1,1,2,2,3]),exp=rnd.choice([0,0,S.t,S.t+1,S.t+2,S.t+3])),range(600))]; L=many(lambda i:frm([i,i+50],2,0,i%3,14*U),range(30)); X+=[(lone(r),1) for r in L]+[(lone(merge(S,bare(r),ty=3)),1) for r in L*(not Q)]+[(r.wire(),2) for r in many(lambda i:frm([i,i+90],rnd.choice([34,40,60]),0,i%3),range(20))]
    def g():
        o=collections.Counter()
        for sd in range(ev('NS',3)):
            q=random.Random(sd); n,N=net(*[('n%d'%i,1,1,q.choice(['direct','few','merge']),0,q.choice([0,1500000,4000000])) for i in range(9)],*[('t%d'%i,0,1,q.choice([0,'merge']),1) for i in range(3)]); n.lat=1+sd%2; K_['cap']=30
            for x in N: c=q.sample([y for y in N[:9] if y is not x],3); x.link(*c); x.from_=c*(not x.fat); x.ph,x.least=q.randrange(10),4
            for i,(r,k) in enumerate(q.sample(X,len(X))):
                x=q.choice(N[:9]); x.give(r) if k>1 else x.submit(r,k); q.random()<.3 and n.step()
                if i%40==39: [x.merge() for x in N[:9] if x.mode=='merge']; n.step(q.randrange(12)); [m.put(m.build(quick=q.random()<.3)) for m in N]; o['templates']+=12; o['bad']+=sum(bool(why(valid,m.S,m.cur())) for m in N)
                if i%100==99: a,b=q.sample(N,2); a.found(**q.choice([{},dict(keep=lambda f:f.m[0]&1)])); q.random()<.4 and(b.found(),n.step(3),b.found(),o.update(['forks']))
            o['bad']+=sum(a in b.ban for a in N for b in N)+sum(b.n['late']+b.n['halved'] for b in N); [o.update({a:x.n[a] for a in('in','trim','repl','parked','back','lost')}) for x in N]
        return dict(o,good=not o['bad'])
    return g
@case('52 all at once, tags known: a chosen liar on fresh ids, slow true strangers, liars, walls; hosts and bumps at the miner, seals at its relay','r.lock|r.park')
def _():
    L=[hon(i,0,w=Wt()//60+1) for i in range(4)]; B_=[hon(i,1) for i in range(4,8)]; T=[t for r in RH+L+B_ for t in tg(r.f)]; X=many(lambda i:frm(i,2,74600,0),range(25)); k=frm(list(range(25)),25,0,0); Y=many(lambda i:frm(i,2,0,0),range(100,180)); Lw=[lone(r) for r in L]
    def g():
        n,(x,y,z_,*H)=net(('x',1,1,'direct',0,12500000),('y',1,1),('z',1,1),*[('h',0,1)]*68); [x.submit(r.wire()) for r in R8[4:]+[k]]; [y.submit(r.wire()) for r in X]; x.link(y,z_); it=iter(Y); lie=lambda p,c:x.hear(p,('o',x.S.hd,[[b'\0'+rb(32),16*U,10**6,T[j:j+64],1] for j in c]))
        lie(z_,range(0,len(T),64)); [lie(Node(Net(),'s',1,2),[j]) for j in range(0,len(T),64)]; x.pump(); [y.submit(r.wire()) for r in RH[60:]]; [(h_.link(q),h_.pay(*r)) for h_,(q,*r) in zip(H,[(x,r.wire()) for r in RH[:60]+B_]+[(y,r,1) for r in Lw])]
        return run(x,RH+L+B_,1,lambda:[(lie(z_,range(0,len(T),64)),lie(Node(Net(),'s',1,2),[64*t%len(T)]),x.submit(next(it).wire(),0,7000),n.step()) for t in range(40)],dt=1)
    return g
@case('53 parks from one note at a full node stay in the quarter','r.share',**LW)
def _():
    X=fill(1); I=[frm(300,6,0,0,up=i) for i in range(40)]; R=many(lambda i:hon(i,2),range(40))
    def g(): n,(x,h_)=net(('x',1,1),('h',1,1)); [x.submit(r.wire()) for r in X]; x.link(h_); x.kap,x.bud=5000000,0; [x.submit(r.wire()) for r in I]; put(h_,R); n.step(5); k=sum(r.f.wid in x.live for r in R); return dict(good=k==40,of_40=k,parked=x.n['parked'])
    return g
@case('54 greedy diallers draw the pool: grants keep the relay on time','r.grant')
def _():
    def g(): n,(x,y,*Z_)=net(('x',1,1),('y',1,1),*[('z',1,1)]*60); [q.link(y) for q in[x]+Z_]; [setattr(q,'take',lambda *a:0) for q in Z_]; [y.submit(r.wire()) for r in RH]; n.step(8); return dict(good=len(x.pool)==300,pool=len(x.pool),granted=len(y.sub),late=x.n['late'],MB_each=Z_[0].got['rel']>>20)
    return g
@case('55 a chosen peer fills the seals or slow places for the honest fees','r.paid')
def _(): R=RH[:75]; return thin2(R,[[(ob(r),seal(S,ob(r),0)) for r in many(lambda i:frm(i,2 if Q else 8,0,None,up=7400),range(63 if Q else 30))]],k=1)
@case('56 trees start at 32 groups and bear cuts',m=1)
def _():
    def g(): n,(x,)=net(('x',1,1,'merge')); [x.submit(r.wire()) for r in RH[:31]]; x.build(); a=len(x.top); [x.submit(r.wire()) for r in RH[31:36]]; x.build(); [x.leave(y) for y in list(x.pool.values())[::9]]; return dict(good=a==0 and len(x.tops())==1)
    return g
@case('57 thirty relays, three miners, random dials, rivals planted: hosts at undialled nodes, at dialled ones')
def _():
    X=many(lambda i:ring(i,0) if i<88 else frm(i,6,0,1),range(175)); K2=many(lambda i:frm(list(range(31*i,min(31*i+31,175)))+[300+i],32,0,1),range(6)); K3=frm(list(range(300,306)),6,0,1)
    def g():
        q=random.Random(5); n,N=net(*[('e',1,1)]*6,*[('m',1,1,'direct')]*3,*[('y',1,1)]*24); [x.submit(r.wire()) for x,L in zip(N,[X]*6+[[K3]]*3+[K2]*24) for r in L]; [x.link(*q.sample([y for y in N[9:] if y is not x],4)) for x in N[6:]+N[:6]]
        [N[i%6+9*(i>59)].submit(r.wire()) for i,r in enumerate(RH[:120])]; r=run(N[6],RH[60:120],1); return dict(r,good=r['blocks'][0][1]==0,undialled=sum(y.f.wid in{f.wid for f in N[6].ch[-1].fs} for y in RH[:60]))
    return g
@case('58 a seal over an own pooled release: refused at fat nodes, taken at thin ones; a lighter seal of a higher band ousts',m=1)
def _():
    r=hon(0,0); s_=[lone(hon(0,b,w=Wt()//60+1)) for b in(0,1)]; f=frm(0,2,20000,1,67000); a,b=lone(f),lone(merge(S,bare(f),ty=3))
    def g(): n,(x,t)=net(('x',1,1),('t',0,1)); x.submit(r.wire()); return dict(good=[x.submit(s_[0],1),t.submit(s_[0],1),x.submit(s_[1],1),t.submit(b,1),t.submit(a,1)]==[0,1,1,1,1],fee=ask(Wt()//60+1,1))
    return g
@case('59 a miner behind its relay waits a tick; a host that repeats stays parked','r.again|r.park',**LW)
def _():
    X=fill(1,96)
    def g(): n,(x,y,h_)=net(('x',1,1),('y',1,1),('h',0,1)); [y.submit(r.wire()) for r in X]; h_.link(y); h_.pay(R8[0].wire()); n.step(41); b=mine(S); x.link(y); y.pe.pop(x); y.move(S.t,[b]); n.step(2); x.move(S.t,[b]); x.want=lambda w,*a:set() if w<3*U else None; n.step(11); return dict(good=len(x.pool)==1 and not x.ban|y.ban and y.n['parked']==1)
    return g
@case('60 a form on an orphaned anchor does not come back a tip later','r.stale',real=1)
def _():
    a,b=fork(W),fork(W); x1=a.mine([bare(R8[0])]); y1=[b.mine(),b.mine()]; A.notes=lambda *a:NA[9:10]; p=A.ask(A.plan(a.F,[(ad,5,b'x')],rb(32),ins=NA[9:10],cap=99)); r=A.release(p,A.prove(p,a.F,rb(32),l=a.F.t,fee=4000),a.F)
    def g(): n,(x,)=net(('x',1,1,'direct')); x.move(S.t,[x1]); e=x.submit(r.wire()); x.move(S.t,y1); [x.submit(u.wire()) for u in R8]; return dict((lambda v:dict(v,good=v['good'] and e))(run(x,R8,3,dt=1)))
    return g
adr=lambda x,hk=125000:(lambda u:(setattr(u,'hk',hk),setattr(u,'S',x.S),setattr(u,'hear',lambda *a:0),u)[3])(Node(Net(),'s',1,2))
def loop(x,R,k,act):
    H={r.f.wid for r in R}
    for _ in range(k): [(act(),x.net.step()) for t in range(75)]; x.move(x.S.t,[x.block(to=Z32)]); H-={f.wid for f in x.ch[-1].fs}
    return dict(good=not H,left=len(H))
@case('61 echoes of a mined id','r.echo')
def _():
    r=ring(0,0,0)
    def g():
        n,(y,)=net(('N',1,1,'direct')); y.submit(r.wire()); y.found(); y.submit(R8[0].wire()); Z_=[adr(y) for _ in range(16)]; [q.link(y) for q in Z_]; o=It(0,r.f,0,r,0).of; c=[]; f0=po.fits; po.fits=lambda *a:(c.append(0),f0(*a))[1]
        for _ in range(3): n.step(10-n.now%10); [y.hear(q,('o',y.S.hd,[o]*(1535//(4+len(o[3]))))) for q in Z_]
        po.fits=f0; return dict(good=len(c)<=48,checks=len(c))
    return g
@case('62 one pulled peer fills the gap to its edge','r.hop',m=1)
def _():
    def go(k):
        L=[]
        for r in[frm(i,4,k,0) for i in range(4)]: o=bare(r); o.tops=o.tops[::-1]; L.append((o,seal(S,o,0)))
        n,(t,m,h_,z_)=net(('t',0,1),('m',0,1,'merge'),('h',1,1,'merge'),('z',1,1)); h_.key=Z32; t.link(m); m.link(h_,z_); t.from_=[m]; m.from_=[z_,h_]; [h_.submit(r.wire()) for r in RH]; z_.out=L; h_.put(h_.make()); u=[use(S,h_.out),use(S,L)]
        return 100000+u[0][0]+u[1][0]-u[0][1]-u[1][1],lambda:run(t,RH,2,lambda:(h_.put(h_.make()),m.put(m.make(sl=0))))
    k=200+(go(200)[0]-300)//16; return lambda:go(k)[1]()
@case('63 an answer of 3 GB','r.read')
def _():
    X=many(lambda i:frm(i,2,0,0),range(12))
    def g():
        n,(x,h_)=net(('x',1,1,'direct',0,12500000),('h',1,1)); x.link(h_); a,b=adr(x,10**8),adr(x,3*10**9//28); [q.link(x) for q in(a,b)]; it=iter(X); b.serve=lambda *q:type('B',(bytes,),dict(__len__=lambda s:3*10**9))(b'j')
        def act():
            if not any(q[1] is b for q in x.op) and b not in x.of and b not in x.ban: r=next(it); i=It(0,r.f,0,r,0); a.own={i.id:i}; [x.hear(q,('o',x.S.hd,[i.of])) for q in(a,b)]; x.pump()
        act(); [h_.submit(r.wire()) for r in RH]; return loop(x,RH,2,act)
    return g
@case('64 one address dials ten times','r.one')
def _():
    def g(): n,(x,*Y)=net(('x',1,1,'direct'),*[('y',1,1)]*8); q=adr(x); [(q.link(*Y),q.cho.clear()) for _ in range(10)]; x.link(*Y); [Y[i%8].submit(r.wire()) for i,r in enumerate(RH)]; return loop(x,RH,2,int)
    return g
print('caps','FAILED' if C_[1] else 'OK',BR[0][2],RE,'cases, failed, controls',C_)
if C_[1]: sys.exit(1)
