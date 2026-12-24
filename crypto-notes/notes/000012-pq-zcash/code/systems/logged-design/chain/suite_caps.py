# constants of the record, both edges of every cap, parser guards by verdict
fg=lambda *L,w=W,**k:forge(w.F,L,**k); zr=lambda p,ed=None,w=W,**k:zrel(Zh,p,w.F,ed,**k); x_=lambda r,**k:Rel(r.f.but(**k),r.b,r.ab); X1=[b'x']; me=dz.tkey(4); sc=lambda j,f:lambda c:c.__setitem__(j,f(c[j]))
pos('the record holds the numbers of the rules',lambda:[getattr(RU[0],k) for k in RN[5:8]+RN[9:]]==[1,2,2**14,4000000,2**13,64,128,256,8000000,2**13,2**14,16,8,831,7,350,150,300,8500,17,5000,8000,500,32,40,400,300,110,1600,5,400,250] and RU[0].RIPE==MD)
def edge(n,k,v,rule,raw,w=W):      # taken at v, refused one below
    def f():
        b=raw(); o=[]
        for x in v(b),v(b)-1:
            with dial(**{k:x}): o.append(tr(w,b))
        return o==['',rule] or o
    pos('edge: '+n,f)
def is_(n,v,mk,*o,w=W):
    def f():
        with off(*o): r=tr(w,mk())
        return r==v or r or 'TAKEN'
    pos('verdict %s: %s'%(v or 'taken',n),f)
edge('bytes','BCAP',len,'vcap.bytes',lambda:fg(H[0])); edge('seals','NSEAL',lambda b:2,'vcap.seals',lambda:fg(*H[:2])); edge('slow','SLOW',lambda b:2,'vcap.tops',lambda:fg(H[:2])); edge('three are batched','SLOW',lambda b:0,'vcap.tops',lambda:fg(H[:3])); edge('items','NIT',lambda b:2,'vseal.n',lambda:fg(H[:2])); edge('groups','GROUPS',lambda b:2,'vcap.groups',lambda:fg(H[:2])); edge('room','ROOM',lambda b:5,'vcap.room',lambda:fg(H[:2])); edge('time','TCAP',lambda b:valid(S,b)[0].tm,'vcap.time',lambda:fg(H[0]))
big=lambda v:x_(H[0],vbal=v,tp=tpb([],[(me,v//2),(me,v-v//2)]),fee=9999); is_('vbal 2^51 - 1','',lambda:fg(big(LIM-1),seals=X1),'vseal','vsum.pool')
with off('vform.vb'): b51=fg(big(LIM),seals=X1)
is_('vbal 2^51','vform.vb',lambda:b51,'vseal','vsum.pool'); W5=till(fork(W2),LAG+2); H5=[ap(i,W5)[0] for i in range(3)]; T_=ix(H5[0].f.l); tm=lambda b,w=W:valid(w.F,b)[0].tm
def div(k,b):
    b=fg(b,w=W5); a=tm(b,W5)
    with dial(**{k:1}): return tm(b,W5)-a==T_-1>0
pos('divisors of T_e',lambda:div('DS',H5[0]) and div('DE',H5[0]) and div('DT',H5) and(not Mq or div('DN',merge(W5.F,ob(H5)))))
def clo():      # the close row: N names of the last era, in the first LAG blocks
    w=till(fork(W),E-1); w.mine([ob(ap(0,w,n=5)[0])]); n=w.F.cnt(era(w.F.t)-1); o=[]
    for i in range(LAG+1):
        b=fg(ap(3,w)[0],w=w); a=tm(b,w)
        with dial(NC=1000*LAG+RU[0].NC,NZ=3000*LAG+RU[0].NZ): o.append(tm(b,w)-a); assert valid(w.P,b)[0].tm==a+o[-1]
        with dial(NC=1,NZ=0): o.append(ctm(w.F,w.F.t))
        with dial(NC=1000*LAG,NZ=0): assert ctm(w.F,w.F.t)==n*(i<LAG)
        w.mine()
    return n==7 and o==[n+3*n*P.Q,1]*LAG+[0,0] or o
pos('close row',clo); pos('close in C = close in Python, in steps',lambda:all((lambda v,s:(s.add(v),(lambda c:([c.step(k) for _ in range(9)],c.out()==(File(v,9).rec,zfl(P4,9,v)))[1])(Close(s,9,P4)))[1])([name(rb(64))[:32-g]+bytes(g) for _ in range(n)],NS()) for n,k,g in((0,1,0),(1,1,0),(2,0,0),(3,1,0),(3071,99,0),(3072,999,2),(3073,1,0),(9216,50,0),(20001,3000,9),(50,5,24))) and zlc(P4,7,[Z,MX*2])==zlv(P4,7,[Z,MX*2]))
def nset(): s=NS(); v=[rb(32) for _ in range(29999)]; a=s.add(v+v[:9]); t=copy.deepcopy(s); s.pop(20000); return a==29999==len(t) and[y in s for y in v]==[1]*9999+[0]*20000 and all(y in t for y in v) and s.add(v[::-1])==20000
pos('name set',nset); pt=lambda k:x_(H[0],parts=[H[0].f.parts[0],bytes(k)],fee=10**6); is_('part of 2^19 - 1','',lambda:fg(pt(2**19-1),seals=X1),'vseal'); is_('part of 2^19','parse',lambda:fg(pt(2**19),seals=X1),'vseal'); ev_=lambda k:x_(H[0],vbal=1,tp=tpb([],[(me,1)]),ts=[bytes(k-55)],fee=2*10**6)
is_('tp of 2^20 - 1','',lambda:fg(ev_(2**20-1),seals=X1),'vseal','canon.ts'); is_('tp of 2^20','parse',lambda:fg(ev_(2**20),seals=X1),'vseal','canon.ts'); is_('short signature column','parse',lambda:fg(H[0],col=lambda c:(sc(1,lambda b:b[:8]+bytes([b[8]|32,9])+b[9:])(c),sc(7,lambda b:b'\2'+bytes(8))(c))))
is_('unused bit','parse',lambda:fg(H[0],col=sc(1,lambda b:flip(b,8,128)))); is_('long header for n 4','canon',lambda:fg(G4,col=sc(1,lambda b:flip(b[:9],8,4)+le(4|1<<12,2)+b[9:]))); is_('anchor below 0','parse' if T0<99 else 'anchor',lambda:fg(H[0],col=sc(1,lambda b:le(num(b[:2])+2,2)+b[2:]))); is_('a form twice, name rule off','vname',lambda:fg(H[0],col=lambda c:[sc(j,lambda b:b*2)(c) for j in range(1,9)]),'vname.blk')
w_=H[0].wire(); pos('wire: branch, anchor',lambda:[why(rrel,flip(w_,i)) for i in(0,4)]==['parse']*2 and H[0].f.wid!=H[0].f.but(ts=[b'x']).wid and why(Rd(b'\x80'*5+b'\1').leb,2**60)=='parse'!=why(Rd(b'\x80'*4+b'\1').leb,2**60))
def l0(): w=Twin(); w.mine(to=me,more=V0-lg.SUB); w.mine(n=MD); return good(w,zr(zp([],tin=Zh.coins(w.F),w=w),w=w,l=T0)) is True and why(Twin().P.undo)=='depth'
pos('anchor 0; no undo below the start',l0)
def places(k): f=lambda n:H[0].f.but(n=n,R=2,a=[Z32]*((n+1)//2),cm=[Z[:W0]]*n,nf=[[rb(32) for _ in range(n)]],parts=[b'']*n,stubs=H[0].f.stubs*256,aps=H[0].f.aps*2,fee=10**7); return why(native,S,[f(4095) for _ in range(8)]+[f(k)])
def pl_():
    with off('vcap.room','vcap.groups'): return [places(7),places(8)]==['','vcap']
pos('the last place stays free',pl_)
def cl_(ed,v,*o):
    c=Cols(); [c.add(Cols.serve(x.B)) for x in S.b]
    with off(*o): b=Blk(ed())
    return why(c.add,Cols.serve(b))==v
pos('columns: parent, height, life, coins',lambda:cl_(lambda:fg(hdr=lambda b:flip(b,9)),'parent') and cl_(lambda:fg(hdr=lambda b:flip(b,0)),'parent') and cl_(lambda:fg(zr(zp(NZ[:1]),l=S.t-LA)),'life','vanchor.life') and cl_(lambda:fg(zr(zp(NZ[:1]),l=S.t-LA+1)),'') and cl_(lambda:fg(zr(zp([],tin=[cz],rt=1)),col=sc(7,lambda b:flip(b,5))),'tr'))
def und(): w=fork(W); w.mine(n=DL+1); w.back(2); a=max(w.P.A)==w.P.t==max(w.P.mi)+1; w.mine(); w.back(DL-1); w.P.un=[w.P.un or(Z32,w.P.fr,w.P.lw,0,{},[],0)]; return a and why(w.P.undo)=='depth'
pos('undo drops its anchor and mints; never below the highest less dl',und); pos('least step',lambda:all(lib(1,k).K==k for k in BR[0][4:]) and lib(1,0).K==BR[0][4])
def hand():      # names by hand
    r=A.pay(S,[],rb(32),ins=NA[:1],tin=[ca],tout=[(me,5)],n=3)[0]; f=r.f; c=r.fill(S)[1]; a=S.anchor(f.l); b=NET['BR'][0]; d=P0+BD[0]+le(3|2<<16,4)+le(f.vbal%2**64)+hl('fm',le(f.exp)+f.tp,1<<38|len(f.tp),32)+J(f.a)+J(f.cm[1:])+J(f.lam)
    return [f.m,c.hd[304:336],c.hd[144:208],BD[0]]==[hl('tx',d,len(d),32),Gr('nx',f.core+a[0]+a[2]),ca[1]+bytes(25)+b'\1',Gr('br',P0+Z32+bytes([0,0,0,0,1+Mq,len(b['K'])])+J(le(k,2) for k in b['K'])+J(le(b['rules'][k]) for k in RN)+bytes.fromhex(b['f0']+b['n0']))] and f.wid!=f.but(aps=f.aps[::-1]).wid
pos('m, nx, id, bd by hand',hand); is_('fee = floor','',lambda:fg(zr(zp(NZ[:1]),fee=H[0].f.floor))); pos('pool counts mints once',lambda:(lambda w:w.mine(mint=[dz.addr(4,rb(12))+(7,)]) and w.F.pool==w.P.pool==S.pool+7)(fork(W)))
wh=fork(W); [x.ut.update({tq(3,cob([(me,3)]))+le(S.t+1<<16,6):(me,3,0)}) for x in(wh.F,wh.P)]; RE or V('an id that is held (planted)','tr.new',lambda:fg(out=[(me,3)],w=wh),wh)
lgd=lambda f:dict(log=f,seals=X1); is_('more contents than forms','parse',lambda:fg(H[0],**lgd(lambda b:b[:-2]+b'\2\2'))); is_('order past the end','parse',lambda:fg(H[0],**lgd(lambda b:b[:3]+b'\1\1\0'+b[4:]))); is_('order too short','parse',lambda:fg(H[:2],**lgd(lambda b:b[:3]+b'\1\1\0'+b[4:])))
if Mq:
    O=merge(S,ob(H[:3])); o1=merge(S,ob(H[0]),ty=3); t0=O.tops[0]; K_=t0.s; edge('nodes','XN',lambda b:-2,'vcap.nodes',lambda:fg(O)); edge('weight','SCAP',lambda b:24,'vnode.S',lambda:fg(O)); edge('live depth','HCAP',lambda b:2,'vnode.live',lambda:fg(merge(S,O,ty=3))); edge('root depth','RCAP',lambda b:1,'vnode.dep',lambda:fg(merge(S,ob(H),levels=1)))
    at=lambda b,k:(lambda i:i+b[i]+5)(3+64*k); is_('node type','parse',lambda:fg(O,**lgd(lambda b:flip(b,at(b,8),6)))); is_('marks past the slots','parse',lambda:fg(o1,**lgd(lambda b:flip(b,at(b,6)+1,16)))); is_('a batch of eight for a one','parse',lambda:fg(node(S,ob(H[0]),K_[:1]),**lgd(lambda b:flip(b,at(b,8))))); is_('a batch of six for a four','parse',lambda:fg(o1,**lgd(lambda b:flip(b,at(b,6)))))
    nb=lambda f:lambda b:b[:515]+(lambda y:leb(len(y))+y)(f(b[516:516+b[515]]))+b[516+b[515]:]; is_('nonce bits cut','parse',lambda:fg(O,**lgd(nb(lambda y:y[:-1])))); is_('no zero bit','parse',lambda:fg(O,**lgd(nb(lambda y:b'\xff'*9)))); is_('256 ones','parse',lambda:fg(O,**lgd(nb(lambda y:b'\xff'*32+bytes(20))))); is_('255 ones','vnode',lambda:fg(O,**lgd(nb(lambda y:b'\xff'*31+b'\xfe'+bytes(20)))),'vlog')
    ex_=sum(P.nt[2][1])-8*P.ns+8; is_('one bit short','parse',lambda:fg(O,**lgd(nb(lambda y:le(2**((1-ex_)%8)-1<<8-(1-ex_)%8,1)+bytes((ex_-2)//8))))); is_('false stub in a slot','vderive',lambda:fg(O,seals=X1,col=sc(8,lambda b:flip(b,400))))
    if 'n' not in RE:
        def dd(t,p,ty=None):
            with off('vnode.list','vnode.pid'): b=fg(node(S,O,[t0,('D',t,p,rb(32),rb(16))],ty))
            return lambda:b
        is_('dead list 0','vnode.list',dd(0,8)); is_('dead node of 9','',dd(2,9)); is_('dead pair','',dd(4,8)); is_('dead list 5','vnode.list',dd(5,8))
        if len(BR[0])>6: is_('dead group two steps back','vnode.list',dd(1,8,10)); is_('dead pair two steps back','vnode.list',dd(4,8,10)); is_('dead node two steps back','',dd(2,9,10)); is_('dead group one step back','',dd(5,8,10)); is_('dead node one step on','vnode.list',dd(10,9,6))
        def deep(k):
            with off('vnode.live'),dial(HCAP=999):
                o=ob(H[0])
                for _ in range(k): o=node(S,o,o.tops,T1(P))
                return fg(o)
        is_('depth 98, cap off','',lambda:deep(98),'vnode.live'); is_('depth 99, cap off','parse',lambda:deep(99),'vnode.live')
        def q1():
            c=O.ct(S); x=Nd(t0.ty,0,t0.r[:1]+[r[:3]+(r[3]^1,) for r in t0.r[1:]],K_); x.body=pf.tok(1,P.noderec(x,[(P.leafrec(c[k]),8) if k else(None,0) for k in K_],1).name); return fg(Obj(O.fs,[t0.cut(lambda k:k==K_[0]),x.cut(lambda k:k!=K_[0])],O.x))
        V('one q_1, other later rounds','vnode.twice',q1)
