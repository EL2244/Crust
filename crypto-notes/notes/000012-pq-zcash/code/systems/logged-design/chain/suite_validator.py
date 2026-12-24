# rules of V
fg=lambda *L,w=W,**k:forge(w.F,L,**k); zr=lambda p,ed=None,w=W,**k:zrel(Zh,p,w.F,ed,**k); x_=lambda r,**k:Rel(r.f.but(**k),r.b,r.ab); me=dz.tkey(4); NOSEAL=dict(also=('vseal',))
V('expired','vform.exp',lambda:fg(zr(zp(NZ[:1],exp=S.t-1)))); pos('twin: last height',lambda:good(W,zr(zp(NZ[:1],exp=S.t)))); V('R below its least','vform.R',lambda:fg(zr(zp(NZ[:1],n=4,R=1))),lb='ln'); V('R above C','vform.R16',lambda:fg(zr(zp(NZ[:1]),lambda f,X:f.but(R=2),fee=4000)),lb='ln')
V('fee under the floor','vform.floor',lambda:fg(zr(zp(NZ[:1]),fee=H[0].f.floor-1))); V('vbal 2^51','vform.vb',lambda:fg(zr(zp([],[(to(dz),LIM-1,b'')],tin=czb))),lb='ln'); V('anchor too old','vanchor.life',lambda:fg(zr(zp(NZ[:1]),l=S.t-LA))); pos('twin: last block of an anchor',lambda:good(W,zr(zp(NZ[:1]),l=S.t-LA+1)))
V('anchor ahead','',lambda:fg(H[0],col=lambda c:c.__setitem__(1,le(num(c[1][:2])+2,2)+c[1][2:]))); V('spent this era','vname.0',lambda:fg(zr(zp([now])))); V('spent, p = 1','vname.0',lambda:fg(zr(zp([now],w=W1),w=W1),w=W1),W1); V('spent, past the seam','vname.0',lambda:fg(zr(zp([now],w=W2),w=W2),w=W2),W2)
W3=fork(W2); W3.mine([ob(zr(zp(NZ[:1],w=W2),w=W2))]); V('spent past the seam, old anchor','vname.1',lambda:fg(zr(zp(NZ[:1],w=W3),w=W3,l=W2.F.t-3),w=W3),W3)
V('two forms, one note','vname.blk',lambda:fg([zr(zp(NZ[:1])),zr(zp(NZ[:1]))])); V('one note twice in a group','vname.blk',lambda:fg(zr(zp(NZ[:1]*2)))); V('one note in two groups','vname.blk',lambda:fg(zr(zp(NZ[:1]*2+NZ[1:3])))); W4=till(fork(W2),LAG+1)
V('one note on two eras, one block','vname.blk',lambda:fg([zr(zp(NZ[:1],w=W4),w=W4),zr(zp(NZ[:1],w=W4),w=W4,l=W2.F.t-1)],w=W4),W4); V('a form twice','',lambda:fg(H[0],fs=[H[0].f]*2)); V('a form and its bump','vname.blk',lambda:fg([H[0],A.release(HP[0][1],A.prove(HP[0][1],S,rb(32),fee=4000))]))
def wrongfile(): w=fork(W2); w.mine([ob(zr(zp(NZ[:1],w=w),w=w))]); till(w,LAG+2); return tr(w,fg(zr(zp(NZ[:1],w=w),w=w),w=w))
Pv('the name of the wrong era filed','vname.file',wrongfile)
V('coin twice','tr.once',lambda:fg([zr(zp([],tin=[cz])),zr(zp([],tin=[cz]))])); V('coin twice in a form','tr.once',lambda:fg(zr(zp([],tin=[cz,cz])))); V('coin of another','tr.aw',lambda:fg(zr(zp([],tin=[ca])))); V('signature of another m','tr.sig',lambda:fg(zr(zp([],tin=[ca]),ts=A.ask(A.plan(S,[],rb(32),ins=[],tin=[ca])).ts)))
V('coin value raised','tr.bal',lambda:fg(zr(zp([],tin=[cz[:2]+(V0*2,)])))); V('vbal with no coin','tr.bal',lambda:fg(zr(zp([],tin=[cz]),lambda f,X:refit(f.but(tp=b''),X),ts=[]))); V('no such coin','',lambda:fg(zr(zp([],tin=[(4,rb(38),V0)]))))
V('room','vcap.room',lambda:fg(H[:2]),ROOM=4); V('groups','vcap.groups',lambda:fg([zr(zp(NZ[i:i+1],n=3)) for i in(0,1)]),ROOM=7); V('bytes','vcap.bytes',lambda:fg(H[0]),BCAP=999); V('seals','vcap.seals',lambda:fg(*H[:2]),NSEAL=1); V('junk signatures on a form with no tp','',lambda:(lambda r:fg(Rel(r.f.but(ts=[b'\1'*32]),r.b,r.ab)))(zr(zp(NZ[:1]),fee=3000))); V('items a seal','vseal.n',lambda:fg(H[:2]),NIT=1); V('time','vcap.time',lambda:fg(H[:2]),TCAP=999); mt=lambda v,k=1:[dz.addr(4,rb(12))+(v,)]*k
def mroom(): w=fork(W); w.mine(mint=mt(1,3)); w.mine(n=MD-1); V('room counts mints','vcap.room',lambda:fg(H[0],w=w),w,ROOM=5)
mroom(); V('coinbase + 1','vsum.cb',lambda:fg(H[0],to=me,more=1)); pos('twin: coinbase exact',lambda:good(W,H[0],to=me,mint=mt(5,3))); V('floors kept','vsum.burn',lambda:fg(H[0],to=me)); V('further mints free','vsum.mint',lambda:fg(to=me,mint=mt(0,2))); V('mint of 2^51','vsum.mv',lambda:fg(mint=mt(LIM))); V('mints past the subsidy','vsum.cb',lambda:fg(mint=mt(LIM-1,5)))
V('burns above income','vsum.cb',lambda:fg(H[0],mint=mt(0,3)),SUB=9); V('1,025 mints','',lambda:fg(mint=mt(0,1025)))
V('pool below 0','vsum.pool',lambda:fg(x_(H[0],vbal=S.pool,tp=tpb([],[(me,S.pool)]),fee=9999),seals=[b'x']),**NOSEAL)
for n,i in('rt',36),('nr',100),('zid',132),('col',132+32*P.Q):
    if n!='zid' or P.Q: V('header '+n,'vhead.'+n,lambda:fg(H[0],hdr=lambda b:flip(b,i)))
V('parent','',lambda:fg(H[0],hdr=lambda b:flip(b,9))); V('height','',lambda:fg(H[0],hdr=lambda b:flip(b,0))); hb=lambda c,m,e:c.__setitem__(1,le(num(c[1][:9])|m,9)+e+c[1][9:])
V('long header for n 2','canon',lambda:fg(H[0],col=lambda c:hb(c,3<<66,le(2,2)))); V('flag with vbal 0','canon',lambda:fg(H[0],col=lambda c:hb(c,1<<70,bytes(7)))); V('flag with expiry 0','canon',lambda:fg(H[0],col=lambda c:hb(c,1<<68,bytes(4)))); V('flag with empty tp','canon',lambda:fg(H[0],col=lambda c:hb(c,1<<69,b'\0'))); V('unused bit','',lambda:fg(H[0],col=lambda c:hb(c,1<<71,b'')))
V('long length','',lambda:fg(H[0],col=lambda c:c.__setitem__(1,c[1][:9]+bytes([c[1][9]|128,0])+c[1][10:])))
for i in range(12): V('a byte more in column %d'%i,'',lambda:fg(H[0],col=lambda c:c.__setitem__(i,c[i]+b'\0')))
V('log with no form','',lambda:fg(log=lambda b:bytes(5))); V('an empty list','',lambda:fg(H[0],Obj({},[],{}),seals=[seal(S,ob(H[0]),S.t),b'x']),**NOSEAL)
bad=zr(zp(NZ[:1]),lambda f,X:(X[0]['vo'].__setitem__(1,50),refit(f,X))[1]); V('a form with no item','vcover.all',lambda:fg(H[0],fs=[H[0].f,bad.f])); V('a group with no item','vcover.all',lambda:fg((lambda o:Obj(o.fs,o.tops[:1],o.x))(ob(G4)))); V('an item twice','vcover.once',lambda:fg(H[0],H[0]))
thief=zrel(A,A.plan(S,[(to(dz),9,b'')],rb(32),ins=NA[:1]),S,own=()); V('content without its approval','vcover.ap',lambda:fg(thief),lb='n'); V('junk seal','vseal',lambda:fg(bad,seals=[b'x'])); sl=lambda o,j=0,w=W:seal(w.F,ob(o),w.F.t,j)
V('seal of another list','vseal',lambda:fg(bad,seals=[sl(H[0])])); V('seals swapped','vseal',lambda:fg(*H[:2],seals=[sl(H[1]),sl(H[0],1)])); V('seal of a shorter list','vseal',lambda:fg([H[0],bad],seals=[sl(H[0])])); V('seal of a longer list','vseal',lambda:fg(H[0],seals=[sl(H[:2])])); s0=sl(H[0]); f1=H[1].f
for k,v in dict(stubs=f1.stubs,aps=f1.aps,a=f1.a,cm=[H[0].f.cm[0],f1.cm[1]],nf=f1.nf,parts=f1.parts,fee=4000,l=f1.l-1,exp=99999).items(): V('sealed form, %s moved'%k,'vseal',lambda:fg(x_(H[0],**dict({'fee':4000} if k=='exp' else {},**{k:v})),seals=[s0])); V('%s moved, closed anew'%k,'',lambda:fg(x_(H[0],**dict({'fee':4000} if k=='exp' else {},**{k:v}))))
V('change cm moved','',lambda:fg(x_(H[0],cm=[f1.cm[0],H[0].f.cm[1]]))); V('bodies swapped','',lambda:fg(Rel(H[0].f,H[1].b,H[0].ab))); V('approval bodies swapped','',lambda:fg(Rel(H[0].f,H[0].b,H[1].ab))); V('groups swapped','',lambda:fg(Rel(G4.f,G4.b[::-1],G4.ab))); V('groups and approvals swapped','',lambda:fg(Rel(G4.f.but(aps=G4.f.aps[::-1]),G4.b[::-1],G4.ab[::-1])))
V('a group cut out of its ring','',lambda:fg(Rel(G6.f.but(n=4,a=G6.f.a[:2],cm=G6.f.cm[:4],parts=G6.f.parts[:4],nf=[G6.f.nf[0][:4]],stubs=G6.f.stubs[:(1>>P.sd)+1]),G6.b[:2],G6.ab))); Wn=fork(W); Wn.mine(); pos("an orphan's seal serves",lambda:good(Wn,H[0],seals=[s0]))
if P.Q: V('a node in Q','q.full',lambda:fg(merge(S,ob(H[:2]))),lb='s')
else:
    nd=lambda L,**k:(lambda o:node(S,o,o.tops,**k))(ob(L)); O=nd(H[:3]); t0=O.tops[0]; K_=t0.s; re_=lambda o,T,*r:(lambda u:Obj(u.fs,T+u.tops[len(o.tops):],u.x))(join([o,*r])); dup=lambda t,**k:Nd(**dict(dict(ty=t.ty,om=t.om,r=t.r,sl=t.s,body=t.body,inf=t.inf),**k)); so_=sl(O); X1=[b'x']
    V('full and in a slot','vcover.once',lambda:fg(O,H[0])); V('in two slots','vcover.once',lambda:fg(O,nd([H[0],H[3]]))); V('no head items','vcover.head',lambda:fg(O))
    def untied():
        r=zr(zp([now]),lambda f,X:f.but(nf=[[name(rb(64)),name(rb(64))]]))
        with off('t.y0'): return fg(nd([r,H[0]]))
    V('untied leaf under a node, head left out','vcover.head',untied,lb='' if 'n' in RE else 'l'); V('head moved onto its own seal','',lambda:fg(O,mv=[(0,0)],seals=[so_])); V('head of a full item','',lambda:fg(O,H[4],mv=[(3,0)],seals=X1*2),**NOSEAL); V('head moves unsorted','vlog',lambda:fg(O,H[4],mv=[(1,1),(0,1)])); V('head moved, old seals','vseal',lambda:fg(O,H[4],mv=[(0,1)],seals=[so_,sl(H[4],1)]))
    V('heads swapped','',lambda:fg(Obj(O.fs,O.tops,{K_[0]:O.x[K_[1]],K_[1]:O.x[K_[0]],K_[2]:O.x[K_[2]]}))); V('top body of another node','',lambda:fg(re_(O,[dup(t0,body=nd(H[3:5]).tops[0].body)]))); V('full list under a seal of heads','vseal',lambda:fg(H[:3],seals=[so_]))
    kb=ob(bad).tops[0]; sub=lambda sl_,*r:(lambda u:Obj(u.fs,[dup(t0,sl=sl_)],{k:v for k,v in u.x.items() if type(v) is bytes}))(join([O,*r])); dead=lambda i,**k:tuple(dict(zip('dtpnv',('D',)+t0.inf[i]),**k).values())
    V('another form in a slot','',lambda:fg(sub([kb]+K_[1:],bad),seals=X1),**NOSEAL); V('a form in the void slot','',lambda:fg(sub(K_[:3]+[kb],bad),seals=X1),**NOSEAL); V('slots swapped','',lambda:fg(sub([K_[1],K_[0]]+K_[2:]),seals=X1),**NOSEAL); V('live slot marked void','',lambda:fg(sub([None]+K_[1:]),seals=X1),**NOSEAL)
    pos('twin: cut',lambda:good(W,sub([dead(0)]+K_[1:]))); V('cut after sealing','vseal',lambda:fg(sub([dead(0)]+K_[1:]),seals=[so_])); V('dead slot, its form kept','vcover.all',lambda:fg(sub([dead(0)]+K_[1:]),fs=O.forms())); V('void marked dead','',lambda:fg(sub(K_[:3]+[dead(0)]),seals=X1),**NOSEAL)
    for k,v in dict(t=1,p=9,n=rb(32),v=rb(16)).items(): V('dead slot, field %s moved'%k,'',lambda:fg(sub([dead(0,**{k:v})]+K_[1:])))
    for i in range(len(t0.r)):
        for j,n in enumerate(('depth','root','place','nonce')): V('node round %d, %s moved'%(i,n),'',lambda:fg(re_(O,[dup(t0,r=[r if a!=i else r[:j]+(flip(r[1],7) if j==1 else r[j]+(1<<P.ns*(j>2)),)+r[j+1:] for a,r in enumerate(t0.r)])]),seals=[so_])) if i%3==j%3 else 0
    V('om moved','',lambda:fg(re_(O,[dup(t0,om=flip(t0.om,0))]),seals=X1),**NOSEAL); V('a node with nothing live','vnode.below',lambda:fg(re_(ob(H[3]),[dup(t0,sl=[dead(0),dead(1),dead(2),None])]+ob(H[3]).tops)),lb='n'); V('a node twice, cut two ways','vnode.twice',lambda:fg(re_(O,[t0.cut(lambda k:k==K_[0]),t0.cut(lambda k:k!=K_[0])])))
    V('weight cap','vnode.S',lambda:fg(O),SCAP=23); V('live depth','vnode.live',lambda:fg(nd(O,ty=T1(P))),HCAP=1); V('root depth','vnode.dep',lambda:fg(merge(S,ob(H),levels=1)),RCAP=0); V('false child under a node','',lambda:fg(nd(re_(O,[dup(t0,body=nd(H[3:5]).tops[0].body)]))))
    if 'n' not in RE:
        for n,d in('light dead content',(1,7)),('heavy dead content',(1,9)),('light dead node',(T4(P),8)): V(n,'vnode.pid',lambda:fg(node(S,ob(H[0]),[K_[0],('D',*d,rb(32),rb(16))])))
        V('dead weight past the cap','vnode.S',lambda:fg(node(S,ob(H[0]),[K_[0],('D',T4(P),SCAP-7,rb(32),rb(16))]))); V('dead list not admitted','vnode.list',lambda:fg(node(S,ob(H[0]),[K_[0],('D',77,8,rb(32),rb(16))])))
        def far(k=0): x=dup(t0,r=[(i&k,r[1],1-k,r[3]) for i,r in enumerate(t0.r)]); c=O.ct(S); x.body=pf.tok(1,P.noderec(x,[(P.leafrec(c[k]),8) if k else(None,0) for k in x.s],1).name); return fg(re_(O,[x]))
        V('place past the depth','vnode.pl',far); V('two root depths in a node','vnode.one',lambda:far(1))
        def deep(o,k):
            for _ in range(k): o=merge(S,o,ty=T1(P),batch=1)
            return o
        V('129 tops','vcap.tops',lambda:fg(deep(ob(zr(zp(NZ[:1],n=258))),1))); V('depth 17','vnode.live',lambda:fg(nd(deep(ob(H[0]),16),ty=T1(P)))); pos('twin: depth 16',lambda:good(W,deep(ob(H[0]),16))); V('nodes','vcap.nodes',lambda:fg(deep(ob(zr(zp(NZ[:1],n=36))),16)))
    V('unused root','vlog',lambda:fg(O,log=lambda b:b'\1\2'+b[2:515]+b'\x10'+rb(64)+b[515:])); V('root listed twice','vlog',lambda:fg(O,log=lambda b:b'\1\2'+b[2:515]*2+b[515:])); pq=lambda b:516+b[515]
    V('explicit identity order','vlog',lambda:fg(O,log=lambda b:b[:pq(b)]+b'\3\0\0\1\0\2\0'+b[pq(b)+1:])); V('unused nonce byte','vlog',lambda:fg(O,log=lambda b:b[:515]+bytes([b[515]+1])+b[516:pq(b)]+b'\0'+b[pq(b):])); V('pointers by round for a batch','vlog',lambda:fg(O,log=lambda b:(lambda i:b[:i]+bytes([b[i]|128])+b[i+1:-2]+J(bytes([k,0]) for k in range(8)))(pq(b)+4)))
def flips():
    L_=[(lambda o:o.cut(lambda f:f is H[1].f))(merge(S,ob(H[:5]+[G4]))),H[5]] if Mq else[H[:2],G4]; L_.append(zr(zp([],tin=[cz],exp=99999))); raw=fg(*L_); assert not tr(W,raw); B_=Blk(raw); k=ev('FL',40 if RE else 1500); tk=[]
    for i in range(k):
        j=i%11+1; j-=not B_.col[j]; p=rnd.randrange(len(B_.col[j])); m=1<<rnd.randrange(8); c=list(B_.col); c[j]=flip(c[j],p,m); n=132+32*P.Q
        with off('vhead.rt','vhead.zid'): tk+=[(j,p,m)]*(not tr(W,raw[:n]+cdg(c)+J(leb(len(x))+x for x in c)))
        tk+=[i]*(not tr(W,flip(raw,rnd.randrange(len(raw)),m)))
    print('flips',2*k,'taken',tk); return not tk
pos('byte flips of a block, header remade or not',flips)
# refusals that have no switch (the verdict is named), the time terms by hand
sc=lambda j,f:lambda c:c.__setitem__(j,f(c[j])); why_=lambda w,**k:tr(W,fg(H[0],**k))==w
pos('n = 1 does not parse',lambda:why_('parse',col=sc(1,lambda b:b[:8]+bytes([b[8]|12])+le(1,2)+b[9:]))); pos('an empty tp does not parse',lambda:why_('parse',col=lambda c:(sc(1,lambda b:b[:8]+bytes([b[8]|32,3])+b[9:])(c),sc(7,lambda b:bytes(3))(c))))
pos('a seal or log with no form',lambda:tr(W,fg(seals=[b'x']))==tr(W,fg(seals=[],log=lambda b:bytes(5)))=='parse' and not tr(W,fg())); pos('p edge',lambda:[pb(l) for l in(E-LA,E-LA+1,E+LAG-1,E+LAG)]==[0,1,1,0] and [ix(l) for l in(E+LAG-1,E+LAG)]==[0,1])
def colr(): v=Cols(); [v.add(Cols.serve(x.B)) for x in S.b]; b=fg(H[0],col=sc(3,lambda b:flip(b,0))); return why(v.add,Cols.serve(Blk(b)))=='root' and not why(v.add,Cols.serve(Blk(fg(H[0]))))
def und(): w=till(fork(W),E-1); a=copy.deepcopy((w.P.R,w.P.N,w.P.W)); w.mine([ob(ap(0,w)[0])]); w.mine(n=2); b=w.P.N[-1]; w.back(3); c=a==(w.P.R,w.P.N,w.P.W); w.mine(n=LAG+2); return c and w.P.N[-1]!=b
def tms():
    T_=ix(H[0].f.l); q=lambda d:-(-T_//d); t=lambda *L:valid(S,fg(*L))[0].tm; r=ap(7,n=6)[0]      # one top a file here
    a=[t(H[0])==500+8500+q(17)+5500+q(32),t(H[:3])==3*800+13500+q(32)+q(40),t(r)==1350+3*(8500+q(17))+5500+q(32),t(H[0],H[1])==2*t(H[0])]
    if Mq: o=merge(S,ob(H[:5])); a+=[t(o)==2500+13500+2*(700+q(110)),t(node(S,o,o.tops,T1(P)))==t(o)+400]
    with dial(TCAP=t(H[0])): a+=[not tr(W,fg(H[0])),tr(W,fg(r))=='vcap.time']
    return T_>0 and all(a) or a
pos('a false column under a true digest',colr); pos('undo across the close of an era',und); pos('the time terms',tms)
if Mq: pos('head moves out of range or twice',lambda:[tr(W,fg(O,H[4],seals=X1*2,mv=m)) for m in([(9,1)],[(0,2)],[(0,1),(0,1)])]==['vcover']*3)
