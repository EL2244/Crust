import pytest, itertools, random
from fractions import Fraction as Fr
import fuzz
from attacks import *
# Attacks that the extra rule of RECORD or BASE stops by itself, with the rejection expected.
STOPPED={}
if RECORD: STOPPED.update({n:('rej','block.repeat') for n in 'twin_note slotless_replay dup_txid twin_outputs direct_rearm mint_direct direct_consumer mint_rearm direct_covenant mac_replay'.split()})
if BASE: STOPPED['rebase']=('rej','ladder.w0')
@pytest.mark.parametrize('n',list(ATT))
def test_mutation(n):
    off=ATT[n][0]; guarded=run(n,off[1:])
    assert 'EXC' not in str(guarded) and guarded is not True   # with its check on, the attack does no harm
    assert run(n,off)==STOPPED.get(n,True)   # with the check off, it does harm unless it is listed above
def inv(s): assert not s.bad(); o=owed(s.L); assert all(s.L.st.pool[a]==o[a] for a in (Z,Y))
def multi(s,code,r,melt=False):
    """V sells 100 Y for 300 Z over the bus (code A: plain Z transfer)"""
    ro=bus.zero_share(CODES[code],2,r)
    if code==1: a=s.P([s.vn[0]],[Out(s.v,10**6+300)],[s.V.ak],melt=melt,rho=ro[0],code=1,base=1,k=2); b=s.P([s.an[0]],[Out(s.a,700)],[(s.ak,0,1)],melt=melt,rho=ro[1],code=1)
    else: a=s.P([s.vy],[Out(s.v,300),Out(s.v,400,Y)],[s.V.ak],melt=melt,rho=ro[0],code=code,base=1,k=2); b=s.P([s.an[0]],[Out(s.a,700),Out(s.a,100,Y)],[(s.ak,0,1)],melt=melt,rho=ro[1],code=code)
    t=Tx([a[0],b[0]]); s.V.approve(t,0,{0:a[1]}); return t,[a[1],b[1]]
@pytest.mark.parametrize('c',[1,2,3,4])
@pytest.mark.parametrize('melt',[0,1])
def test_bus(c,melt):
    s=W(); t,w=multi(s,c,random.Random(c),bool(melt)); st=s.pr(t,w)
    with pytest.raises(Reject): s.L.apply(Block([t],st[:1]))
    with pytest.raises(Reject): s.L.apply(Block([Tx(t.parts[:1])],st[:1]))
    if melt: m=Melter(s.L,[[t]],st); s.L.apply(Block([m.body],[(m.stamp,m.tree)],100))
    else: s.L.apply(Block([t],st,100))
    inv(s)
def test_ladder_no_reprove_and_txid():
    s=W(); t,w=s.vpay(base=10,k=5); g=merge(s.pr(t,w)+_g2(s)); i0,x0=t.ids()[2],t.wtxid(); d=leaves(g[1])[0]
    setlevel(t.parts[0],w[0],5); assert t.ids()[2]==i0 and t.wtxid()!=x0
    for j in (6,8):
        q=copy.deepcopy(t); q.parts[0].j=j
        with pytest.raises(Reject): s.L.apply(Block([q],[(g[0],prune(g[1],{d}))]))
    s.L.apply(Block([t],[(g[0],prune(g[1],{d}))],5660)); inv(s)
    n=[x for x in notes(s.L,s.V) if x.amt][0]; t,w=s.one([n],[Out(s.v,900000-5660)],[s.V.ak]); s.V.approve(t,0,{0:w[0]}); s.run(t,w); inv(s)
def _g2(s): return s.pr(*s.one([s.an[0]],[Out(s.a,1000)]))
def test_reprove_later_epoch_no_resign():
    s=W(); t,w=s.vpay(); i=t.ids()[2]; s.L.empty(11); reanchor(s.L,t.parts[0],w[0]); s.run(t,w); assert t.ids()[2]==i; inv(s)
def test_stamp_reuse_overlap_conflict_toll_trim():
    s=W(); T_=[s.vpay(i,base=1) for i in (0,1,2,0)]; st=[s.pr(*x)[0] for x in T_]; d=[x.root for x,_ in st]; o=Out(s.a,0)
    g1=merge(st,(o.cm(),7)); g2=merge(st[1:3])
    with pytest.raises(Reject): s.L.apply(Block([x for x,_ in T_],[g1]))
    s.L.apply(Block([T_[0][0],T_[1][0]],[(g1[0],prune(g1[1],{d[0]})),(g2[0],prune(g2[1],{d[1]}))],193)); inv(s)
    tr=trim(g1[1],[0],1); g3=aggregate(('trim',('use',g1[0]),g1[1],[0],1),2)
    s.L.apply(Block([T_[2][0]],[(g3,prune(tr,{d[2]}))],93)); inv(s)
    n=[x for x in notes(s.L,s.A) if x.mode==PUB]; assert [x.amt for x in n]==[7,7]; s.run(*s.one(n,[Out(s.a,14)])); inv(s)
def test_depth():
    s=W(); g=_g2(s)[0]
    for _ in range(Cfg.D): g=merge([g])
    with pytest.raises(Reject): merge([g])
def big(s,N=2048,c=64):
    t,w=s.one([s.vn[0]],[Out(s.v,10**6-N)]+[Out(s.v,1) for _ in range(N)],[s.V.ak]); s.V.approve(t,0,{0:w[0]}); s.run(t,w)
    n=[x for x in notes(s.L,s.V) if x.v==1]; m=N//c; ro=bus.zero_share(CODES[3],m,random.Random(1),[(i,i+1) for i in range(m-1)])
    l=[s.P(n[i*c:i*c+c],[Out(s.v,N if i==j==0 else 0) for j in range(c-(i==m-1))],[(s.V.ak,m-1 if i==0 else -1,0)],rho=ro[i],code=3,base=(i==0)*5) for i in range(m)]
    t=Tx([p for p,_ in l]); k=len(SIGS); s.V.approve(t,0,dict(enumerate(w for _,w in l))); assert len(SIGS)==k+1
    return t,merge(proveall(s.L,t,[w for _,w in l]))
def test_4095():
    s=W(); t,g=big(s); assert sum(p.sigma+len(p.cms) for p in t.parts)==4095; s.L.apply(Block([t],[g],500)); inv(s)
def test_mempool():
    s=W(); mp=Mempool(s.L); t,w=s.vpay(base=1,k=2); st=s.pr(t,w); bad=[(Stamp(0,st[0][0].root,rb()),st[0][1])]
    assert not mp.add(t,bad) and not mp.add(t,bad) and mp.verified==1 and mp.add(t,st) and not mp.add(t,s.pr(t,w)) and mp.verified==2
    h=copy.deepcopy(t); setlevel(h.parts[0],w[0],2); assert mp.add(h,st) and not mp.add(t,st)
def test_wire():
    s=W(); t,w=multi(s,3,random.Random(1)); s.pr(t,w); q=s.P([s.vy],[Out(s.v,1)],ports=[Port(-1,{})],pub={Y:-4,Z:3},exp=True,kappas=[rb(),rb()])[0]
    for p in t.parts+[q,s.vpay()[0].parts[0]]:
        b=ser(p,9); assert de(b,9,p.expiry)==p
        for x in (b[:-1],b+b'0'):
            with pytest.raises(Reject): de(x,9,0)
# ---- exhaustive small parameters
def worst(c,vec):
    k=Counter(c.phi(g,vec) for g in c.gammas()); return Fr(max(k.values()),len(c.gammas()))
def test_eps():
    for s_,b in ((1,3),(3,4),(4,5)): assert max(worst(bus.A(s_+b),{0:d}) for d in range(1-2**b,2**b) if d)==Fr(1,2**(s_+1))
    assert worst(bus.A(6),{0:64})==1
    c=bus.B(61)
    for it in itertools.combinations(range(0,32,5),3):
        for d in itertools.product((-30,-1,0,1,2,17),repeat=3):
            if any(d): assert worst(c,dict(zip(it,d)))<=Fr(sum(x!=0 for x in d),len(c.gammas()))
    c=bus.C(6,0b1000011)
    for it in itertools.combinations(range(0,32,7),2):
        for d in itertools.product(range(-9,10),repeat=2):
            if any(d): assert worst(c,dict(zip(it,d)))<=Fr(sum(map(abs,d)),32)
    assert worst(c,{0:63})==1    # amounts must be bounded: in GF(64), every nonzero element to the power 63 is 1
    q=16   # D with ideal coefficients: exhaustive over the table, s=1,b=3
    assert max(max(Counter((d[0]*x+d[1]*y)%q for x in range(q) for y in range(q)).values()) for d in itertools.product(range(-7,8),repeat=2) if any(d))==q*q//4
def test_zero_share():
    m=4; E_=list(itertools.combinations(range(m),2))
    for c in (bus.A(1),bus.C(2,0b111)):
        G=list(c.elems())
        for mask in range(64):
            ed=[e for i,e in enumerate(E_) if mask>>i&1]
            for cor in ((),(0,),(1,2)):
                hon=[i for i in range(m) if i not in cor]; he=[e for e in ed if not set(e)&set(cor)]; comp={i:{i} for i in hon}
                for i,j in he:
                    x=comp[i]|comp[j]
                    for k in x: comp[k]=x
                cs={frozenset(x) for x in comp.values()}; k=Counter()
                for rs in itertools.product(G,repeat=len(he)):
                    ro={i:c.zero for i in hon}
                    for (i,j),r in zip(he,rs): ro[i]=c.add(ro[i],r); ro[j]=c.add(ro[j],c.neg(r))
                    assert all(bus.total(c,[ro[i] for i in y])==c.zero for y in cs); k[tuple(ro.values())]+=1
                assert len(set(k.values()))==1 and len(k)==len(G)**(len(hon)-len(cs))
def test_mask_reuse_leaks():
    s=W(); t,w=multi(s,1,random.Random(2)); s.pr(t,w); z,g=t.parts[0].z,t.stmts([b'']*2)[0].g
    t.parts[1].expiry-=1; s.V.approve(t,0,{0:w[0]}); s.pr(t,w); z2,g2=t.parts[0].z,t.stmts([b'']*2)[0].g; q=CODES[1].q
    assert [v for v in range(-999,999) if (g-g2)*v%q==(z-z2)%q]==[-300]
def test_wallet_local_masks_reveal_groups():
    c=bus.A(); r=random.Random(1); z=[]
    for i in range(6): ro=bus.zero_share(c,3,r); z+=[c.add(x,c.phi(77,{0:v})) for x,v in zip(ro,(5,-2,-3))]
    assert [k for k in itertools.combinations(range(18),3) if sum(z[i] for i in k)%c.q==0]==[(3*i,3*i+1,3*i+2) for i in range(6)]
def test_split_view_and_lock():
    c=bus.A(); r=random.Random(1); ro=bus.zero_share(c,2,r); g=[c.rand(r),c.rand(r)]; tot=(ro[0]+g[0]*41+ro[1]+g[1]*-17)%c.q
    assert [(a,b) for a in range(-50,50) for b in range(-50,50) if (g[0]*a+g[1]*b)%c.q==tot]==[(41,-17)]   # attack without lock
    m=4; sd={frozenset(e):r.random() for e in itertools.combinations(range(m),2)}; F=lambda i,j,t,v:bus._h(sd[frozenset((i,j))],t,v)
    for hon in ((0,1),(0,1,2),(0,1,2,3)):
        for views in itertools.product('ab',repeat=len(hon)):
            V=dict(zip(hon,views)); rel={F(i,j,j,V[i]) for i in hon for j in range(m) if j!=i}
            op=[all(F(i,j,i,V[i]) in rel for j in hon if j!=i) for i in hon]
            assert all(op) if len(set(views))==1 else not any(op)
def test_preprocessed():
    p=2**130-5; r=random.Random(1); c=bus.B(p); mu=list(zip(bus.zero_share(c,3,r),bus.zero_share(c,3,r))); ro=bus.zero_share(c,3,r)
    g=bus.pre_gamma([bus.pre_commit(i,mu[i],ro[i]) for i in range(3)],p); on_=lambda n,mu:[bus.pre_online(p,g,n[i],mu[i],ro[i]) for i in range(3)]
    assert bus.pre_verify(p,on_([(5,-1),(-2,0),(-3,1)],mu)) and not bus.pre_verify(p,on_([(5,-1),(-2,0),(-4,1)],mu))
    assert not bus.pre_verify(p,on_([(5,-1),(-2,0),(-4,1)],mu[:2]+[(mu[2][0]+1,mu[2][1])]))
    ms=on_([(5,-1),(-2,0),(-3,2)],mu); assert not bus.pre_verify(p,ms[:2]+[(ms[2][0][:1],ms[2][1])])   # a short vector hides no column
    p=31; assert max(sum((g*a+g*g*b+c_)%p==0 for g in range(p)) for a in range(p) for b in range(p) for c_ in range(p) if a or b)==2
    # each party must commit to one mask: if 130 parties may each pick rho in {0,2^i} after seeing gamma, they can write -gamma in binary
    p=2**130-5; g=r.randrange(p); t=-g%p
    ms=[bus.pre_online(p,g,(-1,),(1,),0)]+[bus.pre_online(p,g,(0,),(0,),t&(1<<i)) for i in range(130)]
    assert bus.pre_verify(p,ms)
@pytest.mark.parametrize('i',range(20))
def test_fuzz(i): fuzz.fuzz(i)
def test_hostile_inner_melter():   # outer survives by dropping H_sub whole
    import attacks as a
    s=W(); t,i=a._in(s); q,w=s.vpay(melt=True); m=Melter(s.L,[i,[q]],s.pr(q,w)); s.run(*s.one([s.an[0]],[Out(s.a,1000)]))
    with pytest.raises(Reject): s.L.apply(Block([m.body],[m.g]))
    s.L.apply(Block([m.drop([0])],[m.g])); inv(s)
def test_two_solo_phi_makers():
    s=W(); a=s.one([s.vy],[Out(s.v,300)],[s.V.ak],pub={Y:500,Z:-300},solo=True,code=2); s.V.approve(a[0],0,{0:a[1][0]}); b=s.one([s.an[0]],[Out(s.a,700),Out(s.a,500,Y)],pub={Y:-500,Z:300},solo=True,code=3)
    s.L.apply(Block([Tx(b[0].parts+a[0].parts)],s.pr(*a)+s.pr(*b))); inv(s)
