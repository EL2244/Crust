# properties, key-reveal table and mutants. usage: properties.py [walks]
from model import *
STAT=dict(steps=0,mined=0,dropped=0,reanch=0)
def walk(z,steps=60):
    us,C=setup(2,True,z); C.mine(); C.mine(); hs=[Host(u) for u in us for _ in(0,1)]; pool=[]
    for _ in range(steps):
        h=R.choice(hs); a=R.random(); STAT['steps']+=1
        if a<.45:
            Cv=C.fork(R.choice([0,0,0,1])); ns=[n for n in h.view(Cv) if n['lam'] not in h.D['locks']]; R.shuffle(ns); ns=ns[:R.choice([0,1,1,2,3])]
            xs=[] if ns or h.u.A.t>1 else[C.x(500)]
            for x in xs: Cv.utxo[x]=500
            if bal(ns)+500*len(xs)<200: continue
            h.past.append(h.disk()); t=send(h.u,Cv,ns,[to(R.choice(us),50,keep=R.random()<.5,i=R.randrange(2)) for _ in range(R.choice([0,1,1,2,3]))],xin=xs,z=z,host=h); h.D['locks']|={n['lam'] for n in ns}
            if R.random()<.8: pool.append(t)
            else: STAT['dropped']+=1
        elif a<.7:
            if pool and R.random()<.4: i=R.randrange(len(pool)); pool[i]=dict(pool[i],h=len(C.b)-1,hb=C.b[-1]['h']); STAT['reanch']+=1
            R.shuffle(pool); fr=[t for t in pool if t['xin'] and t['xin'][0] in C.utxo and t['h']<len(C.b) and C.b[t['h']]['h']==t['hb'] and len(C.b)-t['h']<=LIFE and t['h']+LIFE<=t['sc'][0][2]]
            ok=C.mine(pool,C.mk(us[1].A,[to(R.choice(us),700,keep=R.random()<.5,i=1)],z) if a<.55 else()); STAT['mined']+=len(ok); assert all(any(t is o for o in ok) for t in fr),'blocked'
        elif a<.78: h.D=dict(cache={},locks=set(),ctr=0)
        elif a<.86: h.D=R.choice([g for g in hs if g.u is h.u]).disk()
        elif a<.94:
            if h.past: h.D=R.choice(h.past); h.D=h.disk()
        else: C=C.fork(R.choice([1,2])); C.mine(R.sample(pool,len(pool)//2)); C.mine()
        assert bal(h.view(C))==truth(h.u.A,C),'balance'
    mined=[t for b in C.b for t in b['tx']]; mf=[l[f] for b in C.b for l in b['lv'] if l['mode'] for f in('N','c','out','cm','mem')]; assert norep(mined) and len(mf)==len(set(mf)),'repeat'
    for u in us:
        assert bal(unspent(u.A,C,scan(u.A,C,True)))==truth(u.A,C),'scan'
        for b in C.b:
            for l in b['lv']:
                if not l['mode'] and l['j']: a=[w['o']['cm'] for w in l['tx']['W']].index(l['cm']); p=l['tx']['op'][a]; assert bool(believe(u.A,C,l))==(l['tx']['W'][a]['nk']==u.A.nk and p[0]=='pay' and not p[4]),'believe'
    for u in us:
        for n in u.notes(C): assert C.mine([send(u,C,[n],[],xin=[C.x(40)],xout=[('t',n['val'])])]),'unspendable'
def walks():
    for z in(None,ZC):
        for _ in range(NW): walk(z)
    assert all(len(v)==1 for v in PADS.values()),'pad'
def clones():
    for z in(None,ZC):
        (a,b,c),C=setup(); ns=a.notes(C)
        for keep in(0,1):
            D=C.fork(0); ts=[send(a,D,[n],[to(b,50,keep=keep)],z=z,host=Host(a)) for n in ns[:2]]+[send(a,D,[],[to(b,50,keep=keep)],xin=[D.x(500)],z=z,host=Host(a)) for _ in(0,1)]
            assert len(D.mine(ts))==4 and norep(ts)
def retries(): # retry shares only real nf (two real inputs: both labels keep nf)
    (a,b,c),C=setup(); n=a.notes(C)[:2]; s={nfof(a.A.nk,a.A.pol,x) for x in n}
    for z in(None,ZC):
        for keep in(0,1):
            t0=send(a,C,n,[to(b,50,keep=keep)],z=z,xout=[('t',5)])
            for p,k in((to(b,50,'yo',keep),{}),(to(c,50,keep=keep),{}),(to(b,50,keep=keep,i=1),{}),(to(b,60,keep=keep),{}),(to(b,50,keep=keep),dict(D=30)),(to(b,50,keep=1-keep),{}),(to(b,50,keep=keep),dict(xout=[('u',5)]))):
                assert set(fields(t0))&set(fields(send(a,C,n,[p],z=z,**dict(dict(xout=[('t',5)]),**k))))==s
    assert fields(send(a,C,n,[to(b,50)],z=ZC))==fields(send(a,C,n,[to(b,50)],z=ZC))
    t0=send(a,C,n,[to(b,50)],z=ZC,D=30); C.mine(); assert set(fields(t0))&set(fields(send(a,C,n,[to(b,50)],z=ZC,D=30)))==s
def pads():
    (a,b,c),C=setup(); n=a.notes(C)[:1]; N=rb(24)
    for p in(to(b,50),to(b,60),to(c,50)): send(a,C,n,[p],N=N)
    assert all(len(v)==1 for v in PADS.values())
def copies(): # copy under fresh nf with forged proof
    (a,b,c),C=setup(); t=send(a,C,a.notes(C)[:1],[to(b,50)]); C.mine([t]); v=bal(b.notes(C)),bal(a.notes(C))
    f=dict(t,forged=1,cells=[dict(t['cells'][0],nf=[rb(),rb()])]); assert C.mine([f],[dict(C.b[1]['lv'][1])]) and v==(bal(b.notes(C)),bal(a.notes(C)))
    assert 'no_reenc' in MUT or not any(Dec(did(1),b.A.ivk.dt,l['c'],l['ad']) for l in C.b[-1]['lv'] if 'c' in l),'Dec reacts'
def splices():
    (a,b,c),C=setup(); p0=b.ad[0]; draw=lambda same:next(p for p in iter(b.A.ivk.addr,0) if(p[4]==p0[4])==same); p1,p2=draw(True),draw(False)
    for n,p,e in zip(c.notes(C),(p1,p1,p2),((*p0[2:],None),(*p0[2:],p1[2]),(*p2[2:4],p0[4],None))):   # note for p; envelope of p0, of p0 with p's d, of p under p0's key
        def tm(j,ad,nf,o,op):
            if j: mu=rb(); o.update(Note(kpay(mu,ad,p[2],p[0]),p[0],50,nf,ad,''),c=Enc(*e[:3],mu,ad,e[3]))
        assert C.mine([c.force(Build(c.A,C,[n],[to(b,50)],tamper=tm,truth=False))]) and not In(b.A.ivk,C.b[-1]['lv'][1])
def repeats(): # hostile sender repeats k, N: two notes, both spendable
    (a,b,c),C=setup(4); N=rb(24); ns=c.notes(C)
    for i in(0,2): assert C.mine([send(c,C,ns[i:i+2],[to(b,50)],N=N)])
    g=[n for b_ in C.b for n in sblock(b.A,b_) if n['val']==50]; assert len(g)==2
    for n in g: assert C.mine([send(b,C,[n],[])])
    p=b.ad[0]; mu=rb()   # the same with a repeated seed
    def tm(j,ad,nf,o,op):
        if j: o.update(Note(kpay(mu,ad,p[2],p[0]),p[0],60,nf,ad,''),c=Enc(*p[2:],mu,ad))
    for n in a.notes(C)[:2]: assert C.mine([a.force(Build(a.A,C,[n],[to(b,60)],tamper=tm,truth=False))])
    assert sum(n['val']==60 for n in b.notes(C))==2,'twin'
def blocking(): # a stranger or viewer can neither burn nor block a spend
    (a,b,c),C=setup(); n=a.notes(C)[0]; t=send(a,C,[n],[to(b,50)]); assert not C.valid(Build(a.A,C,[n],[to(c,900)],truth=False))
    f=Build(a.A,C,[],[],xin=[C.x(99)],N=t['cells'][0]['N'],truth=False); XSIG.add((f['xin'][0],sh(f))); C.mine([f])   # viewer files the dummy
    o=t['W'][1]['o']; C.mine((),[dict(o,N=rb(24),amt=5)])
    def cp(j,ad,nf,d,op):
        if j: d.update(o)
    C.mine([b.force(Build(b.A,C,b.notes(C)[:1],[to(b,50)],tamper=cp,truth=False))])
    A2=copy.copy(c.A); A2.nk=a.A.nk; C.mine([c.force(Build(A2,C,[dict(n,mode=0,amt=0,v=0),],[],xin=[C.x(99)],truth=False))])   # twin under own pol
    assert C.mine([t]),'blocked'
def device():
    for kind in('ownk','c','hdr','out','mem','body','none'):
        (a,b,c),C=setup(1); ad0=b.ad[0]
        def tm(j,ad,nf,o,op):
            if not j and kind=='ownk': o.update(Note(rb(),o['pk'],o['v'],nf,ad,''))
            if j and kind in o: o[kind]=rb(len(o[kind]))
            if j and kind=='body': d,sg=rb(16),rb(); e=(ad0[0],ad0[1],d,sg,Addr(rb(),d)); o.update(pay(a.A.ovk,1,ad,nf,e,50,'hi',0)); op[1][1]=e
        t=Build(a.A,C,a.notes(C),[to(b,50)],tamper=tm)
        try: ok=a.sign(t)[0]==[(fp(ad0),50,'hi',True)]
        except AssertionError: ok=False
        assert ok or kind!='none'
        if ok: assert C.mine([t]); l=C.b[-1]['lv']; assert Own(a.A,l[0]) and In(b.A.ivk,l[1]) and(Out(a.A.ovk,l[1]) or[0])[:3]==(au(ad0),50,'hi'),kind
def shapes():
    (a,b,c),C=setup(); ts=[send(a,C,[n],p) for n,p in zip(a.notes(C),([to(b,50)],[to(b,50,keep=0)],[]))]; C.mine(ts); l=C.b[-1]['lv']; o=Out(a.A.ovk,l[1])
    assert len({tuple(map(len,fields(t))) for t in ts})==1 and o and not Out(a.A.ovk,l[3]) and In(b.A.ivk,l[3]) and not Out(a.A.ovk,l[5]) and Enc(*b.ad[0][2:],o[4],l[1]['ad'])==l[1]['c']
    assert In(b.A.ivk,{k:v for k,v in l[1].items() if k not in('mem','out')}) and not Out(a.A.ovk,dict(l[1],out=xor(l[1]['out'],bytes(47)+b'\1')))
    for iv in(Ivk(a.A.ow,b.A.iv),Ivk(b.A.ow,a.A.iv),a.A.ivk): assert not In(iv,l[1])
    assert Ivk(a.A.ow,b.A.iv).dt!=b.A.ivk.dt
def view_binding():
    sd=[rb() for _ in range(3)]; Z1=mkZ(sd,'shared')[1]; A=Acct(mkZ(sd[:2],'shared')[1]); assert A.vs not in closure([sd[2]]+[x for m in Z1[3] for x in m])[0]
def double_spend():
    (a,b,c),C=setup(); n=a.notes(C)[0]; assert C.mine([send(a,C,[n],[])]); A2=copy.copy(a.A); A2.nk=rb(); assert not C.mine([a.force(Build(A2,C,[n],[],truth=False))]),'double spend'
def reveals(show=False):
    for z in(None,ZC):
        RULES.clear(); (a,b,c),C=setup(); na=a.notes(C); T=[send(a,C,na[:1],[to(b,60)],z=z),send(a,C,na[1:2],[to(b,70,keep=0,i=1)],z=z)]; C.mine(T); g=lambda v:[n for n in b.notes(C) if n['val']==v]
        T+=[send(b,C,g(60),[to(c,10)],z=z),send(b,C,g(70),[],z=z)]; mo=C.mk(a.A,[to(b,9,keep=0)],z); C.mine(T[2:],mo)
        pub={ZC,did(1)}|{x['h'] for x in C.b}|set(C.lam)|{l[f] for l in C.lam.values() for f in('cm','hdr','c','out','mem','N','ad','rho') if f in l}; F={}
        for i,t in enumerate(T):
            c_=t['cells'][0]; i=str(i+1); F.update({i+'chg':[c_['cm'][0],c_['hdr'][0]],i+'x':[c_['cm'][1],c_['hdr'][1],c_['mem']],i+'c':[c_['c']],i+'out':[c_['out']],i+'N':[c_['N']],i+'nf':[e for e,w in zip(c_['nf'],t['W']) if w['real']],i+'dum':[e for e,w in zip(c_['nf'],t['W']) if not w['real']]})
        F.update(mx=[mo[0]['cm'],mo[0]['mem']],mc=[mo[0]['c']],mout=[mo[0]['out'],mo[0]['N']],adr1=[b.ad[1][0]],ek1=[b.ad[1][4]])
        ads=[x for u in(a,b,c) for p in u.ad for x in p]; Zs=lambda u:[x for m in u.A.Z[3] for x in m]; pak=lambda u:[u.A.nk,*u.A.ak,*u.A.fill]; iv=lambda u:[u.A.ow,u.A.iv]
        wit=pak(b)+[w[k][f] for w in T[2]['W'] for k,f in(('n','bl'),('n','rcm'),('n','rho'),('o','rcm'),('o','pk'))]; IN='1x 1c 2x 2c mx mc ek1 '; FA='1chg 1x 1c 1out 1nf 1dum 2chg 2nf 2dum '
        rv={'none':([],''),'addresses':(ads,''),'seed a+adr':(a.seeds+ads,FA+('1N 2N 2x 2c 2out mx mc mout adr1' if z else '')),'fvk a+adr':(Zs(a)+ads,FA),'seed c+adr':(c.seeds+ads,'3x 3c'),
         'ivk b':(iv(b)+ads,IN+'adr1'),'dtk b':([b.A.ivk.dt],'1c 2c mc ek1'),'dtk b+adr0':([b.A.ivk.dt,*b.ad[0]],'1c 2c mc ek1 1x mx'),'ovk a':([a.A.ovk],'1x 1out'),'ovk b+adr':([b.A.ovk]+ads,'3x 3out 3c'),
         'hk a+adr':([a.A.hk]+ads,''),'hk a+acc+adr':([a.A.hk,a.A.acc]+ads,''),'hk,fvk a+adr':([a.A.hk]+Zs(a)+ads,FA+('1N 2N 2x 2c 2out mx mc mout adr1' if z else '')),'chg b':([b.A.chg],'3chg 4chg 4x'),'chg,ow b':([b.A.chg,b.A.ow],'3chg 4chg 4x'),'pak b+adr':(pak(b)+ads,''),'pol b+adr':([b.A.pol]+ads,''),
         'pak b+wit3+adr':(wit+ads,'1x 3chg 3x 3nf 3dum'),'pak+ivk b':(pak(b)+iv(b),IN+'adr1 3nf 4nf'),'pak b+fvk a+adr':(pak(b)+Zs(a)+ads,FA),'pak a,b+adr':(pak(a)+pak(b)+ads,''),
         'fvk b':(Zs(b),IN+'adr1 3chg 3x 3out 3nf 3dum 4chg 4x 4nf 4dum'),'disclosure 1':([*b.ad[0],T[0]['W'][1]['o']['k'],T[0]['W'][1]['o']['mu']],'1x 1c')}
        for k,(K,e) in rv.items():
            rec=closure(pub|set(K))[1]; got={f for f,v in F.items() if any(x in rec for x in v)}
            if show: print('  reveal',k,'| const z' if z else '| fresh z',':',' '.join(sorted(got)),'' if got==set(e.split()) else 'EXPECTED '+e)
            else: assert got==set(e.split()),k
TESTS=[walks,clones,retries,pads,copies,splices,repeats,blocking,device,shapes,reveals,view_binding,double_spend]
def run(mut,nw):
    global NW; NW=nw; bad=[]
    for t in TESTS:
        reset(mut,t.__name__)
        try: t()
        except AssertionError as e: bad.append(t.__name__+':'+str(e))
        except Exception as e: bad.append(t.__name__+':EXC '+repr(e))
    return bad
if __name__=='__main__':
    bad=run([],int(sys.argv[1]) if sys.argv[1:] else 2); print('failures:',bad,STAT)
    if bad: sys.exit(1)
    reset([],'s'); reveals(True); sv=[]
    ms='coins_no_ad k_no_ad no_reenc no_class pk_not_from_d V_no_in V_no_text V_no_adr V_no_X V_no_Xout V_no_h Vm_no_h counter_z r_no_hk pad_no_cm nf_no_lam nf_no_bl pk_no_nk iv_from_ow bl_public k_no_pk cache_height cache_hits_only dev_skip_c dev_skip_out dev_skip_hdr dev_skip_fp dev_skip_mem dev_skip_own ad_no_nf ad_no_N hk_from_vs c_unbound credit_needs_mem dummy_unsigned dk_no_ow salt_is_r no_rho no_rho+ad_no_nf no_rho+k_no_ad'.split()
    for m in ms: b=run(m.split('+'),1); print('mutant',m,'->',b or 'SURVIVES'); sv+=[] if b else[m]
    print(len(ms),'mutants, survivors',sv)
