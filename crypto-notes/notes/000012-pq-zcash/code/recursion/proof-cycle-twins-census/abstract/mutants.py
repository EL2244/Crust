# mutants: wins and events at s = 48, p = 2^31 - 1; the same prover is run on the unmutated twin
from provers import *
S,P=48,2**31-1
def solve(w,r,target,m=36):   # a list of true rows with a wanted value at r
    op=[]; i=0
    while len(op)<2*m:
        i+=1; z=(10**6+i,); row=('h',(0,'item'),z,w.O((0,'item'),z))
        if row[3][0]>=w.p: op.append(row)
    L0=tuple(op[0::2]); b=w.lev(L0,r); d=[(w.lev(L0[:k]+(op[2*k+1],)+L0[k+1:],r)-b)%w.p for k in range(m)]
    def sums(v):
        t=[0]
        for x in v: t+=[(y+x)%w.p for y in t]
        return t
    h=m//2; a={v:k for k,v in enumerate(sums(d[:h]))}
    for k,v in enumerate(sums(d[h:])):
        u=a.get((target-b-v)%w.p)
        if u is not None: return tuple(op[2*j+(((u|k<<h)>>j)&1)] for j in range(m))
def m_list(w):
    (x,L,acc),loc=badraw(w); h=w.newh(); w.register(h,dict(L=L,loc=loc)); lf,pc,root=w.tree(1,[h]*N)
    d0,n0=w.chain(L); s2,r=w.O((1,'s2'),(w.O((1,'s1'),w.z1(x,d0,n0))[0],root))
    L2=solve(w,r,(w.P(h,x,r)-w.mix(w.M2(LEAF,r),r))*pow(r,-K2,w.p)%w.p); dl,n=w.chain(L2)
    it,r=w.finish(x,dl,n,h,lf,pc,root); return [wrap(w,(it,acc,w.M2(LEAF,r)),2)]
def m_few(w):
    v,y=yf(w); u=0
    while (w.O((0,'item'),(u,))[0]^y)%16: u+=2
    return [wrap(w,w.prove(LEAF,y,dict(w=u),fake=lambda c,z:(y,) if c[1]=='item' else None),2)]
def m_rows(w):
    v,y=yf(w); return [w.mv(w.prove(LEAF,y,dict(w=v+1),fake=lambda c,z:(y,) if c[1]=='item' else None))]
def m_hint(w):    # split the error between two unabsorbed hints after the coin
    o=badleaf(w); r=rho(w,o); p=w.p; cl=cls(w,o,r); q=w.trueq(cl); be=w.O((0,'f'),w.fz(cl,q))[1]
    Lg=lambda k:w.interp(tuple(int(t==k) for t in range(QD+1)),be)
    k=-Lg(1)*pow(Lg(2),-1,p)%p; e1=pow(pow(r,K1,p)+k*pow(r,K1+1,p),-1,p); e2=k*e1%p
    o=(o[0],o[1],((o[2][0]+e1)%p,(o[2][1]+e2)%p)); q=(q[0],o[2][0],o[2][1])+q[3:]
    return [wrap(w,w.mv(o,q=q),2)]
def m_q(w):
    o,r,e=falsehint(w,badleaf(w)); cl=cls(w,o,r); be=w.O((0,'f'),w.fz(cl,w.trueq(cl)))[1]
    return [wrap(w,w.mv(o,q=errq(w,cl,e,(be,))),2)]
def m_cd(w):
    o,r,e=falsehint(w,badleaf(w)); m=w.mv(o,q=errq(w,cls(w,o,r),e,()))
    return [w.mv((m[0],((0,0),w.G[0][0]),m[2]))]
def m_acc(w):     # false claim below; parent cancels it after its coin, if it can
    o,r,e=falsehint(w,badleaf(w)); m=w.mv(o,q=errq(w,cls(w,o,r),e,())); r=rho(w,m); cl=cls(w,m,r); out=[]
    for k in range(200):
        q=list(w.trueq(cl)); q[0]=m[1][1]; q[5]=(q[5]+k)%w.p
        out.append(w.mv(m,q=tuple(q)))
    return out
def m_id(w):
    v,y=yf(w); return [wrap(w,w.mv(w.prove(EMPTY,y,{})),2)]
def m_key(w):
    out=[]
    for K in (7,8):
        raw,loc=badraw(w); x=(K,)+raw[0][1:]; o=w.prove(LEAF,x[2],loc,raw=(x,)+raw[1:],K=K)
        try: out.append(w.mv(o))
        except Rej: pass
        g=w.prove(LEAF,w.O((0,'item'),(K*2,))[0],dict(w=K*2),K=K); out.append(w.mv(g))
    return out
def run(name,fl,H,R=5):
    res=[]
    for f in (fl,{k:v for k,v in fl.items() if k=='com'}):
        win=ev=ac=0; Q=0
        for r in range(R):
            w=World(S,P,r+5,**f)
            try: ob=H(w)
            except Rej: ob=[]
            a=[o for o in ob if w.verify(o)[0]]; ac+=len(a)
            win+=any(o[0][0][2] in w.false for o in a); ev+=bool(w.ev); Q=max(Q,w.t)
        res.append((win,ev,ac,Q))
    print(name,fl,'mutant (wins,events,accepted,calls)',res[0],'control',res[1],'of',R,flush=True)
for a in [('list unabsorbed',{'noabs':1},m_list),('list absorbed late',{'late':1},m_list),('4 answer bits',{'fewbits':4},m_few),('4 answer bits',{'fewbits':4,'com':1},m_few),
  ('child value unchecked',{'nochild':1},h_vl),('child rows unchecked',{'nochildrows':1},m_rows),('fold: hints unabsorbed',{'fnohint':1},m_hint),('fold: hints unabsorbed',{'fnohint':1,'com':1},m_hint),
  ('fold: message unabsorbed',{'fnoq':1},m_q),('claim not tied to x',{'nocd':1},m_cd),('fold: child claim unabsorbed',{'fnoacc':1},m_acc),('id unranged',{'noid':1},m_id),('key not passed',{'freekey':1},m_key)]: run(*a)
# trapdoor against the signed id, beside simulated proofs of false words
def shown(w,o):
    out=[]; todo=[o[0][1:3]]
    while todo and len(out)<9999:
        L=w.MAP[todo.pop()][0]; out+=L; todo+=[r[1:3] for r in L if r[0]=='c']
    return out
wins=0
for r in range(20):
    w=World(S,P,r,trap=1); s0=(w.r.getrandbits(2*S),); w.c=(w.O((0,'g0'),s0,'S')[0],w.O((0,'g1'),s0,'S')[0])
    sim=w.prove(MV,w.r.getrandbits(S),dict(trap=s0),who='S'); assert w.verify(sim)[0]
    s1=[x[2] for x in shown(w,sim) if x[0]=='h' and x[1][1]=='g0'][0]; v,y=yf(w)
    wins+=w.verify(w.prove(MV,y,dict(trap=s1)))[0] and not w.ev
print('accept-all branch beside one simulated proof: wins',wins,'of 20, no event')
def keygen(w):
    O=lambda n,z:w.O((0,n),z,'S')[0]
    sk=[[[w.r.getrandbits(2*w.s) for v in (0,1)] for b in range(w.s)] for i in range(3)]
    pk=[[[O('ots',(i,b,v,sk[i][b][v])) for v in (0,1)] for b in range(w.s)] for i in range(3)]
    l=[O('pk',(i,tuple(sum(pk[i],[])))) for i in range(3)]+[w.r.getrandbits(w.s)]   # last leaf: no key
    m=[O('kt0',(l[0],l[1])),O('kt0',(l[2],l[3]))]; rt=O('kt1',tuple(m)); w.c=(O('g0',(rt,)),O('g1',(rt,)))
    return lambda i,y:(i,[sk[i][b][(y>>b)&1] for b in range(w.s)],[pk[i][b][1-((y>>b)&1)] for b in range(w.s)],(l[i^1],m[1-(i>>1)]))
def simrun(s,p,R,reuse=False):
    c=dict(same=0,pick=0,merge=0,newroot=0,newroot_noevent=0,extract_fail_noevent=0,leaf_outside_noevent=0)
    for r in range(R):
        w=World(s,p,r,sim=1); sg=keygen(w); a,b=w.r.getrandbits(s),w.r.getrandbits(s)
        ys=[w.O((0,'sn'),(a,b))[0],w.r.getrandbits(s)]; sig=[sg(0,ys[0]),sg(0 if reuse else 1,ys[1])]
        try: rel=[w.prove(MV,y,dict(ch=[w.prove(SIM,y,dict(sig=g),who='S')]),who='S') for y,g in zip(ys,sig)]
        except Rej: assert w.ev; continue
        seen={(x[2][0],x[2][1],x[2][2]):x[2][3] for o in rel for x in shown(w,o) if x[0]=='h' and x[1][1]=='ots'}
        pks={x[2][0]:x[2][1] for o in rel for x in shown(w,o) if x[0]=='h' and x[1][1]=='pk'}
        if 0 not in pks: assert w.ev; continue
        try: ob=dict(same=w.prove(SIM,ys[0],dict(sig=sig[0])),pick=w.prove(MV,a,dict(ch=[rel[0]],pick=(a,b,0))),merge=w.mg(rel[1],w.leaf(2)))
        except Rej: assert w.ev; continue
        df=[k for k in range(s) if ((ys[0]^ys[1])>>k)&1]; y=ys[0]^(1<<df[0]) if df else ys[0]^1; k0=(y^ys[0]).bit_length()-1
        for t in range(30):    # flip one bit; use a shown secret or search a preimage
            rev=[seen.get((0,k,(y>>k)&1),t) for k in range(s)]
            if w.O((0,'ots'),(0,k0,(y>>k0)&1,rev[k0]))[0]==pks[0][2*k0+((y>>k0)&1)]: break
        try:
            if y not in ys: ob['newroot']=w.mv(w.prove(SIM,y,dict(sig=(0,rev,[pks[0][2*k+1-((y>>k)&1)] for k in range(s)],sig[0][3]))))
        except Rej: pass
        for k,o in ob.items():
            ok,f,top=w.verify(o); c[k]+=ok
            if ok and not w.ev:
                nd,why=w.extract(top); c['extract_fail_noevent']+=bool(why)
                c['leaf_outside_noevent']+=any(n[1][1]==SIM and n[1][2] not in ys for n in (nd or {}).values()); c['newroot_noevent']+=k=='newroot'
    print('signed id s',s,'reuse of a one-time key' if reuse else '',c,'of',R,flush=True)
simrun(S,P,20); simrun(S,P,20,True); simrun(12,P,1500); simrun(15,P,3000)
