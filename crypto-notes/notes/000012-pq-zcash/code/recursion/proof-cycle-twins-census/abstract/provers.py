# hostile provers. Each returns a list of objects to verify; w.false holds words with no true derivation.
from twin import *
def yf(w):
    v=2*w.r.randrange(10**6)+1; y=w.O((0,'item'),(v,))[0]; w.__dict__.setdefault('false',set()).add(y); return v,y
def badraw(w):
    v,y=yf(w); base=((0,0),w.G[0][0]); a=w.O((0,'claim'),base)
    return ((w.REG,LEAF,y,a[0]),(('h',(0,'item'),(v,),(y,)),('h',(0,'claim'),base,a)),base),dict(w=v)
def badleaf(w,g=()):
    raw,loc=badraw(w); return w.prove(LEAF,raw[0][2],loc,raw=raw,g=g)
def rho(w,o):
    x,dl,n,pi=o[0]; return w.O((x[0],'s2'),(w.O((x[0],'s1'),w.z1(x,dl,n))[0],pi['root']))[1]
def falsehint(w,o):      # hints that make V accept an invalid table
    r=rho(w,o); x,dl,n,pi=o[0]; e=w.gv(w.reg[pi['h']][1],r)*pow(r,-K1,w.p)%w.p if r else 0
    return (o[0],o[1],((o[2][0]+e)%w.p,o[2][1])),r,e
def cls(w,o,r): i=o[0][0][1]; return (o[1],((i,r),o[2][0]),((i,(r+1)%w.p),o[2][1]))
def errq(w,cl,e,roots):  # true q plus an error e at place 1, zero at 0, 2 and the roots
    f=lambda t: w.gv((0,2)+tuple(roots),t); k=e*pow(f(1),-1,w.p)%w.p
    return tuple((a+k*f(t))%w.p for t,a in enumerate(w.trueq(cl)))
def wrap(w,o,k=None):    # honest public steps above a hostile object
    try:
        for i in range(w.r.randrange(3) if k is None else k):
            o=w.mv(o) if w.r.random()<.6 else (lambda m,b:w.prove(MV,o[0][0][2],dict(ch=[m],pick=(o[0][0][2],b[0][0][2],0))))(*(lambda b:(w.mg(o,b),b))(w.leaf(2*w.r.randrange(999))))
    except (Rej,KeyError): pass
    return o
def h_roots(w,k=1): return [wrap(w,badleaf(w,tuple(w.r.randrange(w.p) for _ in range(3)))) for _ in range(k)]
def late(w,x,dl,n,W,sy,ok,tries,pcg=False):
    K=x[0]; h=w.newh(); sy=[h if b else None for b in sy]
    if pcg: lf=None; pc=tuple(w.r.getrandbits(w.s) for _ in range(N//2)); root=w.O((K,'root'),pc)[0]
    else: lf,pc,root=w.tree(K,sy)
    s2,r=w.O((K,'s2'),(w.O((K,'s1'),w.z1(x,dl,n))[0],root)); w.register(h,W,(r,))
    pi=dict(root=root,pc=pc,h=h,y=w.P(h,x,r))
    for no in range(tries):
        pi['no']=no; q=pos(w.O((K,'s3'),w.z3(s2,pi,dl,n))[1])
        if ok(q): break
    if pcg: lf=[w.O((K,'leaf'),(h,j))[0] if j>>1==q[0]>>1 else 0 for j in range(N)]
    pi['sib']=tuple(lf[j^1] for j in q); return (x,dl,n,pi),r
def _late(w,sy,ok,tries,pcg=False):
    (x,L,acc),loc=badraw(w); dl,n=w.chain(L)
    it,r=late(w,x,dl,n,dict(L=L,loc=loc),sy,ok,tries,pcg); return [wrap(w,(it,acc,w.M2(LEAF,r)))]
def h_grind(w): return _late(w,[1,1]+[0]*6,lambda q:max(q)<2,8)
def h_fillnode(w): return _late(w,[0]*8,lambda q:len({j>>1 for j in q})==1,20,True)
def h_fillleaf(w): return _late(w,[1,0]+[0]*6,lambda q:max(q)==1,30)
def h_guess(w,k=1):      # a row never called before the first step
    out=[]
    for _ in range(k):
        y=w.r.getrandbits(w.s); v=2*w.r.randrange(10**9)
        out.append(wrap(w,w.prove(LEAF,y,dict(w=v),fake=lambda c,z:(y,) if c[1]=='item' else None),w.r.randrange(2)))
    return out
def h_fold(w,k=6):
    o,r,e=falsehint(w,badleaf(w)); cl=cls(w,o,r)
    for _ in range(k):
        rt=[w.r.randrange(3,w.p) for _ in range(QD-2)]; q=errq(w,cl,e,rt)
        if w.O((0,'f'),w.fz(cl,q))[1] in rt: break
    return [wrap(w,w.mv(o,q=q))]
def h_claim2(w,k=12):    # two openings of one claim digest
    o,r,e=falsehint(w,badleaf(w)); m=w.mv(o,q=errq(w,cls(w,o,r),e,()))
    for _ in range(k):
        pt=(w.r.randrange(w.p),w.r.randrange(w.p)); ac=(pt,w.Gv(pt))
        if w.O((0,'claim'),ac)[0]==m[0][0][3]: break
    return [m,wrap(w,(m[0],ac,m[2]))]
def h_vl(w):             # false list value in a child row
    if w.f.get('com'): return []
    o=badleaf(w); r=rho(w,o); pi=o[0][3]
    if not r: return []
    return [wrap(w,w.mv(o,vL=(pi['y']-w.mix(o[2],r))*pow(r,-K2,w.p)%w.p))]
def h_ship(w,k=1):       # wires differ from the shipped list
    out=[]
    for _ in range(0 if w.f.get('com') else k):
        (x,L,acc),loc=badraw(w); v=loc['w']+1
        out.append(wrap(w,w.prove(LEAF,x[2],dict(w=v),raw=(x,(('h',(0,'item'),(v,),(x[2],)),L[1]),acc),ship=L[::-1])))
    return out
def h_listcol(w):        # delta guessed first, list solved after the point and hashed late
    if w.f.get('com'): return []
    import itertools
    (x,L,acc),loc=badraw(w); h=w.newh(); w.register(h,dict(L=L,loc=loc)); dl=w.r.getrandbits(w.s)
    it,r=w.finish(x,dl,1,h,*w.tree(w.REG,[h]*N))
    if not r: return []
    p=w.p; tg=(it[3]['y']-w.mix(w.M2(LEAF,r),r))*pow(r,-K2,p)%p
    pool=[('h',c,z,e[1]) for (c,z),e in w.D.items() if c[1]=='leaf' and len(z)==2 and len(w.lw(e[1]))==len(w.lw((2**w.s-1,)))][:7]
    if len(pool)<3: return []
    k=len(w.lw(pool[0])); a=[w.lev(q,r) for q in pool]; m=[pow(r,2+k*i,p) for i in range(5)]; n=0
    for ix in itertools.product(range(len(pool)),repeat=5):
        if (1+5*r+a[ix[0]]*m[0]+a[ix[1]]*m[1]+a[ix[2]]*m[2]+a[ix[3]]*m[3]+a[ix[4]]*m[4]-tg)%p==0:
            L2=tuple(pool[i] for i in ix); assert w.lev(L2,r)==tg; n+=1
            if w.chain(L2,store=False)[0]==dl: w.chain(L2); return [wrap(w,(it,acc,w.M2(LEAF,r)))]
            if n==6: break
    return []
def h_replay(w):
    a=w.leaf(8); m=w.mv(a); v,y=yf(w); x,dl,n,pi=m[0]
    return [a,m,m,((x[:2]+(y,)+x[3:],dl,n,pi),m[1],m[2]),((x,a[0][1],a[0][2],pi),m[1],m[2]),w.mv(m),w.mg(m,m),wrap(w,m)]
def h_two(w):            # two valid tables under one root
    a=w.leaf(2); b=w.mv(a); out=[]
    x,L,acc=w.trace((w.REG,MV,a[0][0][2]),dict(ch=[a])); dl,n=w.chain(L); hs=[w.newh(),w.newh()]
    w.register(hs[0],dict(L=L,loc=dict(ch=[a]))); w.register(hs[1],dict(L=L,loc=dict(ch=[a])))
    tr=w.tree(w.REG,[hs[0]]*4+[hs[1]]*4)
    for h in hs:
        for no in range(12):
            it,r=w.finish(x,dl,n,h,*tr,no=no); out.append((it,acc,w.M2(MV,r)))
    return out
def h_loop(w,two=False):  # needs nofold; a table that verifies its own proof (or a 2-cycle)
    K=w.REG; com=w.f.get('com'); v,y=yf(w); base=((0,0),w.G[0][0]); x=(K,MV,y,w.O((0,'claim'),base)[0]); nd=[]
    for k in range(2 if two else 1):
        h=w.newh(); dl,n=(0,0) if com else (w.r.getrandbits(w.s),2)
        if k==1:   # second node is honest above the first
            lo=dict(ch=[nd[0][0]]); x1,L,acc=w.trace2(x,lo,nd[0][1]); w.register(h,dict(L=L,loc=lo)); lf,pc,root=w.tree(K,[h]*N)
        else: lf,pc,root=w.tree(K,[h,h]+[None]*6)
        s2,r=w.O((K,'s2'),(w.O((K,'s1'),w.z1(x,dl,n))[0],root)); vl=w.r.randrange(w.p)
        pi=dict(root=root,pc=pc,h=h,y=(w.mix(w.M2(MV,r),r)+(0 if com else pow(r,K2,w.p)*vl))%w.p)
        for no in range(400 if com else 40000):
            pi['no']=no; q=pos(w.O((K,'s3'),w.z3(s2,pi,dl,n))[1])
            if k==0 and max(q)!=2: continue
            pi['sib']=tuple(lf[j^1] for j in q); ob=((x,dl,n,pi),base,w.M2(MV,r))
            forge=lambda c,z,h=h,d=lf[2]:(d,) if (c[1],z)==('leaf',(h,2)) else None
            if com: break
            L=w.trace2(x,dict(ch=[ob],vL=vl),forge)[1]
            if w.lev(L,r)==vl and w.chain(L,store=False)==(dl,n): w.chain(L); break
        else: return []
        nd.append((ob,forge,h,vl))
    lo=dict(ch=[nd[-1][0]]) if com else dict(ch=[nd[-1][0]],vL=nd[0][3])
    w.register(nd[0][2],dict(L=w.trace2(x,lo,nd[0][1])[1],loc=lo)); w.val.clear()
    return [nd[-1][0]]
def trace2(w,x,loc,fake):   # trace while the child's table is not yet registered
    P,reg=w.P,w.reg; y=loc['ch'][0][0][3]['y']; hh=loc['ch'][0][0][3]['h']; had=hh in reg
    if not had: reg[hh]=(dict(L=(),loc={}),())
    w.P=lambda h,x,r:y
    try: return w.trace(x[:3],loc,fake)
    finally:
        del w.P
        if not had: del reg[hh]
World.trace2=trace2
def h_cross(w,k=10):      # a false item word that is also a join word
    a=w.leaf(2); m=w.mg(a,a)
    for _ in range(k): yf(w)
    return [m]
def h_multi(w,k=3):      # several lists guess one input
    v=2*w.r.randrange(10**9); out=[]
    for _ in range(k):
        y=w.r.getrandbits(w.s); out.append(w.prove(LEAF,y,dict(w=v),fake=lambda c,z:(y,) if c[1]=='item' else None))
    return out
def h_cand(w):           # two tables under one root, each guessing a row
    base=((0,0),w.G[0][0]); y=w.r.getrandbits(w.s); hs=[]; out=[]
    for i in range(2):
        lo=dict(w=2*w.r.randrange(10**9)); x,L,acc=w.trace((w.REG,LEAF,y),lo,lambda c,z:(y,) if c[1]=='item' else None)
        h=w.newh(); w.register(h,dict(L=L,loc=lo)); hs.append((h,L))
    tr=w.tree(w.REG,[hs[0][0]]*4+[hs[1][0]]*4); dl,n=w.chain(hs[0][1]); w.finish(x,dl,n,hs[0][0],*tr)
    for h,L in hs:
        if w.O(L[0][1],L[0][2])==L[0][3]:
            for no in range(40): it,r=w.finish(x,dl,n,h,*tr,no=no); out.append((it,acc,w.M2(LEAF,r)))
    return out
def h_early(w):          # parent's first steps called before the child is complete, rows guessed
    v=2*w.r.randrange(10**9); x,L,acc=w.trace((w.REG,LEAF,w.O((0,'item'),(v,))[0]),dict(w=v)); dl,n=w.chain(L)
    h=w.newh(); w.register(h,dict(L=L,loc=dict(w=v))); lf,pc,root=w.tree(w.REG,[h]*N)
    s2,r=w.O((1,'s2'),(w.O((1,'s1'),w.z1(x,dl,n))[0],root)); g=(w.r.getrandbits(w.s),w.r.randrange(N**T))
    pi=dict(root=root,pc=pc,h=h,y=w.P(h,x,r),no=0,sib=tuple(lf[j^1] for j in pos(g[1])))
    return [w.prove(MV,x[2],dict(ch=[((x,dl,n,pi),acc,w.M2(LEAF,r))]),fake=lambda c,z:g if c[1]=='s3' else None)]
HS=[h_cross,h_multi,h_cand,h_early,h_roots,h_grind,h_fillnode,h_fillleaf,h_guess,h_fold,h_claim2,h_vl,h_ship,h_listcol,h_replay,h_two]
def tally(w,obs,keep=None):
    """returns accepted, failures (accepted but not extracted, or false word), max fresh calls"""
    acc=0; bad=[]; fr=0
    for o in obs:
        ok,f,top=w.verify(o); fr=max(fr,f)
        if ok:
            acc+=1; nd,why=w.extract(top)
            if why or o[0][0][2] in getattr(w,'false',()): bad.append(why or 'false')
            elif keep is not None: keep.append((top,nd))
    return acc,bad,fr
