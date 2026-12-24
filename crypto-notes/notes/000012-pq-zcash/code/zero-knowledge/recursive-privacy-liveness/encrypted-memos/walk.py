# Random paired plays. The side-free simulator plays first; then real code of each side replays on an oracle built from its tables.
# A parting = other view, true verdict against rule, one point with two values (conflict), two points with one value (dup), a programmed point asked before (stale),
# a dictated point whose arguments the simulator knew (unguarded), a moved ciphertext under a key the adversary holds, or an impossible completion.
# Usage: python3 walk.py FROM TO MOVES CASE [SWITCH ...]; a+b joins switches; In.ver gives rings by account, no switch rings by version.
# CASE: gen (payee keys are outputs of key generation), bind (any keys, bound mask), neither.
import sys, collections
from game import *
AC={'A':('single','l',[(1,0)],1),'B':('single','l',[(1,1)],1),'V':('single','l',[(3,0)],1),'S':('shared','x',[(1,'x'),(3,'x'),(4,'x')],3)}
st=lambda a:a==STOP or (isinstance(a,tuple) and a[:1]==(STOP,))
class Adv:
    def __init__(s,G,seed,hostile):
        s.G=G; s.P=G.P; s.r=random.Random(seed); s.w=lambda:s.r.getrandbits(256); s.ch=[Chain()]; s.strs=[]; s.told=[]; s.fs=[]; s.pool=[]; s.wr=[]; s.ad=[]; s.hot=[]; s.opened=[]; s.chg={}; s.id=100; s.kes={1:[],2:[]}; s.hostile=hostile
        s.dk=[(s.w(),s.w()) for _ in range(2)]; s.flat=(s.w(),s.w()); s.vdk={w:[s.P.gen(ik,w[1],g) for g in range(G.cfg.NG)] for w,ik in G.iks.items()}; s.known=[]
    def c(s,l): return s.r.choice(l)
    def p(s,x): return s.r.random()<x
    def par(s): return s.c([1,1,1,2])
    def Addr(s):
        G=s.G; sh=int(s.p(.5))
        if s.ad and s.p(.35): t=s.c(s.ad); t=(t[0],t[1] if s.p(.85) else s.c(s.ad)[1]); sh=1
        else:
            par=s.par(); a=s.c('ABVS'); b=a if (a,par) in G.V and s.p(.9) else s.c('ABS' if s.p(.9) else 'ABVS'); p2=par if s.p(.93) else s.par(); d=s.p(.3); d2=d if s.p(.7) else s.p(.3)
            for x,y in ((x,y) for x,i in G.cls[0].items() for y,j in G.cls[1].items() if i==j and x in(a,(a,par)) and s.p(.7)): b=y[0]
            t=(('A',a,par,'none') if d else (a,par),('A',b,p2,'none') if d2 else (b,p2))
        a=G.move('Addr',(t[0],sh),(t[1],sh if s.p(.95) else 1-sh))
        if st(a): return
        s.ad.append(a[0])
        if sh: S=a[1]; s.strs.append(S); s.kes[S[0]//B120%128].append(S[3]); s.known.append((a[0],S[0],S[1],s.P.hr(S[3],S[1],S[2]),S[3]))
    def hkey(s,par):
        k=s.c(['own','own','seen']+(['flat','flat','flat2','copy','copy','wrap'] if s.hostile else []))
        if k=='seen' and s.kes[par]: return s.c(s.kes[par])
        if k=='wrap' and s.kes[par]: return ('wrap',s.c(s.kes[par]))
        if k=='copy' and s.fs: return ('flat',s.c(s.c(s.fs)[1]['memo'][2])[0],s.flat[1])
        if k[:4]=='flat': return ('flat',s.flat[0],s.flat[1]+(k=='flat2'))
        return s.P.K.ke(s.c(s.dk))
    def hstr(s,par):
        S=[s.w()%B120+B120*par,s.w(),s.w(),s.hkey(par)]; T=[x for x in s.strs if x[0]//B120==par or s.p(.1)]
        if T and s.p(.6):
            T=s.c(T); S=[T[i] if s.p(.7) else S[i] for i in range(4)]
        elif s.known and s.p(.4): x=s.c(s.known); S[0],S[1]=x[1],x[2]
        elif s.opened and s.p(.4): S[1]=s.c(s.opened)[1][0]
        if s.G.iks and s.p(.15): w,ik=s.c(sorted(s.G.iks.items())); S[2]=s.P.H('at',ik,w[1],S[0],S[1]); S[3]=s.P.K.ke(s.vdk[w][s.P.H('pick',ik,w[1],S[0])%s.G.cfg.NG])
        return tuple(S)
    def notes(s,z,n): q=s.G.pl[z][n]; return [('R',n)]+[('P',n,j) for j in range(len(q['pay']))]+[('V',n,j) for j in range(q['nv'])]+[('F',n,f) for f in range(q['cap']+1)]
    def owned(s,z):
        G=s.G; L=[(G.tgt(z,y),y) for n in G.pl[z] for y in s.notes(z,n) if not isinstance(G.tgt(z,y),int)]; pk={w:x for (f,x),w in G.val[z].items() if f=='pk'}
        return L+[(pk[N[0]],('w',N)) for N in s.wr if N[0] in pk]+[(pk[G.tgt(z,y)],y) for n in G.pl[z] for y in s.notes(z,n) if G.tgt(z,y) in pk]
    def text(s,par): return tuple(s.c([0,1]) for _ in range(TL[par] if s.p(.97) else 3))
    def Plan(s):
        G=s.G; ch=s.ch[-1] if s.p(.7) else s.c(s.ch); br=brat(len(ch.b)) if s.p(.9) else s.c([0,1]); par=ROW[br]; ex=[]
        for _ in range(s.c([0,0,1,1,2])):
            T=[t for t in s.ad if G.vw(0,t[0]) and t[0][2]==par]; v,tx=s.c([0,1,2]),s.text(par)
            if T and s.p(.4): t=s.c(T); t=(('name',t[0]),('name',t[1] if s.p(.9) else s.c(T)[1]))
            else: S=s.hstr(par); t=(('str',S),('str',S if s.p(.93) else s.hstr(par)))
            ex.append(((t[0],v,tx),(t[1],v if s.p(.95) else v+1,tx if s.p(.95) else s.text(par))))
        s.id+=1; id_=s.id if s.p(.6) else 0; vb=-s.r.randrange(9) if id_ else s.c([0,0,1]); q=[None,None]; cap=s.c([0,1,2]); prev=None
        for z in(0,1):
            for _ in range(30):
                a=s.c('ABVS'); own=[x for x in s.owned(z) if G.acct(z,x[0])==a or s.p(.01)]; good=[x for x in own if G.accept(z,*x,ch) and G.nfnew(z,[x+(f,0) for f in range(5)])]
                src=good if s.p(.9) else own; ins=[s.c(src) for _ in range(s.c([0,1,1,2]))] if src else []; pay=[e[z] for e in ex]; T=[t[z] for t in s.ad if (t[z][2]==par and not G.vw(z,t[z])) or s.p(.03)]
                for j in range(s.c([0,1,1,2])):
                    k=s.c(['own','name','name','str']); y=prev[j] if z and prev and j<len(prev) and s.p(.6) else (s.c([0,1,2]),s.text(par)); U=[S for S in s.strs if S[0]//B120==par]
                    t='own' if k=='own' else ('str',s.c(U)) if k=='str' and U else ('name',s.c(T)) if T else 'own'
                    if G.pl[z] and s.p(.01): t=('name',('C',0))
                    pay.insert(s.r.randrange(len(pay)+1),(t,)+y)
                c_=cap if s.p(.7) else s.c([0,1,2]); vret=sum(G.v(z,r) for _,r in ins)-sum(y[1] for y in pay)-c_-vb; q[z]=dict(a=a,br=br,ins=ins,pay=pay,vret=vret,cap=c_,vb=vb,id=id_,ebar=s.c([9,9,9,1]))
                if s.p(.02) or (vret>=0 and (ins or id_) and (z==0 or G.cells(q[0])==G.cells(q[1]))): break
            prev=[y[1:] for y in q[0]['pay'] if not any(y is e[0] for e in ex)]
        a=G.move('Plan',*q)
        if a and not st(a):
            ex=[[j for j,c in enumerate(G.pl[z][a[0]]['closed']) if not c] for z in(0,1)]
            for j0,j1,t in zip(*ex,a[1]): s.gott((('P',a[0],j0),('P',a[0],j1)),t)
    def gott(s,m,t):
        N,xi,hr,k,text=t; s.told.append((m[0][1],)+t); s.opened.append((m,N)); s.wr.append(N); x=tuple(s.G.tgt(z,m[z]) for z in(0,1)); s.known.append((x,k,N[0],hr,None))
    def Rel(s):
        G=s.G
        if not G.rel: return
        n=s.c(sorted(G.rel)[-3:]) if s.p(.7) else s.c(sorted(G.rel)); ch=s.ch[-1] if s.p(.6) else s.c(s.ch); x=(n,ch,len(ch.b) if s.p(.7) else s.r.randrange(len(ch.b)+1),s.c([0,0,0,1,2])); F=G.move('Rel',x,x)
        if F and not st(F):
            s.fs.append((n,F)); s.pool.append(F); P=s.P; pr=[]
            for e in F['memo'][2]:
                for dk in s.dk+[d for v in s.vdk.values() for d in v]:
                    ok,ss=P.K.dec(dk,e[0]); pr.append(ok and e[1]^P.p1(P.mu(ss,P.K.ke(dk),P.H('hc',e[0]))))
            G.view.append(('probe',pr))
    def Mine(s):
        ch=s.ch[-1] if s.p(.75) else s.c(s.ch)
        if len(ch.b)<9: c=s.pool[-4:]+s.r.sample(s.pool,min(2,len(s.pool))); s.r.shuffle(c); ch=ch.add([F for F in c if s.p(.7)]); s.ch.append(ch); s.G.view.append(('block',ch.b[-1]))
    def pick(s,tell):
        G=s.G
        if not G.rel: return
        if s.opened and s.p(.3): m=s.c(s.opened)[0]; return m if s.p(.8) else (m[0],s.c(s.notes(1,m[0][1])))
        n=s.c(sorted(G.rel)); L=[[y for y in s.notes(z,n) if not tell or y[0]=='P'] for z in(0,1)]
        if not L[0] or not L[1]: return
        y=s.c(L[0]); M=[u for u in L[1] if G.v(1,u)==G.v(0,y) and (u[0]=='F')==(y[0]=='F') and (u[0]!='F' or u==y)]; return (y,s.c(M if M and s.p(.9) else L[1]))
    def Open(s):
        m=s.pick(0)
        if m:
            N=s.G.move('Open',*m)
            if not st(N):
                s.opened.append((m,N)); s.wr.append(N)
                if m[0][0]=='F': s.chg[m[0][1]]=(N[0],N[1]+m[0][2],N[3]); s.wr.append((N[0],N[1]+m[0][2]-s.c([0,1]),N[2],N[3]))
                if s.p(.2): M=s.c(s.wr); s.wr.append(tuple(N[i] if s.p(.7) else M[i] for i in range(4)))
    def Tell(s):
        m=s.pick(1)
        if m:
            t=s.G.move('Tell',*m)
            if not st(t): s.gott(m,t)
    def two(s):
        o=[s.owned(z) for z in(0,1)]
        if not o[0] or not o[1]: return
        if s.hot and s.p(.6):
            N=s.c(s.hot[-6:]); x=[[y for y in o[z] if y[1]==('w',N)] for z in(0,1)]
            if x[0] and x[1]: return (x[0][0],x[1][0])
        x=[s.c(o[0]),s.c(o[1])]
        for z in(0,1):
            if s.p(.1): x[z]=(s.c(o[z])[0],x[z][1])
        return x
    def List(s):
        x=s.two(); f=s.r.randrange(6)
        if x: s.G.move('List',x[0]+(f,),x[1]+(f if s.p(.95) else 0,))
    def Credit(s):
        x=s.two(); ch=s.ch[-1] if s.p(.7) else s.c(s.ch)
        if x: s.G.move('Credit',x[0]+(ch,),x[1]+(ch if s.p(.7) else s.c(s.ch),))
    def Mint(s):
        N=s.c(s.wr) if s.wr else (1,1,1,1); r=N[3] if s.p(.5) else s.w(); d=s.c([1,2]); i=s.w(); P=s.P; pk=N[0]
        if s.p(.3): r=P.H('mr',0,d)
        X=(pk,2,P.H('mint',i),r); s.pool.append(dict(mint=P.H('own',r,pk),id=i,v=2,d=d,leaf=P.cm(X))); s.wr.append(X); s.hot.append(X)
    def Forge(s):
        G,P=s.G,s.P; h=len(s.ch[-1].b); par=s.par(); outs=[]; mk=[]; chg=None; fld=lambda F:(s.w(),s.w()); fee=0
        for pl in range(s.c([1,2,3])):
            k=s.c(['pay','pay','pay','maul','maul','bare','copy','view']); v=s.c([1,3,5]); xi=s.w()
            T=[(t,F,e) for t in s.told[-8:] for n,F in s.fs if n==t[0] for e in F['memo'][2] if P.e4(t[2],P.H('hc',e[0]),e[4])[0]%B192==t[1][1]+B64*t[4]] if k=='maul' else []
            if k=='pay' and s.known:
                x,kk,pk,hr,ke=s.c(s.known); par=kk//B120%128 if pl==0 and s.p(.7) else par
                if par!=kk//B120%128: ke=None
                if par not in TL: par=1
                ke=ke or s.c(s.kes[par]+[P.K.ke(d) for w,D in s.vdk.items() for d in D if w[1]==par]+[P.K.ke(s.dk[0])]); xi=s.c(s.told)[2] if s.told and s.p(.2) else xi
            elif k=='view' and G.iks and (s.known or s.opened):
                w,ik=s.c(sorted(G.iks.items())); par=w[1] if pl==0 else par; ks=[x for (f,n),x in G.val[0].items() if f=='k']; kk,pk=s.c(s.known)[1:3] if s.known and s.p(.7) else (s.c(ks) if ks else 5,s.c(s.wr)[0] if s.wr else 5)
                ke=P.K.ke(s.vdk[w][P.H('pick',ik,w[1],kk)%G.cfg.NG]); hr=P.hr(ke,pk,P.H('at',ik,w[1],kk,pk)); k='pay'
            elif T:
                t,F0,e=s.c(T); par=F0['memo'][0] if pl==0 else par; N,xi,hr,kk=t[1:5]; pk=N[0]; pl0=[p[0] for p in F0['pairs']].index(P.cm(N)); k2=kk
                if s.p(.3) and s.known: k2=s.c(s.known)[1]
            elif k=='copy' and s.fs: e=s.c(s.c(s.fs)[1]['memo'][2]); d=s.c([0,0,1,2,3])
            else: k='bare'
            tx=(s.c([0,1]),)*TL[par]
            if k in('pay','maul'):
                outs.append((pk,v,lambda psi,xi=xi,par=par,kk=kk,pk=pk,hr=hr,v=v,tx=tx:P.H('rcm',P.sd(xi,P.fp(par,kk,pk,hr),v,tx,hr),psi)))
                if k=='pay': mk.append(lambda N,a=(par,kk,pk,ke,xi),tx=tx,pl=pl:made(P,s.r,*a,N,tx,pl))
                else: mk.append(lambda N,e=e,kk=kk,k2=k2,pl0=pl0,pl=pl,xi=xi,tx=tx:(e[0],e[1]^(kk+B128*pl0)^(k2+B128*pl),e[2],e[3],P.e4(xi,P.H('hc',e[0]),P.box(N[1],kk,pl,tx)),e[5],e[6]))
            else:
                N=s.c(s.wr) if s.wr else (1,1,1,1); r=N[3] if s.p(.5) else s.w(); outs.append((N[0],v,lambda psi,r=r:r))
                if k=='copy': mk.append(lambda N,e=e,d=d:(e[0],e[1]^(B128*d))+e[2:])
                else: mk.append(None)
        if s.fs and s.p(.5):
            n,F0=s.c(s.fs); fld=lambda F:F0['memo'][1]
            if n in s.chg: chg=s.chg[n]; par2=F0['memo'][0]; par=par2 if s.p(.7) else par; fee=s.r.randrange(chg[1]+1)
        F,ns,X=foreign(P,s.r,outs,lambda F,ns:(par,fld(F),tuple(g(N) for g,N in zip(mk,ns) if g)),brat(h),ep(h),chg,fee); s.pool.append(F); s.wr+=ns+[X]; s.hot+=ns+([X] if chg else [])
        if s.p(.7): ch=s.ch[-1].add([F]); s.ch.append(ch if len(ch.b)<10 else Chain().add([]))
    def run(s,T,ref=None):
        W=['Addr']*4+['Plan']*5+['Rel']*6+['Mine']*4+['Open']*4+['Tell']*4+['List']*1+['Credit']*7+['Forge']*4+['Mint']
        for t in range(T):
            i=len(s.G.view); getattr(s,'Addr' if t<4 else 'Forge' if t<6 else s.c(W))()
            if ref is not None and s.G.view[i:]!=ref[i:len(s.G.view)]: s.G.err.append(('view',s.G.view[i][0])); return
            if s.G.err or s.P.O.err: return
class Hints:
    def __init__(s,G,S,b,rng):
        s.G,s.S,s.b,s.r=G,S,b,rng; s.pos={}; s.ent={}; s.fil={}; s.nf={}
        for n,p in S.pl.items():
            q=G.pl[b][n]
            if p['tg'] is None: continue
            ins=[('I',n,j) for j in range(len(q['ins']))]; outs=[('R',n)]+[('P',n,j) for j in range(len(q['pay']))]+[('V',n,j) for j in range(q['nv'])]; pos={y:p['nt'][G.nid[b][y]]['pl'] for y in outs if y in G.nid[b]}
            if p['S'] is not None:
                L=list(p['S']); rng.shuffle(L); assert len(L)==len(ins); pos.update(zip(ins,L))
            free=[i for i in range(p['n']) if i not in pos.values()]; rest=[y for y in ins+outs if y not in pos]; rng.shuffle(free); assert len(free)==len(rest) and len(set(pos.values()))==len(pos); pos.update(zip(rest,free)); s.pos[n]=pos
            fe=[e for e in p['free'] if e not in p['ent'].values()]; rng.shuffle(fe)
            for j in range(len(q['pay'])): i=G.nid[b].get(('P',n,j)); s.ent[n,j]=p['ent'][i] if i in p['ent'] else fe.pop()
            assert len(fe)==p['c']-len(q['pay']); s.fil[n]=fe
            for j,(x,r) in enumerate(q['ins']):
                i=pos['I',n,j]
                for f,w in (p['S'][i] if p['S'] else {p['e0']:p['tg'][i][0],p['e0']+1:p['tg'][i][1]}).items(): assert s.nf.setdefault((G.mk(b,x,r),f),w)==w
        for x,r,f,_,w in G.nfs[b]:
            if w is not None: assert s.nf.setdefault((G.mk(b,x,r),f),w)==w
    def __call__(s,f,*a):
        G,S,b=s.G,s.S,s.b
        if f=='ik': return S.ik.get(a)
        if f=='gen': c=(G.cls[b].get(a[:2]) or G.cls[b].get(a[0]),a[1]); return S.ring[c][a[2]] if c in S.ring and a[:2] not in G.V else None
        if f=='cross': return S.rec.get(G.pid[b].get(a[0]),{}).get('x',{}).get(a[1])
        if f in('k','pk','at','pick','okey'):
            r=S.rec.get(G.pid[b].get(a[0]),{}); return r.get('g' if f=='pick' else f) if f!='okey' else (r['dks'][r['g']] if 'ke' in r else None)
        if f=='nf': return s.nf.get((G.mk(b,a[0],a[1]),a[2]))
        n=a[0][1] if f in('xi','psi','rcm','cm') else a[0]; p=S.pl[n]; t=p['nt'].get(G.nid[b].get(a[0]),{}) if f in('xi','psi','rcm','cm') else None; rel=p['tg'] is not None
        if f=='xi': return t.get('xi')
        if f=='rcm': return (p['chg'] and p['chg'][2]) if a[0][0]=='F' else t['N'][3] if t else None
        if f=='psi': return p['tg'][s.pos[n][a[0]]][1] if rel else t.get('psi')
        if f=='cm': return p['tg'][s.pos[n][a[0]]][0] if rel else None
        if f=='A': return p['A'][a[1]]
        if f=='cmx': return p['cmx'].get(a[1])
        if not rel: return None
        if f=='order': w=sorted(s.r.getrandbits(256) for _ in a[1]); return {y:w[s.pos[n][y]] for y in a[1]}
        if f=='ent': return s.ent[a]
        if f=='coin': return p['coin'].get(G.nid[b].get(('P',)+a))
        if f=='fil': e=s.fil[n][a[1]]; return (p['fc'][e[0]],e)
        if f=='field': return p['memo'][1]
def ints(x,out):
    if isinstance(x,int):
        if x>=B64: out.add(x)
    elif isinstance(x,dict): [ints(y,out) for y in x.values()]
    elif isinstance(x,(tuple,list)): [ints(y,out) for y in x]
    return out
def one(seed,off,bind,hostile,T,stat):
    r=random.Random(seed); cfg=Cfg(off,bind,C=r.choice([2,2,3]),NG=r.choice([1,2,2,8])); V=r.choice([[],[('V',1)],[('V',2)],[('V',1),('V',2)],[('V',1),('S',1)]]); V=sorted({(a,p) for a,_ in V for p in TL}) if 'In.ver' in off and 'onever' not in off else V; O=Orc(r); K=Kem(r,cfg); S=Sim(Pub(O,K,cfg),r); G=Game(S,AC,V,cfg); A=Adv(G,seed+1,hostile)
    try: A.run(T)
    except (IndexError,ValueError,KeyError,TypeError) as e:
        if not off or off==['In.ver']: raise
        return [('sim',type(e).__name__)]
    if G.err or O.err: return G.err+O.err
    stat.update(G.stat); stat['cross read']+=sum(x==1 for x in S.cr); stat['cross listed']+=sum(x>1 for x in S.cr); known=ints([G.view,list(O.T.items()),list(S.rec.values()),list(S.ring.values()),list(K.T.items())],set())
    for b in(0,1):
        r2=random.Random(seed*2+b+10**9)
        try:
            O2=Orc(r2,O.T); K2=Kem(r2,cfg,K.T,K.inv); R=Real(O2,K2,cfg,AC,r2,Hints(G,S,b,r2)); G2=Game(RealB(R,b),AC,V,cfg); A2=Adv(G2,seed+1,hostile); A2.run(T,G.view)
        except (AssertionError,Parted,IndexError,ValueError,KeyError,TypeError) as e:
            if not off or off==['In.ver']: raise
            return [('complete',type(e).__name__)]
        err=G2.err+O2.err+([('view','len')] if len(G2.view)!=len(G.view) else []); kn=set(known)
        for pt,v in O2.T.items():
            if pt not in O2.pre and ints(pt,set())<=kn:
                kn.add(v)
                if pt in O2.hinted: err.append(('unguarded',pt[0]))
        held={K2.ke(d) for d in A2.dk+[d for D in A2.vdk.values() for d in D]}; err+=[('moved',) for ct in K2.moved if K2.inv[ct][0] in held]
        stat['points']+=len(O2.T)-len(O2.pre); stat['dictated']+=len(O2.hinted); stat['moved']+=len(K2.moved)
        if err: return err
    return []
if __name__=='__main__':
    a,b,T=map(int,sys.argv[1:4]); case=sys.argv[4]; assert case in('gen','bind','neither'),case
    for off in sys.argv[5:] or ['']:
        stat=collections.Counter(); bad=collections.Counter(); first=None
        for seed in range(a,b):
            e=one(seed,off.split('+') if off else [],case=='bind',case!='gen',T,stat)
            if e: bad[e[0]]+=1; first=seed if first is None else first
        print('case',case,'off',off or '-','plays',b-a,'parted',sum(bad.values()),dict(bad),'first',first,flush=True)
        if off in('','In.ver'): print(sorted(stat.items(),key=str),flush=True)
