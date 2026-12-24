# walks.py: random walk with hostile moves on the Twin, and an audit after each block. SEED, RUNS, STEPS; DEL = rules left out (controls).
from hostile import *
import collections
CT=collections.Counter()
def walk(seed):
    rnd.seed(seed); r=rnd; ds=[Device(rb(32)) for _ in range(5)]; dz=ds[4]; R,Dq,tau=found('w',2,ds[2:]); zi=Dq.index(dz); H=[Host(ds[0],4),Host(ds[1],0),Host(0,R,Dq)]; Zh=Host(dz,4); AC=H+[Zh]; CA={ds[0].tkey(4+8*i) for i in range(6)}; W=Twin(); pool,objs,plans,EV=[],[],[],set()
    ad=lambda a:a.a.string(r.randrange(3)); mint=lambda:[a.a.handle(rb(12))+(r.randrange(10**5,10**6),) for a in r.choices([H[0],H[2],Zh],k=r.randrange(4))]; sg=lambda a:tuple(r.sample(range(len(a.devs)),a.a.t))
    def audit():
        S=W.F; B=S.b[-1].B; t=S.t-1; A={a:a.notes(S,live=0) for a in AC}; lv=[x.lv[i:i+1][0][:W0] for x in S.b for i in range(len(x.lv))]; ev=EV.add; fl=lambda a,o:[f for f in range(era(o['t']),era(t)+1) if S.has(f,a.nf(o,f))]
        if sum(a.bal(S) for a in AC)!=S.pool-sum(v for u in range(t-MD+1,t+1) for *_,v in S.mints(u))-sum(x.burn0 for x in S.b): ev('Sup or Lost')
        if len(set(lv))<len(lv): ev('Dbl cm')
        if S.pool+sum(v[1] for v in S.ut.values())>lg.SUB*len(S.b): ev('Sup coins')
        F=[f for x in S.b for f in x.B.fs]
        if len({f.m for f in F})<len(F): ev('Dbl m')
        for a in AC:
            for o in A[a]:
                nm={a.nf(o,f) for f in range(era(o['t']),era(t)+2)}; u=[f for f in F for i in range(f.n) if any(x[i] in nm for x in f.nf)]
                if len(u)>1 or len(fl(a,o))!=len(u): ev('Dbl')
                if u and a is not Zh and sum(d is dz or any(e[0]==u[0].m and o['c'] in e[2] for e in d.log) for d in a.devs)<a.a.t: ev('Thf')
        tk=[q for x in S.b for q in x.sp]; mk=[q for x in S.b for q in x.mk]
        if len(set(tk))<len(tk) or len(set(mk))<len(mk): ev('id twice')
        if any(S.b[-1].sp[q][0] in CA and f.m not in[e[0] for e in ds[0].log] for f in B.fs for q in tpp(f.tp)[0]): ev('Tc')
        if any(c[2]>t for c in S.b[-1].sp.values()): ev('unripe')
        for f in B.fs:
            for a,p in plans:
                if p.f.m==f.m and a is not Zh and(f.fee>p.q['cap'] or f.l>p.q['lm'] or not any(o['f'] and o['f'].wid==f.wid and o['v']==p.q['w']-f.fee and o['o'][0]=='c' for o in A[a]) or any(o and not fl(a,dict(o,t=T0)) for o in p.ins)): ev('Dev')
        a=r.choice(H); b=Host(Device(a.devs[0].seed),a.x) if a.a.t<2 else Host(0,R,[Device(d.seed) for d in Dq]); b.sc=a.sc if r.random()<.9 else{}; n=sorted(b.notes(S,S.t-BACK),key=lambda o:-o['v'])[:r.choice((1,2,5))]
        if sum(o['v'] for o in n)>99999 and r.random()<.4 and ix(S.t)<=brat(S.t)[3]:
            CT['restore']+=1
            if why(lambda:must(not tr(W,forge(S,[b.pay(S,[],rb(32),ins=n,sg=sg(b))[0]])))): ev('Stuck')
    def post(k,mk,burn=0):
        try: raw=mk(); v=W.add(raw)
        except Bad as e: v='build'
        CT[k+(' no' if v else ' ok')]+=1
        if not v: W.F.b[-1].burn0=burn; audit()
        return not v
    def cover(x):
        o=ob(x); S=W.F
        if not o.P.Q and r.random()<.5: o=node(S,o,r.sample(o.tops,min(len(o.tops),r.randrange(1,5))))
        k=r.randrange(len(o.tops)); return forge(S,[Obj(o.fs,T,o.x) for T in(o.tops[:k],o.tops[k:]) if T])
    def plan(a,**k):
        S=W.F; n=a.notes(S,S.t-BACK); n=r.sample(n,min(len(n),r.choice((1,2,2,3,5)))); v=sum(o['v'] for o in n); c=(lambda c:r.sample(c,min(len(c),r.choice((1,1,2)))))(a.coins(S)) if a.x==4 and r.random()<.3 else[]; n=n*(not c or r.random()<.5); v=sum(o['v'] for o in n)+sum(x[2] for x in c); must(v>99999)
        return a.plan(S,[(ad(r.choice(AC)),r.randrange(v//8),b'') for _ in range(r.randrange(3))],rb(32),ins=n,tin=c,rt=2 if n else r.choice((1,1,2)),sg=sg(a),tout=[(r.choice(ds[::4]).tkey(4+8*r.randrange(6)),v//4)]*(r.random()<.2),exp=r.choice((0,0,S.t+3)),**dict(dict(far=r.choice((0,0,S.t+99))),**k))
    def honest():
        S=W.F; fs,T=[],[]; hf=r.choice((0,.5,.9))
        for o in objs[::-1]+list(map(bare,pool[::-1])):
            def gone(f):
                if r.random()<hf or f.wid in{g.wid for g in fs} or why(native,S,fs+[f]) or not all(c.derive() for c in contents(S,f)): return 1
                fs.append(f)
            g={w for w,f in o.fs.items() if gone(f)}; u=o.cut(lambda f:f.wid in g); CT['cut']+=bool(g and u.tops)
            if u.tops and why(lambda:drop(u.P,items(u.P,[join(T+[u]).tops],(),join(T+[u]).ct(S))[0])): fs=[f for f in fs if f.wid not in u.fs]
            elif u.tops: T.append(u)
        CT['forms']+=len(fs); m=mint(); post('mine',lambda:mine(S,[join(T)]*bool(T),mint=m,to=r.choice(ds[::4]).tkey(4),more=10**6+sum(x[2] for x in m)-lg.SUB)) or EV.add('Live')
    def hostile():
        S=W.F; k=r.choice('sm vo dv vin cm dbl dbl fake thf thf seat end new late dev dev move omit cb coin coin'.split()); I=lambda X,e=1:r.choice([i for w in X for i in w['in'] if i['re']==e] or[{}]); d=r.choice((1,50,LIM,-50)); l=max(T0,S.t-r.choice((0,1,1,2,LA-1,LA-1,LA,3*LA)))
        def up(X,d=d): w=r.choice(X); w['vo'][1]=(w['vo'][1]+d)%2**64
        if k in('sm','vo','dv','vin','cm','omit'):
            ed=dict(sm=lambda X:up(X[d>99:]),omit=lambda X:up(X,50),vo=lambda X:(lambda v:(up(X[:1],-v),up(X[1:2],v)))(X[0]['vo'][1]+50),dv=lambda X:(I(X,0).update(v=50),up(X,50)),vin=lambda X:(lambda i:(i.update(v=i.get('v',0)+abs(d)),up(X[:1],abs(d)//2),up(X[1:2],abs(d)-abs(d)//2)))(I(X)),cm=0)[k]; j=r.randrange(4)
            x=zrel(Zh,plan(Zh,n=4),S,lambda f,X:(ed(X),refit(f,X))[1] if ed else f.but(cm=f.cm[:j]+[cmf(X[j//2]['ow'][j%2],f.al[j//2],j%2,X[j//2]['vo'][j%2]+50)]+f.cm[j+1:])); return post(k,lambda:forge(S,[pool[-1]],fs=[pool[-1].f,x.f]) if k=='omit' and pool else cover(x)) and EV.add('false form taken: '+k)
        if k in('dbl','fake'):
            L={o['c'] for o in Zh.notes(S)}; o=r.choice([o for o in Zh.notes(S,l,0) if o['c'] not in L and o['v']>9999] or must(0)); j=r.randrange(4); l=l if r.random()<.5 else S.t
            def ed(f,X):
                i=I(X); e=ix(f.l)
                if j<2: i['rd']=[S.file(y).read(le(num(Zh.nf(o,y))+2*j-1,32)) for y in range(i['b'],e)]
                if j==2: i.update(b=e,rd=[])
                return f.but(nf=[[name(rb(64)) for _ in x] for x in f.nf]) if k=='fake' else f
            return post(k,lambda:cover(zrel(Zh,Zh.plan(S,[],rb(32),ins=[o]),S,ed,l=l))) and EV.add('Dbl taken')
        if k=='coin':      # the thief holds the victim's clear view
            a=H[0]; c=a.coins(S) or must(0); j=r.randrange(4); p=(Zh if j<2 else a).plan(S,[],rb(32),ins=[],tin=[r.choice(c)],rt=r.choice((1,2))); x=zrel(Zh if j<2 else a,p,S,own=None if j<2 else()); return post(k,lambda:cover(Rel(x.f.but(ts=Zh.evid(p,dz.sig(4,x.f.m),cv=a.cv)),x.b,x.ab) if j else x))
        if k=='cb': return post(k,lambda:forge(S,[],mint=mint(),to=Z32,more=1)) and EV.add('Sup coinbase')
        if k=='move':
            a,b=r.sample(pool,2) if len(pool)>1 else must(0); q=r.choice('stubs aps a cm nf parts l b ab'.split()); must(a.f.n==b.f.n and a.f.R==b.f.R and len(a.f.nf)==len(b.f.nf) and a.f.m!=b.f.m and a.f.l!=b.f.l)
            return post(k,lambda:cover(Rel(a.f,b.b,a.ab) if q=='b' else Rel(a.f,a.b,b.ab) if q=='ab' else Rel(a.f.but(**{q:getattr(b.f,q)}),a.b,a.ab))) and EV.add('moved part taken')
        if k=='dev':
            a,p=r.choice(plans[-6:] or must(0)) if r.random()<.5 else(lambda a:(a,a.ask(plan(a,far=S.t-1))))(r.choice(H)); plans.append((a,p)); j=r.randrange(5); zo=owf(rb(32),ad(Zh)['pk']); must(a is not Zh)
            def ed(f,X):
                if j>2: X[0]['ow'][j-3]=zo; return refit(f,X) if r.random()<.5 else f.but(cm=[cmf(X[x//2]['ow'][x%2],f.al[x//2],x%2,X[x//2]['vo'][x%2]) for x in range(f.n)])
            return post(k,lambda:cover(zrel(a,p,S,ed,own=(),aps=p.ap,ts=p.ts,l=S.t if j<1 else l,fee=p.q['cap']+(j==1))))
        a=r.choice(H); p=plan(a,n=6); own=[zi]*(a.a.t>1); must(p.q['kd'] is None and not p.q['tin']); u=[i for i in range(len(a.devs)) if i not in own]; pl=dict(thf=own+u[:1],seat=own+u[:1],end=own,new=own*2,late=(own+[None]*2)[:2]+u[:1])[k]
        def ed(f,X):
            for w,y in zip(X,p.zs): w['Y']=Fz(y)
            seats(X,(pl+[None]*9)[:len(X)],a.a,a.key); k=='seat' and X[len(own)].update(Y=Fz(p.zs[0])); return refit(f,X)
        post(k,lambda:cover(zrel(a,p,S,ed,own=own,aps={len(own):plans[-1][1].ap[0]} if plans and r.random()<.2 else{})))
    for i in range(MD+3): honest()
    for i in range(ev('STEPS',220)):
        x=r.random(); S=W.F
        try:
            if x<.25: a=r.choice(AC); p=plan(a); k=r.random()<.5; pr=a.prove(a.ask(p) if k else p,S,rb(32)); plans.append((a,p)); pool.append(rrel(a.release(p if k else a.ask(p),pr,S).wire())); CT['pay']+=1
            elif x<.32: a,p=r.choice(plans[-5:] or must(0)); pool.append(a.release(p,a.prove(p,S,rb(32),fee=r.choice((None,p.q['cap']))),S)); CT['again']+=1
            elif x<.46:
                must(not isQ(S.t)); L=[o for o in list(map(bare,pool[-5:]))+objs[-3:] if r.random()<.6 and not why(native,S,o.forms())]; must(L and not why(native,S,[f for o in L for f in o.forms()])); o=join(L); o.check(S); objs.append(robj(merge(S,o,levels=r.choice((1,9)),batch=r.choice((1,None))).wire()).check(S)); CT['merge']+=1
            elif x<.62: honest()
            elif x<.66: k=r.choice((1,2,3,DL,DL)); must(W.P.t-k>=W.P.hi-DL and k<=len(W.P.un)); W.back(k); CT['reorg']+=1
            else: hostile()
        except Bad: pass
        except AssertionError: EV.add('twin or assert '+traceback.format_exc()[-200:])
        del pool[:-8],objs[:-5]
        if EV: break
    CT['blocks']+=W.n[0]; CT['refused']+=W.n[1]; return EV
for D_ in os.environ.get('DEL','').split(','):
    with off('h.live','h.deep','h.old','h.tail','h.retry',*D_.split('+')):      # hosts re-prove spent plans too (clones, hostile hosts)
        k=0
        for s in range(SEED,SEED+ev('RUNS',10)):
            e=walk(s); k+=bool(e)
            if e or not D_: print(D_,'seed',s,e or 'no event',flush=True)
            if e and D_: break
    print('COUNT',os.environ.get('BR'),RE or 'stub',D_,'runs with events',k,dict(sorted(CT.items())) if not D_ else '')
