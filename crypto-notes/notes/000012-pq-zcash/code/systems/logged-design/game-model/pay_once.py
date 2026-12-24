# paying once. Events: an older plan is mined beside the new one and (1), host with an intact disk, was neither held nor shown, or was named as replaced, (2), host after a doubt, its record was not shown; (3) a record shown as sure is not mined; (4) a true record fails its rebuild; N: a private plan is mined off its releases. Honest host on the chain, hostile forks, loans, clones, plants
from moves import *
NEAR=2; DEEP=2; FIN=2
class E_: pass
def rebuild(F,f,cr,J,s,bid):
    rec=cr.rec[J-1]
    if s.par not in bid.scan or rec[0]!='s' or rec[2] is not fp(s): return None
    al=mkal(f.a,J//2); coin=G(G(F.vr,'og'),'coin',s.par,s,cr.inp.lab,J); K=kK(s.par,H('kk',s.ek,coin),H('ct',s.ek,coin),s.ek,s.pk,s.lb,s.sa)
    b=f.parts[J][1]; y=unX(H('pd',K,al,J),b[0]) if isinstance(b,tuple) else None
    if y is None: return False
    p,rcm=mkpart(s,coin,y[0],y[1],al,J); return p==f.parts[J] and (y[0],y[1][:1])==(rec[1],rec[3]) and mkcm(H('ow',rcm,s.pk),al,J%2,y[0]) is f.cm[J]
class On(Run):
    def addr(s): pass
    def setup(s,mode,shallow):
        w.inH=lambda a,b: a in s.hon; s.mode=mode; s.sh=shallow; s.sd=s.hon[0]; s.ck=[clear(s.sd,a) for a in SOLO]; s.LAM=max(r.Lam for r in s.tip.rules)
        s.hans=[mkhan(solo(s.sd,HAC),p,new()) for p in PARS]; s.pay_=[mkstr(solo(s.rev[0],0),p,new()) for p in PARS]; s.mine_=[mkstr(solo(s.sd,a),'pA',new()) for a in (0,HAC)]
        s.ent=[];s.all_=[];s.floor=0;s.ver=0;s.show=None;s.tmax=0;s.born={};s.strs=s.mine_;s.srcs=[('s',s.rev[0],HAC)];s.hans.append(mkhan(solo(s.rev[0],HAC),'pA',new()))
    def com(s,a,b):
        while a is not b:
            if a.t>=b.t: a=a.par
            else: b=b.par
        return a.t
    def parent(s):
        c=s.tips[-12:] if s.R.random()<.25 else [s.tip]
        if s.sh: c=[x for x in c if all(y.t-s.com(x,y)<DEEP+9*(not on('W.shallow')) for y in s.tips[-12:])]
        return s.R.choice(c) if c else max(s.tips,key=lambda x:x.t)
    def adopt(s,n):
        s.tip=n; s.tips.append(n)
        for k in n.utxo: s.born.setdefault(k,n.t-1)
        A={x.f.a:x for c in chain(n) for x in c.info}
        for q in s.all_:
            if q.P.f.a not in A: continue
            if not q.lent and not q.seen:
                w.cnt['N']+=1
                if A[q.P.f.a][1:4] not in q.rel: s.win.add('N')
            if q.show is None or q.seen or (q.lent and not s.sh): continue
            for a,m in q.show['sure']:
                w.cnt['3']+=1
                if a not in A or A[a].m is not m: s.win.add('(3)')
            for p in q.show['before']:
                if p.P.f.a in A:
                    w.cnt['both'+s.mode]+=1
                    if s.mode=='1':
                        if p.seen and not p.lent and on('O.seen'): continue
                        if not (p in q.show['ent'] or q.show['rows'].get(p.P.f.a)==p.P.rec) or p in q.goals: s.win.add('(1)'); s.why=('seen' if p.seen else '','lent' if p.lent else '','named' if p in q.goals else 'unshown')
                    elif q.show['rows'].get(p.P.f.a)!=p.P.rec: s.win.add('(2)'+q.show['how'])
    def anc(s,v,l):
        while v.t>l: v=v.par
        return v
    def rows(s,v,l):
        a=s.anc(v,l); cr=[c for c in Scan(('s',s.sd),a,list(PARS)) if c.inp.kind=='c']; fm={(c.t-1,k):x for c in chain(a) for (k,_,_),x in zip(c.blk.forms,c.info)}; rows={};sure=[]
        for c in cr:
            x=fm[c.pos[1:3]]
            if c.sure or on('D.marked'): rows[x.f.a]=c.rec
            if c.sure: sure.append((x.f.a,x.m))
            for p in s.all_:
                if p.P.m is x.m:
                    for J,o in enumerate(p.q.outs,1):
                        if o[0]=='s':
                            w.cnt['4']+=1
                            if rebuild(c.F,x.f,c,J,o[1],Bid('b2',0,('pA','pB'),('pB',))) is not True: s.win.add('(4)')
        return dict(l=l,rc=v.rs[l],rows=rows,sure=sure,ent=list(s.ent),before=list(s.all_),ver=s.ver,named=[],how='')
    def mkplan(s,v,show,goals,lent,far,force=None):
        R=s.R; l=v.t-DEEP; r=rule(v,v.t)
        if l<0: return
        lock={c for e in s.ent if not e.er and on('O.lock') for c in e.P.cs+tuple(a[:2] for a in (e.q.tp or ((),))[0])}; a=R.choice([0,HAC,HAC]); F=solo(s.sd,a)
        cr=[c for c in ScanF(F,v,list(PARS),True,True,a==HAC) if c.live and (c.t<l or not on('H.deep')) and o_c(c.o) not in lock]; co=[(k,c) for k,c in v.utxo.items() if c[0] is clear(s.sd,a) and c[3]<=v.t and s.born[k]<l and k not in lock]
        cr=R.sample(cr,min(len(cr),R.randint(0,2))); co=R.sample(co,min(len(co),R.randint(0,1) if cr else 1))
        if force: a,cr,co=force
        if (not cr and (not co or lent)) or len(cr)>=NMAX: return
        n=max(2,len(cr)); C=C_(n); Rr=min(C,r.Rs); tp=(tuple(k+(c[2],) for k,c in co),()) if co else None; st=R.choice(s.pay_+s.mine_[:1]); tot=sum(c.o.v for c in cr)+sum(c[1] for _,c in co); vv=R.randint(0,5)
        q=Req(a,None,'pA',r.name,s.bid(r,True),n,Rr,-sum(c[1] for _,c in co),0,tp,tuple(c[:2] for _,c in co),tuple([c.inp for c in cr]+[None]*(n-len(cr))),(('s',st,vv,('a','b')),)+tuple(s.filler() for _ in range(n-2)),tot-vv,r.pr*(4*n+5),l+(9 if far else NEAR),new(),tuple(new() for _ in range(C)),(0,)+(None,)*(C-1),0,new(),fkd(s.AF),())
        if not Approve(s.sd,q): return
        e=E_(); e.q=q; e.P=s.plan(s.sd,q); e.rep={0:w.log[-1]} if cr else s.replies(e.P,q,s.sd,r); e.lent=lent; e.far=far; e.seen=False; e.sent=[]; e.rel=set(); e.er=False; e.show=show; e.goals=goals; e.clone=False; e.ss=collections.defaultdict(new)
        s.all_.append(e); s.ent.append(e); s.ver+=1; s.tmax=max(s.tmax,l); return e
    def prove(s,e,v,l):
        r=rule(v,v.t)
        if e.q.br is not r.name or not 0<=l<=e.q.lmax or not citable(v,v.t,l): return
        se,ap=s.flat(e.rep,e.q.R,C_(e.q.n),r.name,e.P.m); f,x,wi=finish(v,e.P,l,s.R.randint(floor(r,e.P.f,1),e.q.cap),e.ss,se,s.sigs(v,e.q.tp,e.P.m))
        if x.K is None: return
        pr=provef(x,wi,new())
        if pr: s.k+=1; return release(s.k,f,pr[0],pr[1],ap),x
    def end(s,e,l): return s.LAM-(not on('O.Lam'))+(e.q.lmax if e.lent and on('O.endlent') else max(a for a,_ in e.sent)) if e.sent or (e.lent and on('O.lent')) else (0 if e.er or l>e.q.lmax else 99)
    def send(s,e,v):
        l=v.t-DEEP
        if l<0 or (e.er and on('O.void')): return
        if e.show and not e.lent:
            if on('O.ext') and not (l>=e.show['l'] and v.rs[e.show['l']] is e.show['rc']): return
            a=s.anc(v,l); xs=[x for c in chain(a) for x in c.info]
            for p in e.goals:
                if any(x.f.a==p.P.f.a for x in xs) and on('O.mined'): e.er=True; return
                nm={name(o_y(o,f)) for o in p.P.os if o for f in range(FMAX+1)}; i,j=tid(p.q.tp),tid(e.q.tp)
                if not ((set(p.P.cs)&set(e.P.cs))-{0} or (i is j and (i!=0 or not on('O.id0'))) or any(nm&set(x.f.nf0) and x.f.a!=p.P.f.a for x in xs) or s.end(p,l)<=l or (p.q.br is not e.q.br and [r.t0 for r in v.rules if r.name is p.q.br]<[rule(v,v.t).t0] and (e.show['l']>=rule(v,v.t).t0 or not on('O.died'))) or ((not p.lent or not on('O.unlent')) and all((a_<=l or not on('O.below')) and (a_>v.t or v.rs[a_] is not rc) for a_,rc in p.sent)) or not on('O.clash')): return
        o=s.prove(e,v,l)
        if not o or not jointok(v,o[0].forms): return
        e.sent.append((l,v.rs[l])); s.tmax=max(s.tmax,l)
        if s.R.random()<.9: e.rel.add(o[1][1:4]); s.pool.append(o[0])
    def hostile(s):
        R=s.R; k=R.random(); v=s.parent()
        if k<.3:
            c=[e for e in s.all_ if ((e.lent or e.seen) and e.rel) or e.clone or (e.seen and any(e.P.os))]
            if c:
                e=R.choice(c); o=s.prove(e,v,max(0,min(v.t,e.q.lmax)-R.randint(0,1)))
                if o: s.pool.append(o[0]); e.clone and e.rel.add(o[1][1:4])
        elif k<.4:      # a holder of vr plants a change with records of its choice, or pays the wallet
            src=s.srcs[0]; q=s.req(src,v)
            if q:
                F=s.file(src); P=build(q._replace(over=tuple((('keys',J),keys(F.vr,i.par,i.kind,i.lab)) for J,i in enumerate(q.ins) if i)),solo(s.sd,R.choice(SOLO+(3,))),fkd(F),fseat(F))._replace(F=F) if R.random()<.5 else s.plan(src[1],q)
                z=kz(src[1],('s',HAC)); g=q.seats.index(0); s.emit(v,P,q,{g:(Fk(z),UW,q.k)+aprove(q.br,P.m,g,z,q.k,new())},False)
        else:
            sv=s.pool; s.pool=[o for o in sv[-14:] if R.random()<s.greed]; s.mine(v); s.pool=sv
    def host(s,v=None,k=None):
        R=s.R; v=v or R.choice([s.tip]*4+s.tips[-5:]); k=R.randrange(7) if k is None else k; l=v.t-DEEP
        if l<0: return
        if s.mode=='1':
            if k==0 and (l>=s.floor or not on('O.floor') or s.sh):
                s.show=h=s.rows(v,l); h['named']=[e for e in s.ent if R.random()<.6]
                for e in h['named']: e.er=e.er or on('O.erase')
            elif k==1 and s.show and (s.show['ver']==s.ver or not on('O.ver')):
                h=s.show; e=s.mkplan(v,h,h['named'],(not h['named'] or not on('O.nolend')) and R.random()<.35,False)
                if e: e.seen=R.random()<.4; h['before']=s.all_[:-1] if not on('O.ver') else h['before']
            elif k==2 and s.ent:
                e=R.choice(s.ent); en=s.end(e,l)
                if not any(e in x.goals for x in s.ent) and e not in (s.show or {}).get('named',()) and l>=en+(FIN if on('O.fin') else 0): e.er=True; s.floor=max(s.floor,en); s.ent.remove(e)
            elif s.ent: s.send(R.choice(s.ent[-3:]),v)
        elif s.ph==0:
            if k<2:
                far=R.random()<.25; e=s.mkplan(v,None,[],not far and R.random()<.3,far)
                if e: real=any(e.P.os); e.seen=real and (not far or s.sw or not on('D.farseen')) and R.random()<.4; e.clone=(not far or s.sw or not on('D.farcopy')) and R.random()<.4
            elif k<6 and s.ent: s.send(R.choice(s.ent[-3:]),v)
            elif s.ent and R.random()<.5: s.doubt()
        elif s.q is None:
            if s.sw:
                if l<s.ts: return
                l2=R.randint(s.ts,l) if on('D.tip') else v.t; a=s.anc(v,l2 if on('D.below') else v.t); cr=[c for c in Scan(('s',s.sd),a,list(PARS)) if c.live and c.t<s.ts]; co=[(k,c) for k,c in a.utxo.items() if c[0] in s.ck and s.born[k]<s.ts and on('D.coin')]
                ac={c.F for c in cr}|{solo(s.sd,x) for x in SOLO for _,c in co if c[0] is clear(s.sd,x)}; cr=cr if on('D.each') else cr[:1]
                if len(ac)>1 and on('D.any'): return
                b=[x for x in SOLO if cr and solo(s.sd,x)==cr[0].F] or [x for x in SOLO if co and co[0][1][0] is clear(s.sd,x)]; cr=[c for c in cr if c.F==cr[0].F]; co=[c for c in co if c[1][0] is clear(s.sd,b[0])]
                h=s.rows(v,l2); h['how']='sweep'; s.q=s.mkplan(v,h,[],False,False,(b[0],cr,co) if b else None)
            elif l>=s.ts+s.LAM+(NEAR if s.copy else 0)-(not on('D.wait')): s.q=s.mkplan(v,s.rows(v,l),[],False,False)
        elif k<5: s.send(s.q,v)
        elif R.random()<.3: s.doubt(keep=not on('D.newt'))
    def doubt(s,keep=False):
        s.ph=1; s.q=None
        for e in s.ent: e.er=True
        s.ent=[]
        if not keep: s.ts=s.tmax
        s.copy=any(e.lent or e.seen or e.clone for e in s.all_)
def play(seed):
    s=On(seed,stage='Q',nbr=seed%3==0); s.why=''; m='12'[seed%2]; s.sw=m=='2' and seed%4==3; s.setup(m,s.sw or seed%8==0); s.ph=0; s.greed=s.R.choice([.1,.3,.6]); R=s.R
    if s.sw: s.hans=s.hans[1:]+s.hans[-1:]*3
    for i in range(4): s.mine(s.tip)
    for i in range(110):
        (s.host if R.random()<.62 else s.hostile)()
        if s.win or s.tip.t>25: break
    return s
