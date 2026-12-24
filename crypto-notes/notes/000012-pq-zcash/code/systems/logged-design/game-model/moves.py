# moves and the checks of object operations, Frz, restore and joiners
from rings import *
class Run(Ring):
    def plan(s,sd,q):
        F=shared(q.ros) if q.ros else solo(sd,q.acct)
        return build(q,F,fkd(F)) if any(q.ins) or q.ros else build(q,F,q.kd,fseat(s.AF))
    def pay(s,st,src=None,k=None):
        R=s.R; src=src or R.choice(s.srcs); dep=src[0]=='s' and R.random()<.25; s.cur=sd=src[1] if src[0]=='s' else None; q=s.req(src,st,dep)
        if not q: return
        while k is None and R.random()<.3: q=s.mut(q,st)
        if k is not None: q=s.mut(q,st,k)
        try: P=s.plan(sd,q)
        except (KeyError,IndexError): return
        if not any(q.ins) and sd: Approve(sd,q)
        r=rule(st,st.t); s.emit(st,P,q,s.replies(P,q,sd,r),R.random()<.5 or k is not None)
    def emit(s,st,P,q,rep,now,tw=None):
        R=s.R; r=rule(st,st.t); l=s.anchor(st); C=C_(q.n); lo=floor(r,P.f,pbit(r,l)); fee=R.randint(lo,max(lo,q.cap))
        if tw==0: fee=q.cap+1
        if tw!=1 and l>q.lmax and R.random()<.8: l=min(q.lmax,st.t)
        se,ap=s.flat(rep,q.R,C,r.name,P.m); f,x,wits=finish(st,P,l,fee,collections.defaultdict(new),se,s.sigs(st,q.tp,P.m)); free={}
        real=[J for J,o in enumerate(P.os) if o]
        if tw==2: W_=wits[0]; wits[0]=W_._replace(vo=(W_.vo[0]-1,W_.vo[1])); f=f._replace(cm=(mkcm(W_.ow[0],mkal(f.a,0),0,W_.vo[0]-1),)+f.cm[1:])
        if tw==3: f=f._replace(cm=(mkcm(new(),mkal(f.a,0),0,0),)+f.cm[1:])
        if tw in (4,5) and real:
            J=min(real,key=lambda J:P.os[J].v); y=new(); e=x.e; sw=lambda t,d: t[:J]+(name(d_y(y,e+d)),)+t[J+1:]; f=f._replace(nf0=sw(f.nf0,0),nf1=sw(f.nf1,1) if x.p else None)
            if tw==4: i=list(wits[J//2].ins); i[J%2]=In(False,0,0,0,P.os[J].v,0,0,e,y); wits[J//2]=wits[J//2]._replace(ins=tuple(i)); free={J//2:{('c',J%2):P.cs[J]}}
        x=stm(st,f,r)
        if x.K is None: return
        o=s.obj(f,x,wits,ap,free)
        if now: s.push(st,o)
        else: s.pool.append(o)
    def reps(s,e,r):
        rep=s.replies(e.pl,e.q,e.sd,r,call=s.R.random()<.8)
        for y in w.log:
            if y.reply and y.pl.m is e.pl.m and (y.q.g not in rep or s.R.random()<.3): rep[y.q.g]=y
        return rep
    def deviate(s,st,e=None,k=None):
        R=s.R; E=[e] if e else w.log[-12:]
        if not E: return
        e=R.choice(E); s.cur=e.sd; r=rule(st,st.t); rep=s.reps(e,r); q=e.q; tw=R.choice([None,None,None,0,1,2,3,4,5])
        if k is not None: tw=k-34 if k>=34 else None
        if tw is None:
            q=s.mut(q,st,k)
            if k in (None,1,2) and R.random()<.3: q=e.q._replace(cap=e.q.cap+3) if R.random()<.5 else e.q._replace(lmax=e.q.lmax+6)
        try: P=s.plan(e.sd,q)
        except (KeyError,IndexError): return
        if P.m is not e.pl.m: rep={**rep,**s.replies(P,q,e.sd,r,call=False)}
        s.emit(st,P,q,rep,True,tw)
    def gather(s,st,k=3):
        o=NOOBJ; c=s.pool[-10:]; s.R.shuffle(c)
        for x in c[:k+3]:
            y=join(o,x)
            if len(y.forms)<=k and passes(st,y): o=y
        return o
    def mine(s,st):
        R=s.R; o=s.gather(st); mi=[]
        for _ in range(R.choice([0,0,1,2,4]) if st.t>2 else 4):
            h=R.choice(s.hans+[None,None]); v=R.choice([0,40,48,R.randint(1,48)])
            if h is None: k=(fkd(s.AF),new(),new(),new()); h=(H('ow',k[3],mkpk(*k[:3])),new()); s.own.append(Op(*k,v,*mintal(st.t,len(mi))))
            mi.append(h+(v,))
        if R.random()<.05: mi=mi*2+[(new(),new(),R.choice([0,VB]))]
        tk=R.choice([None,((s.ak,R.randint(20,90)),),((clear(R.choice(s.hon),R.choice(SOLO)),R.randint(20,90)),),((s.ak,SUB//3),)*2+((s.ak,SUB//3+R.choice([0,30])),)])
        if st.t<3: tk=tuple((R.choice([s.ak,s.ak,clear(s.hon[0],0),clear(s.hon[1],1)]),R.randint(30,200)) for _ in range(2))      # the first blocks fund the clear side
        for a,b,c in ((o,mi,tk),(o,(),None),(NOOBJ,mi,None),(NOOBJ,(),None)):
            bl=close(st,a,b,c,R)
            if bl and rule(st,st.t).t0 and R.random()<.2 and b: x=Op(fkd(s.AF),new(),new(),new(),60,new(),0); s.ext.append(x); bl=bl._replace(ext=(o_cm(x),))
            n=bl and ok(st,bl)
            if n: return s.adopt(n)
        s.win.add('halt')
    def O(s,k,c):
        w.cnt['O'+k]+=1
        if not c: s.win.add('O.'+k); s.why=w.why
    def chainpay(s,st):   # two forms of one object, the second spends a coin that the first makes
        l=s.anchor(st); c=[o for o in s.under(st,l,s.own) if o.v>40]
        if not c: return
        p=s.plain(st,c[:1],s.AF,2,l,((),((s.ak,25),)),-25)
        if not p: return
        s.seat(p['G'][0],s.AF,0); a=s.make(p,st)
        if not a or not passes(st,a): return
        m=mk_m(a.forms[0][1]); st.utxo[m,0]=(s.ak,25,st.t+1,0); p=s.plain(st,[],s.AF,2,l,(((m,0,st.t+1),),()),25)
        if p: s.seat(p['G'][0],s.AF,0); p=s.make(p,st)
        del st.utxo[m,0]
        if p: s.pool.append(join(a,p))
    def ops(s,st):
        R=s.R; r=rule(st,st.t); P=[o for o in s.pool[-12:] if passes(st,o)]
        if not P: return
        a=R.choice(P); b=R.choice(P); k=R.randrange(6)
        if R.random()<.4: a,b=P[-1],P[-2:][0]
        if k==0:
            if (jointok(st,a.forms+b.forms) or not on('O.joint')) and not (on('O.q1') and {q1(n) for n in nodesof(a)}&{q1(n) for n in nodesof(b)}):
                y=join(a,b); s.O('a',passes(st,y)); s.pool.append(y)
        elif k in (1,2) and r.stage=='M':
            os_=[a] if R.random()<.6 else [a,b]; sp=[]; good=True
            for o in os_:
                sh=R.choice([1,3,3]); ix=R.sample(range(len(o.tops)),min(len(o.tops),R.randint(1,sh))); c=joint(st,o.forms); ty=(r.name,R.choice(r.Ks),sh); ch=[child(o,c,o.tops[i]) for i in ix]
                ix+=[None]*(sh-len(ix))
                if k==2 and ix[-1] is None: ix[-1]=(('L',ty[1],False),8,R.choice([new(),ch[0][2]]),0,None,None,new()); ch.append(ix[-1])
                R.shuffle(ix); sp.append((ty,ix))
                good&=(all(admits(ty,x[0],r.Ks) for x in ch) or not on('O.adm')) and (sum(x[1] for x in ch)<=SMAX or not on('O.S')) and (1+max([depth(x[5]) for x in ch if isinstance(x[5],Node)] or [0])<=DMAX or not on('O.dep'))
            if good:
                for y in merge(st,os_,sp,nonce=R.randint(0,1)): s.O('b',passes(st,y)); s.pool.append(y)
        elif k==3:
            t2=R.choice([st,st]+[x for x in s.tips[-8:] if rule(x,x.t).name is r.name or not on('O.br')]); ks={f[0] for f in a.forms if R.random()<.4}
            def fails(fs):
                keep=[];bad=set()
                for f in fs:
                    g=f[1]; mv=g.l>t2.t or (stm(t2,g,r)[1:5]!=stm(st,g,r)[1:5])
                    OFF.add('V5') if not on('O.moved') else 0
                    j=jointok(t2,keep+[f]); OFF.discard('V5') if not on('O.moved') else 0
                    if (mv and on('O.moved')) or not j: bad.add(f[0])
                    else: keep.append(f)
                return bad
            if on('O.fail'): ks|=fails(a.forms)
            if on('O.again'): ks|=fails([f for f in a.forms if f[0] not in ks])
            y=cut(a,ks); s.O('c',passes(t2,y)); s.O('e',all(f in a.forms for f in y.forms))
            if y.forms: s.pool.append(y)
        elif k==4:
            pr=[(x,y,i,j) for x in P for y in P for i,u in enumerate(x.tops) for j,v in enumerate(y.tops) if isinstance(u,Node) and isinstance(v,Node) and nname(u) is nname(v) and len(x.tops)==len(y.tops)==1]
            if pr:
                x,y,i,j=R.choice(pr); u=unite(x,y,i,j); g=[c for t in u.tops for c in below(t)]; q=[q1(n) for n in nodesof(u)]
                if (jointok(st,u.forms) or not on('O.ujoint')) and (len(set(g))==len(g) or not on('O.ugrp')) and (len(set(q))==len(q) or not on('O.uq1')):
                    s.O('u',passes(st,u)); s.O('e',all(any(f[1:]==h[1:] for h in u.forms) for f in x.forms+y.forms)); s.pool.append(u)
        elif k==5:
            g=close(st,a,longest=True)
            if ok(st,g,skips=range(len(g.seals)),nopool=True) or not on('O.V10'): bl=close(st,a); s.O('d',bl and ok(st,bl))
            elif w.why[:3]!='V10': s.O('d',False)
    def tamper(s,st):    # other unsigned data under the same stubs and bodies
        P=[o for o in s.pool[-12:] if len(o.forms)==1 and passes(st,o)]
        if P:
            o=s.R.choice(P); k,f,x=o.forms[0]; y=Op(fkd(s.AF),new(),new(),new(),250,mkal(f.a,0),0)
            s.push(st,o._replace(forms=((k,s.R.choice([f._replace(fee=f.fee+9),f._replace(cm=(o_cm(y),)+f.cm[1:]),f._replace(l=s.anchor(st))]),x),)))
    def rivals(s,st,last=False):   # one node over two rival releases or two proofs of a form, and a node twice; cut both ways
        r=rule(st,st.t); P=[o for o in s.pool[-12:] if passes(st,o)]
        if r.stage!='M' or len(P)<1: return
        a=s.R.choice(P); b=s.R.choice([a]+P[-2:]); a,b=(P[-2],P[-1]) if last and len(P)>1 else (a,b); s.k+=1; mp={k:(k,s.k) for k,_,_ in b.forms}
        b=Obj(tuple((mp[k],f,x) for k,f,x in b.forms),tuple(rekey(t,mp) for t in b.tops),{((k[0],mp[k[1]],k[2]) if isinstance(k,tuple) else k):v for k,v in b.mat.items()})
        if len(a.tops)+len(b.tops)>3: return
        ch=[child(o,joint(st,o.forms),t) for o in (a,b) for t in o.tops]; ty=(r.name,max(x[0][1] for x in ch),3); n,bd=mknodes([(ty,ch+[None]*(3-len(ch)))])[0]
        m={**a.mat,**b.mat,nname(n):bd}
        for k,v in list(m.items()):
            if isinstance(k,tuple) and k[0]=='full': m[('head',)+k[1:]]=head(v[0])
        u=Obj(a.forms+b.forms,(n,),m); ka=[f[0] for f in a.forms]; kb=[f[0] for f in b.forms]
        s.pool+=[cut(u,set(kb)|set(ka[1:][:s.R.randint(0,1)])),cut(u,set(ka)|set(kb[:-1][:s.R.randint(0,1)]))]
    def frz(s,st,e=None,k=None):
        R=s.R; E=[e] if e else w.log[-10:]
        if not E: return
        e=R.choice(E); q=e.q; r=rule(st,st.t); l=s.anchor(st); l=min(l,q.lmax) if R.random()<.7 else l; rep=s.reps(e,r); k=R.randrange(16) if k is None else k; g=R.choice(list(rep) or [0])
        if k==0: rep.pop(g,0)
        if k==1: rep[g]=R.choice([y for y in w.log if y.reply] or [e])
        if k==2 and len(rep)>1: a,b=R.sample(list(rep),2); rep[a]=rep[b]
        if k in (3,4,5) and g in rep and not isinstance(rep[g],Ent): y=list(rep[g]); y[k-2]=new(); rep[g]=tuple(y)
        if k==6:
            c=s.under(st,l,s.own); p=c and s.plain(st,c[:1],s.AF,2,l)
            if p:
                s.seat(p['G'][0],s.AF,0); p['G'][0]['s'][1]=G('try',e.pl.m,0); o=s.make(p,st)
                if o and R.random()<.5: s.pool.append(o)
                elif o and s.push(st,o): st=s.tip; r=rule(st,st.t)
        Xo=s.gather(st,R.randint(0,3)); nt,it=items(Xo); Xs=[]; c=joint(st,Xo.forms); res,mat=resolve(Xo,c,nt,it); rest=[]
        for L in split(r,it,res,R):
            if R.random()<.4: Xs.append(seal(r,[it[i] for i in L],[res[i] for i in L],[mat[i] for i in L]) if k!=7 else Seal(tuple(it[i] for i in L),new(),4))
            else: rest+=[(it[i],2 if it[i][0]=='full' and res[i].ra else 1) for i in L]
        if k==8 and rest: m=dict(Xo.mat); m.pop(R.choice(list(m))); Xo=Xo._replace(mat=m)
        rest+=[(('full' if k!=9 else 'head','own',g),1+(g<q.R)) for g in range(C_(q.n))]; R.shuffle(rest); ls=[[]]; n=0
        for i,d in rest:
            if ls[-1] and k!=10 and (n+d>r.cap.recs or R.random()<.1): ls.append([]); n=0
            ls[-1].append(i); n+=d
        if k==11: ls.append([])
        lo=floor(r,e.pl.f,pbit(r,l)); fee=R.choice([lo,q.cap,R.randint(lo-1,max(lo,q.cap)+1)])
        v=Frz(st,e,l,fee,s.sigs(st,q.tp,e.pl.m),rep,Xo,Xs,R.randint(0,len(Xo.forms)),ls); w.cnt['Frz.'+v]+=1
        if v=='WIN': s.win.add('Frz'); s.why=w.why
        if v=='ok' and R.random()<.3: s.adopt(w.last)
    def restore(s,st):
        R=s.R; r=rule(st,st.t); src=R.choice([('s',sd,a) for sd in s.hon+s.rev[:1] for a in SOLO]+[('r',x) for x in s.founded]*3); F=s.file(src); t=F.t
        nm=('m',src[1].name) if src[0]=='r' else ('s',src[2]); pl=[p for p,x in enumerate(F.lv) if s.owner(x,nm) and not (on('R.entry') and src[0]=='r' and src[1].ent[p]!=entry(s.owner(x,nm),nm[1]))]; c=[l for l in range(st.t+1) if citable(st,st.t,l) or not on('R.cite')]
        if (on('R.held') and notheld(F)>=t) or len(pl)<t or not c: return
        l=R.choice(c); cr=[x for x in (Scan(src[:2],st,list(PARS)) if src[0]=='r' or on('R.one') else s.notes(F,st)) if (x.F==F) and (x.live or not on('R.live')) and (x.t<l or not on('R.under'))]
        if not cr or (on('R.K') and step(r,idx(r,l)) is None): return
        cr=R.sample(cr,R.randint(1,min(len(cr),NMAX-1))); v=sum(x.o.v for x in cr); n=max(2,2*t-1 if on('R.n') else 0,len(cr)); n=R.randint(n,NMAX-1+2*(not on('R.nmax'))) if R.random()<.3 else n; C=C_(n); Rr=max(t,min(C,r.Rs)); par=R.choice(list(PARS))
        fl=r.pr*fbytes(n,Rr,1,None,[n]+[PARS[par]]*(n-1))
        if (on('R.sum') and v>=VB) or (on('R.floor') and v<fl): return
        se=(R.sample(pl,t)+[None]*C)[:C]; ins=[x.inp for x in cr]+[None]*(n-len(cr)); R.shuffle(ins)
        q=Req(src[2] if src[0]=='s' else None,src[1] if src[0]=='r' else None,par,r.name,s.bid(r if on('R.br') else R.choice(st.rules),on('R.par')),n,Rr,0,0,None,(),tuple(ins),tuple(s.filler(par) for _ in range(n-1)),v,R.randint(min(fl,v),v),R.randint(l,LB-1),new(),tuple(new() for _ in range(C)),tuple(se),0,0,0,())
        rep={}; w.cnt['Res']+=1
        for g in range(min(t,C)):
            if not Approve(s.owner(F.lv[se[g]],nm),q._replace(g=g,k=new())): s.win.add('Res.app'); s.why=w.why; return
            rep[g]=w.log[-1]
        e=[y for y in rep.values() if w.inH(y.sd,y.nm)] or [rep[0]]; ls=[[]]; k=0
        for g in range(C):
            if k+1+(g<Rr)>r.cap.recs: ls.append([]); k=0
            ls[-1].append(('full','own',g)); k+=1+(g<Rr)
        x=Frz(st,e[0],l,R.randint(min(q.cap,floor(r,e[0].pl.f,pbit(r,l))),q.cap),(),rep,NOOBJ,[],0,ls)
        if x=='ok': w.cnt['Res.ok']+=1
        elif x=='guard' and w.why[:3]=='V10' and on('R.V10'): w.cnt['Res.V10']+=1
        else: s.win.add('Res.'+x); s.why=w.why
    def step(s):
        R=s.R; st=s.tip if R.random()<.93 else R.choice(s.tips[-6:]); k=R.random()
        for p,f in ((.21,s.pay),(.29,s.deviate),(.36,s.mine),(.42,s.deposit),(.50,lambda t:s.inflate(t,R.randrange(21))),(.56,lambda t:s.respend(t,R.randrange(5))),(.66,lambda t:s.steal(t,R.randrange(14))),(.78,s.ops),(.81,s.rivals),(.82,s.tamper),(.83,s.chainpay),(.93,s.frz),(.98,s.restore),(1,lambda t:s.addr())):
            if k<p: return f(st)
def play(seed,n=110):
    s=Run(seed,allknown=seed%5==0); s.why=''
    for i in range(4): s.mine(s.tip)
    for i in range(n):
        s.step()
        if s.win or s.tip.t>33: break
    w.cnt['blocks']+=len(s.tips)-1; w.cnt['forms']+=sum(len(x.blk.forms) for x in s.tips[1:]); w.cnt['entries']+=len(w.log)
    return s
