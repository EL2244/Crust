# ideal world: F with the leak inside
from simulator import *
class Sy(tuple): pass
class Ideal(Base):
    def __init__(s,*a):
        Base.__init__(s,*a); s.sy={}; s.inv={}; s.sim=Sim(s.xs,s.file); s.strs={}; s.fo={}; s.stub={}; s.tup={}; s.ts={id(s.g):({},[],set())}; s.mv=[]; s.han={}; s.done=set(); s.cs={}; s.rep=collections.defaultdict(set)
    def op(s,*k):
        if k not in s.sy: s.sy[k]=y=Sy((len(s.sy),)); s.inv[y]=k
        return s.sy[k]
    def x(s,r,y,*a): return hc(s.seed,s.inv[y][1]) if r=='ord' else H('$xi',r,y,*a)
    def xs(s,r,y,*a):
        if y not in s.told: raise Halt('Sim reads untold '+r)
        return s.x(r,y,*a)
    def T(s,v):
        if isinstance(v,Sy): s.told.add(v)
        elif isinstance(v,CT):
            for y in parts(v): s.T(y)
        return v
    def file(s,k,a,b):
        if k=='str': s.strs.setdefault(a,s.inv[b][1])
        if k=='stub': s.stub.setdefault(a,b)
        if k=='out' and a not in s.fo: s.fo[a]=b; u=s.otup(s.inv[a[0]][1],a[1],a[2] if len(a)>2 else 0,b[2]); (isinstance(u[0],Str) and on('F.zstr')) or s.tup.setdefault(b[0],u)
    def seedof(s,i,nm): return s.cs.setdefault(nm,new('c'))
    def Addr(s,A,par,fr,kind,mk):
        k=(A.id,par,fr,kind)
        if k not in s.ad: s.ad[k]=len(s.adl); s.adl.append(dict(A=A,par=par,kind=kind,mk=mk,i=hc(s.seed,k)%NK))
        return s.ad[k]
    def acd(s,A): return AcD(s.op('acc',A.id),A.t,tuple(s.op('k',k) for k in A.keys))
    def add(s,a):
        A,m=(s.pll[a[1]]['I'].acc,s.pll[a[1]]['mk']) if isinstance(a,tuple) else (s.adl[a]['A'],s.adl[a]['mk'])
        return AD(s.op('pk',a),m['bl'],m['nk'],s.acd(A) if m['bl'] else None)
    def sdd(s,a): d=s.adl[a]; return SD(d['par'],s.add(a),s.op('key',d['A'].id,d['par'],d['i']),s.op('lb',a),s.op('sa',a))
    def sref(s,x): return ('A',s.strs[x]) if x in s.strs else x
    def okind(s,x):
        if isinstance(x,Str): return 'open'
        d=s.adl[x[1]]; return 'closed' if (d['par'],d['i']) not in d['A'].dk else 'open' if d['mk']['sa'] else 'half'
    def Plan(s,I_,br,build,fr,mk):
        I_=I_._replace(outs=tuple((s.sref(a),v,t) for a,v,t in I_.outs)); key=(br,build,fr,I_ if on('F.cv') else I_._replace(cv=0)); A=I_.acc; r=s.rl(br); n=I_.n; C=C_(n); N=[s.notes[i] for i in I_.ins]
        if key in s.pl: return s.pl[key]
        pr=lambda a: a.par if isinstance(a,Str) else s.adl[a[1]]['par']; ti,to=I_.tp or ((),()); Rr=max(A.t,min(C,r.Rs)); pid=len(s.pll)
        if not (len(N)<=n and len(I_.outs)<n and 2<=n<NMAX and len(set(I_.ins))==len(N) and len(set(I_.signers))==len(I_.signers)==A.t<=C): return None
        for b in I_.bids[:A.t]:
            if I_.par not in BID[b][0] or any(x['par'] not in BID[b][0] for x in N) or any(pr(a) not in BID[b][1] for a,_,_ in I_.outs): return None
        if any(isinstance(a,Str) and not (isT(a.ek,'ek') and a.ek.a[1]==PARS[a.par]) for a,_,_ in I_.outs) or (A.num is None and (ti or not N)): return None
        po=perm(s.seed,pid,'o',n-1); outs=[I_.outs[i] if i<len(I_.outs) else None for i in po]; pl=[n]+[PARS[pr(o[0]) if o else I_.par] for o in outs]
        if not (all(rng_(v,VB) for _,v,_ in I_.outs) and rng_(I_.lmax,LB) and abs(I_.vbal)<VB and r.pr*fbytes(n,Rr,1,I_.tp,pl)<=I_.cap<=I_.w<VB and sum(x['v'] for x in N)==I_.w+I_.vbal+sum(v for _,v,_ in I_.outs) and sum(v for _,v in to)-sum(v for _,v in I_.cv)==I_.vbal): return None
        ins=list(I_.ins)+[None]*(n-len(N)); s.pl[key]=pid; s.pll.append(dict(I=I_,br=br,build=build,R=Rr,pl=pl,mk=mk,ins=[ins[i] for i in perm(s.seed,pid,'i',n)],outs=outs,po=po,told=False)); return pid
    def otup(s,pid,J,fee,al):
        p=s.pll[pid]; P=s.op('plan',pid)
        if J==0: return (('c',pid),s.op('rcm',pid,0),p['I'].w-fee,al,0)
        o=p['outs'][J-1]; return (o[0] if isinstance(o[0],Str) else o[0][1],s.fo[P,J][1] or s.op('rcm',pid,J),o[1],al,J%2) if o else ('fill',pid,J)
    def nd(s,i): x=s.notes[i]; return ND(s.add(x['tup'][0]),*x['tup'][1:])
    def nsl(s,i,f): return (s.op('nf',i,f),(s.nd(i),f) if s.notes[i]['ro'] and s.add(s.notes[i]['tup'][0]).nk else None)
    def Lk(s,pid,tip,l,fee,build,fr,tr):
        p=s.pll[pid]; I_=p['I']; r=s.rl(p['br']); e=idx(r,l); pb=pbit(r,l); R_=rt(tip,l,r); N_=nr(tip,e); ro=(R_,N_,H('zid',R_,N_) if r.stage=='Q' else 0); mk=p['mk']; trd={J:tr[J] for J,i in enumerate(p['ins']) if i is None}; out=[]
        for J,o in enumerate(p['outs'],1):
            k=s.okind(o[0]) if o else 'closed'; d=None
            if k=='open': d=(o[0] if isinstance(o[0],Str) else s.sdd(o[0][1]),o[2],o[1])
            if k=='half': d=s.sdd(o[0][1]); d=(d.par,d.key,d.lb)
            if k=='half' and not on('L.half'): k='closed'
            out.append((k,d,(s.add(o[0][1]),s.op('rcm',pid,J),o[1]) if o and k!='open' and mk['rcm'][p['po'][J-1]+1] and on('L.note') else None))
        rel=s.op('rel',pid,*[v if on('rel.'+k) else 0 for k,v in dict(l=l,roots=ro,fee=fee,build=build,fr=fr,tr=tuple(trd.items()) if on('L.trd') else tuple(tr)).items()])
        return dict(br=r,n=I_.n,R=p['R'],vbal=I_.vbal,exp=I_.exp,tp=I_.tp,fee=fee,l=l,roots=ro,e=e,p=pb,pl=p['pl'],plan=s.op('plan',pid),rel=rel,out=out,chg=(s.add(('c',pid)),s.op('rcm',pid,0),I_.w-fee) if mk['rcm'][0] else None,
            sl=[[s.nsl(i,e+d) if i is not None else (s.op('dm',pid,J,tr[J] if on('L.tr') else 0,e+d),None) for d in range(pb+1)] for J,i in enumerate(p['ins'])],
            op=dict(tr=trd,w=I_.w,cap=I_.cap,lmax=I_.lmax,vals=[o[1] if o else 0 for o in p['outs']],seat=[s.op('k',I_.acc.keys[i]) for i in I_.signers],ac=s.acd(I_.acc)) if mk['open'] else None)
    def TELL(s,L,job=False):
        pid=s.inv[L['plan']][1]; s.pll[pid]['told']=True; s.T(L)
        if not job: s.rep[pid]|=set(range(PL))
    def Release(s,pid,tip,l,fee,build,fr,tr,held,to):
        p=s.pll[pid]
        if not s.life(p,tip,l,fee,build,held,to!='c'): return None
        e=idx(s.rl(p['br']),l); sp,cr,_=s.ts[id(tip)]
        for i in p['I'].ins:
            b=[b for b in range(FMAX+1) if wd(s.notes[i]['cm'],b,1) in leafset(tip.rs[l])]
            if not b or (on('F.c2') and b[0]<=sp.get(i,99)<e) or (not on('F.blocks') and i not in [c[1] for c in cr]): return None
        L=s.Lk(pid,tip,l,fee,build,fr,tr)
        if to!='c': s.TELL(L,to=='j'); y=s.sim.tell(L,to=='j'); return y if to=='j' else y.o
        n=L['n']; nf=[tuple(name(vsl(s.x,L,J,d)) for J in range(n)) for d in range(L['p']+1)]+[None]
        f=Form(L['br'].name,n,L['R'],L['vbal'],L['exp'],L['tp'],(L['plan'],)*C_(n),(0,)*n,tuple((x,0) for x in L['pl']),l,fee,nf[0],nf[1],())
        return s.put(FO({L['rel']:(f,L['roots'],0)},tuple(('c',L['rel'],g,('L',step(L['br'],e),g<L['R'])) for g in range(C_(n))),False),'rel',L,())
    def put(s,o,k,a,ins): s.h.append(o); s.mv.append((k,a,ins)); return len(s.h)-1
    def Reply(s,pid,g): s.rep[pid].add(g); return s.sim.P[s.op('plan',pid)][3][g]
    def conv(s,c,tk=True):
        mp=lambda k: ([v for a,v in s.stub.items() if not on('F.stub') and a.a[0] is k.a[0] and a.a[1][0]==k.a[1][0]] or [s.stub.get(k,k)])[0] if on('F.back') else k; cc=cts(c)
        def f(t): return SN(('tk',nname(t)),('N',t.ty[1]),S_(t),udep(c,t),tuple(x.ch and f(x.ch) for x in t.slots)) if isinstance(t,Node) else ('c',mp(t[1]),t[2],clist(cc[t[1:]]))
        return FO({mp(k):(g,c.xs[k][2:5],1) for k,g,_ in c.o.forms},tuple(map(f,c.o.tops)),tk)
    def Take(s,o,tip):
        c=c_take(tip,o)
        if c: h=s.put(s.conv(c),'take',0,()); s.sim.c[h]=c; s.done.add(h); return h
    def tst(s,tip,o):
        r=rule(tip,tip.t); fl=dict(tip.files); ut=dict(tip.utxo)
        try:
            for f,ro,_ in o.forms.values():
                if not on('F.rival'): fl=dict(tip.files)
                if vform(tip,tip.t,r,f,None,fl,ut)[2:5]!=ro and on('F.moved'): return False
        except Bad: return False
        g=[c for t in o.tops for c in fbelow(t)]; return len(set(g))==len(g)
    def fm(s,a,b): return {k:(v if v[2] or k not in b.forms else (b.forms[k][0],v[1],b.forms[k][2])) for k,v in {**a.forms,**{k:v for k,v in b.forms.items() if k not in a.forms}}.items()}
    def Join(s,a,b,tip): x,y=s.h[a],s.h[b]; o=FO(s.fm(x,y),x.tops+y.tops,x.tk or y.tk); return s.put(o,'join',(a,b),(a,b)) if s.tst(tip,o) and s.tst(tip,y) else None
    def Cut(s,a,ix,tip):
        x=s.h[a]; g=[c for t in x.tops for c in fbelow(t)]; ks={g[i%len(g)] for i in ix}; o=FO({k:v for k,v in x.forms.items() if k in {c[1] for c in g if c not in ks}},tuple(t for t in (fcut(t,ks) for t in x.tops) if t),x.tk)
        return s.put(o,'cut',(a,ix),(a,)) if o.forms and s.tst(tip,o) else None
    def Merge(s,hs,sp,prog,dp,keeper,tip):
        r=rule(tip,tip.t); T=[[None if i is None else s.h[a].tops[i] for i in ix] for a,(K,sh,ix) in zip(hs,sp)]; pi=lambda t: t.S+-(-t.S//32) if isinstance(t,SN) else 8; de=lambda ch: max(t.dep if isinstance(t,SN) else 0 for t in ch if t)
        for a,(K,sh,ix),ch in zip(hs,sp,T):
            if not (r.stage=='M' and s.tst(tip,s.h[a]) and all(admits((0,K),t.lst if isinstance(t,SN) else t[3],r.Ks) for t in ch if t) and sum(pi(t) for t in ch if t)<=SMAX and de(ch)<DMAX): return None
        bt=[((K if on('U.type') else 0,sh),tuple(t and (t.key if isinstance(t,SN) else t) for t in ch)) for (K,sh,ix),ch in zip(sp,T)]; new_=list(range(len(s.h),len(s.h)+len(hs))); tk=any(s.h[a].tk for a in hs) or bool(keeper and on('F.keeper'))
        for i,(a,(K,sh,ix),ch) in enumerate(zip(hs,sp,T)):
            n=SN((prog if on('U.prog') else 0,dp if on('U.depth') else 0,i if on('U.place') else 0,tuple(bt) if on('U.batch') else 0,bt[i],0),('N',K),sum(pi(t) for t in ch if t),1+de(ch),tuple(ch))
            s.put(FO(s.h[a].forms,tuple(t for j,t in enumerate(s.h[a].tops) if j not in ix)+(n,),tk if on('F.batch') else s.h[a].tk),'merge',(r,hs,sp,prog,dp,keeper,new_),tuple(hs if on('X.batch') else [a]))
        if keeper and on('X.keeper'):
            try: s.Publish(new_[0])
            except Bad:
                if not on('F.keeper'): return new_
                del s.h[new_[0]:],s.mv[new_[0]:]; s.done-=set(new_); return None
            for h in new_: o=s.h[h]; y=s.sim.c[h].o.tops[-1]; s.h[h]=o._replace(tops=o.tops[:-1]+(o.tops[-1]._replace(key=o.tops[-1].key[:5]+((y.D[0],y.last) if on('U.roots') else 0,)),))
        return new_
    def Unite(s,a,b,tip):
        x,y=s.h[a],s.h[b]
        amb=False
        if not (x.tk or y.tk):      # nodes under the tops, cut ones too
            N=set(); st=[t.key for t in x.tops+y.tops if isinstance(t,SN)]
            while st: k=st.pop(); N.add(k); st+=[c for c in k[4][1] if c and c[0]!='c']
            amb=len({k[4][1] for k in N})<len(N) and on('U.amb'); w.cnt['silent Unite']+=not amb
        if ((x.tk or y.tk) and on('U.taken')) or amb:
            s.Publish(a); s.Publish(b)
            if not t_unite(tip,s.sim.c[a],s.sim.c[b]): return None
            c=c_unite(s.sim.c[a],s.sim.c[b]); h=s.put(s.conv(c),'unite',(a,b),(a,b)); s.sim.c[h]=c; s.done.add(h); return h
        if not (len(x.tops)==len(y.tops)==1 and isinstance(x.tops[0],SN) and isinstance(y.tops[0],SN) and x.tops[0].key==y.tops[0].key): return None
        o=FO(s.fm(x,y),(fun(x.tops[0],y.tops[0]),),x.tk or y.tk); N=[]; fbelow(o.tops[0],N)
        return s.put(o,'unite',(a,b),(a,b)) if (len(set(N))==len(N) or not on('U.twice')) and s.tst(tip,o) and s.tst(tip,y) else None
    def Seal(s,a,tip): return s.put(None,'seal',(a,rule(tip,tip.t)),(a,)) if s.tst(tip,s.h[a]) else None
    def ntops(s,a): return len(s.h[a].tops)
    def Publish(s,a):
        X_=set(); st=[a]
        while st:
            h=st.pop()
            if h not in X_: X_.add(h); st+=s.mv[h][2]
        try:
            for h in sorted(X_-s.done):
                k,ar,_=s.mv[h]; s.done.add(h)
                if k=='rel': s.TELL(ar)
                s.sim.move(h,k,ar)
        except KeyError: raise Halt('Sim lacks a member of X')
        y=s.sim.c[a]; return y.o if isinstance(y,CO) else y
    def Post(s,par,b):
        n,kd,rp=s.sim.read(par,b)
        if not n: return None
        sp,cr,pl=s.ts[id(par)]; sp=dict(sp); cr=list(cr); pl=set(pl); t=par.t; new_=[]
        if t>=MD:
            for i,(ow,r_,v) in enumerate(par.mints[t-MD]):
                if (ow,r_) in s.han: a=s.han[ow,r_]; new_.append(((t,-1,i),(a,s.op('rcmh',a),v)+mintal(t-MD,i),mkcm(ow,*mintal(t-MD,i),v),None,s.adl[a]['mk']['rcm'],None))
        for i,(k,X_) in enumerate(zip(kd,n.info)):
            w.cnt['kind '+k[0]]+=1
            if k[0]=='c': continue
            pid=s.inv[k[1]][1]; p=s.pll[pid]; f=X_.f
            if pid in pl or any(j in sp for j in p['I'].ins) or not set(range(p['I'].acc.t))<=s.rep[pid]: raise Halt('post '+k[0])
            if k[0]=='b' and not on('F.b'): continue
            pl.add(pid); sp.update({j:era(rule(par,t),t) for j in p['I'].ins})
            for J,o in enumerate([0]+p['outs']):
                if J==0 or (o and not isinstance(o[0],Str)): new_.append(((t,i,J),s.otup(pid,J,f.fee,mkal(f.a,J//2)),f.cm[J],o[2] if J else None,p['mk']['rcm'][p['po'][J-1]+1 if J else 0],None if J else pid))
        for i,J,sa,rc,z in (rp if on('F.report') else ()):
            f=n.info[i].f; y=((t,i,J),(s.inv[sa][1],rc,z[0],mkal(f.a,J//2),J%2),f.cm[J],z[1],True,None)
            if y[:4] not in [x[:4] for x in new_]: new_.append(y)
        for ps,tu,cm,tx,ro,pid in sorted(new_,key=lambda x:x[0]):
            if s.tup.setdefault(cm,tu)!=tu: raise Halt('cm of another tuple')
            if tu not in s.nid:
                a=tu[0]; A,pa=(s.pll[a[1]]['I'].acc,s.pll[a[1]]['I'].par) if isinstance(a,tuple) else (s.adl[a]['A'],s.adl[a]['par']); s.nid[tu]=len(s.notes); s.notes.append(dict(tup=tu,cm=cm,ro=ro,A=A,par=pa,v=tu[2]))
            if s.nid[tu] in [c[1] for c in cr]: raise Halt('tuple twice')
            cr.append((ps,s.nid[tu],tx,pid))
        s.ts[id(n)]=(sp,cr,pl); return n
    def Scan(s,A,tip,bid):
        sp,cr,_=s.ts[id(tip)]; c=[x for x in cr if s.notes[x[1]]['A']==A and (s.notes[x[1]]['par'] in BID[bid][0] or not on('F.par'))]; ids={x[1] for x in (c if on('F.surepar') else cr)}
        return [(ps,i,s.notes[i]['tup'][0],s.notes[i]['v'],tx,i not in sp,None if p is None else tuple(('s',o[1],o[0],o[2][:1]) if o else ('f',0,0,0) for o in s.pll[p]['outs']),p is not None and any(j in ids or not on('F.sure') for j in s.pll[p]['I'].ins)) for ps,i,tx,p in c]
    def Rebuild(s,A,tip,nid,J,x,bid):
        x=s.sref(x)
        for c in s.Scan(A,tip,bid):
            if c[1]==nid and c[6] is not None: return J<=len(c[6]) and c[6][J-1][2]==x and (x.par if isinstance(x,Str) else s.adl[x[1]]['par']) in BID[bid][0]
        return False
    def Coin(s,A,i): return s.x('own',s.op('coin',A.id,i))
    def Dname(s,pid,J,tr,f): p=s.pll[pid]; return None if p['ins'][J] is not None else name(d_y(s.x('s',s.op('plan',pid),J,tr),f) if p['mk']['open'] else s.x('y',s.op('dm',pid,J,tr if on('L.tr') else 0,f)))
    def List(s,i,f,tell): y=s.nsl(i,f); x=s.xs if tell and s.T(y) else s.x; return name(vy(x,*y[1]) if y[1] else x('y',y[0]))
    def Show(s,a):
        d=s.adl[a]
        if d['kind']=='a': y=s.T(s.sdd(a)); s.sim.pay[y]=t=vstr(s.xs,y); s.file('str',t,y.sa); return t
        y=s.T(s.op('rcmh',a)); o=(H('ow',s.xs('rcm',y),vpk(s.xs,s.T(s.add(a)))) if d['mk']['rcm'] else s.xs('ow',y),s.xs('r',y)); s.han[o]=a; return o
    def View(s,A,par,i): d=s.xs('dk',s.T(s.op('key',A.id,par,i))); return d,H('ek',d,PARS[par])
    def Pak(s,a): d=s.T(s.add(a)); return vak(s.xs,d),s.xs('nk',d.s)
    def Key(s,k): y=s.T(s.op('k',k)); return s.xs('Y',y),UW
    def Tell(s,i): d=s.T(s.nd(i)); return vpk(s.xs,d.ad),d.v,vrcm(s.xs,d.rcm)
    def TellOut(s,pid,i): u=s.otup(pid,s.pll[pid]['po'].index(i)+1,0,0); return u[0].pk if isinstance(u[0],Str) else vpk(s.xs,s.T(s.add(u[0]))),u[2],vrcm(s.xs,s.T(u[1]))
