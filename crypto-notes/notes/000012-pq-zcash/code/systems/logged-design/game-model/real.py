# the privacy theorem, real world: the code behind the moves
from patterns import *
import hashlib
def hc(*a): return int.from_bytes(hashlib.sha256(repr(a).encode()).digest()[:7],'big')
Acc=NT('Acc','id open t keys num dk')         # keys: (seed no, name); dk: open (par,i)
Int=NT('Int','acc par n ins outs signers bids lent vbal exp tp cv w cap lmax')
BID={'b0':(('pA','pB'),('pA','pB')),'b1':(('pA',),('pA',)),'b2':(('pA','pB'),('pB',))}
def perm(seed,pid,k,n): return sorted(range(n),key=lambda i:hc(seed,pid,k,i))
class Halt(Exception): pass
class Base:
    def __init__(s,seed,accs,g): s.seed=seed; s.acc=accs; s.ad={}; s.adl=[]; s.pl={}; s.pll=[]; s.h=[]; s.notes=[]; s.nid={}; s.told=set(); s.g=g
    def rl(s,br): return s.g.rules[br]
    def life(s,p,tip,l,fee,build,held,toZ):
        I_=p['I']; r=rule(tip,tip.t)
        return r is s.rl(p['br']) and 0<=l<=min(I_.lmax,tip.t) and citable(tip,tip.t,l) and step(r,idx(r,l)) is not None and r.pr*fbytes(I_.n,p['R'],pbit(r,l),I_.tp,p['pl'])<=fee<=I_.cap and (held or build==p['build'] or not on('b.held')) and (toZ or I_.tp is None or not on('b.id0'))
CO=NT('CO','o xs dep')    # carrier's object, statements as taken, uncut depth by top
def fkey(f,st): return H('wid',core(f),st)
def cjoint(tip,o,xs):
    r=rule(tip,tip.t); fl=dict(tip.files); ut=dict(tip.utxo)
    try:
        for k,f,st in o.forms:
            x=vform(tip,tip.t,r,f,None,fl,ut)
            if x[2:5]!=xs[k][2:5] and on('b.moved'): return False
    except Bad: return False
    g=[c for t in o.tops for c in below(t)]; return len(set(g))==len(g)
def cts(c): return {(k,g):content(c.xs[k],st,g) for k,f,st in c.o.forms for g in range(C_(f.n))}
def cutg(n,ks):
    if not isinstance(n,Node): return None if n[1:] in ks else n
    sl=tuple(x if x.ch is None else x._replace(ch=cutg(x.ch,ks)) for x in n.slots); return n._replace(slots=sl) if any(x.ch is not None for x in sl) else None
def dk_(t): return t if on('U.top') else nname(t)      # depth goes by top
def udep(c,t): return c.dep.get(dk_(t),depth(t)) if isinstance(t,Node) else 0
def c_take(tip,o):
    try:
        r=rule(tip,tip.t); xs={k:stm(tip,f,r) for k,f,st in o.forms}; c=CO(o,xs,{}); joint(tip,o.forms); nt,it=items(o); cc=cts(c); cn=collections.Counter(); sn={}
        for n in nt: walk(r,n,cc,sn,1,cn)
        return c if cjoint(tip,o,xs) and all(k is fkey(f,st) for k,f,st in o.forms) and {k for k,_,_ in o.forms}=={i[1] for i in it if i[0]!='top'} and all(itemok(i[0],a,m) for i,a,m in zip(it,*resolve(o,cc,nt,it))) else None
    except (Bad,IndexError,KeyError): return None
def dd(fs): return tuple({k:(k,f,s) for k,f,s in fs}.values())
def c_join(a,b): return CO(Obj(dd(a.o.forms+b.o.forms),a.o.tops+b.o.tops,{**a.o.mat,**b.o.mat}),{**b.xs,**a.xs},{**a.dep,**b.dep})
def c_cut(a,ix):
    g=[c for t in a.o.tops for c in below(t)]; ks={g[i%len(g)] for i in ix}; tp=tuple(t for t in (cutg(t,ks) for t in a.o.tops) if t); lv={c[0] for c in g if c not in ks}
    return CO(Obj(tuple(f for f in a.o.forms if f[0] in lv),tp,{k:v for k,v in a.o.mat.items() if (k[1:] not in ks if isinstance(k,tuple) else any(isinstance(t,Node) and nname(t) is k for t in tp))}),a.xs,{dk_(cutg(t,ks) or t):udep(a,t) for t in a.o.tops if isinstance(t,Node)})
def c_merge(r,cs,sp,prog,dp,keeper):      # the bytes of a node do not depend on the merger's program
    ch=[[child(c.o,cts(c),c.o.tops[i]) if i is not None else None for i in ix] for c,(K,sh,ix) in zip(cs,sp)]; out=[]
    for c,(K,sh,ix),(n,b) in zip(cs,sp,mknodes([((r.name,K,sh),x) for (K,sh,ix),x in zip(sp,ch)],depth=dp,keeper=keeper)):
        m=dict(c.o.mat)
        for i in ix:
            if i is not None:
                t=c.o.tops[i]
                if isinstance(t,Node): 0 if any(isinstance(u,Node) and nname(u) is nname(t) for j,u in enumerate(c.o.tops) if j not in ix) else m.pop(nname(t),0)
                else: m[('head',)+t[1:]]=head(m.pop(('full',)+t[1:])[0])
        m[nname(n)]=b; out.append(CO(Obj(c.o.forms,tuple(t for i,t in enumerate(c.o.tops) if i not in ix)+(n,),m),c.xs,{**c.dep,dk_(n):1+max(udep(c,c.o.tops[i]) for i in ix if i is not None)}))
    return out
def c_unite(a,b): return CO(Obj(dd(a.o.forms+b.o.forms),(un(a.o.tops[0],b.o.tops[0]),),{**b.o.mat,**a.o.mat}),{**b.xs,**a.xs},{dk_(un(a.o.tops[0],b.o.tops[0])):max(udep(a,a.o.tops[0]),udep(b,b.o.tops[0]))})
def t_unite(tip,a,b):
    if not (len(a.o.tops)==len(b.o.tops)==1 and isinstance(a.o.tops[0],Node) and isinstance(b.o.tops[0],Node) and nname(a.o.tops[0]) is nname(b.o.tops[0])): return False
    u=c_unite(a,b); q=[(q1 if OPT.get('byquery') else nname)(n) for n in nodesof(u.o)]; return len(set(q))==len(q) and cjoint(tip,u.o,u.xs) and cjoint(tip,b.o,b.xs)
def c_seal(r,c):
    nt,it=items(c.o); res,mat=resolve(c.o,cts(c),nt,it)
    return Block(c.o.forms,(),None,tuple(nt),roots(nt),tuple(seal(r,[it[i] for i in L],[res[i] for i in L],[mat[i] for i in L]) for L in split(r,it,res)))
class Real(Base):
    def __init__(s,*a):
        Base.__init__(s,*a); s.sd=[new('S') for _ in range(3)]; s.F={}; s.ro={}; s.lab={}; s.ck={}
        for A in s.acc:
            for k in A.keys: kleaf(s.sd[k[0]],k[1]).rnd=hc(s.seed,k)
            if A.num is None: s.ro[A.id]=R_=Ros(A.keys[0][1][1],A.t,tuple(sorted((entry(s.sd[k[0]],k[1][1]) if on('b.part') else (kleaf(s.sd[k[0]],k[1]),0) for k in A.keys),key=lambda e:e[0].rnd))); s.F[A.id]=shared(R_)
            else: s.F[A.id]=solo(s.sd[A.keys[0][0]],A.num)
    def seedof(s,i,nm): return s.sd[i]
    def Addr(s,A,par,fr,kind,mk):
        k=(A.id,par,fr,kind)
        if k not in s.ad:
            F=s.F[A.id]; lb=G(G(F.vr,'hk',par),'lb'+kind,fr) if on('b.lb') else G('lb',k); G(F.vr,'i',par,lb).rnd=hc(s.seed,k); s.ad[k]=len(s.adl); s.adl.append(dict(A=A,par=par,kind=kind,mk=mk,lb=lb,o=(mkstr if kind=='a' else mkhan)(F,par,lb))); s.lab[A.id,par,kind,lb]=s.ad[k]
        return s.ad[k]
    def sref(s,x):
        for i,a in enumerate(s.adl):
            if a['o']==x: return ('A',i)
        return x
    def sget(s,x): return s.adl[x[1]]['o'] if x[0]=='A' and len(x)==2 else x
    def Plan(s,I_,br,build,fr,mk):
        A=I_.acc; F=s.F[A.id]; r=s.rl(br); I_=I_._replace(outs=tuple((s.sref(a),v,t) for a,v,t in I_.outs)); cv=not on('F.cv'); key=(br,build,fr,I_._replace(cv=0) if cv else I_); n=I_.n; C=C_(n); hk=G(F.vr,'hk',I_.par)
        if key in s.pl and not cv: return s.pl[key]
        ins=[s.notes[i][1] for i in I_.ins]; outs=[('s',s.sget(a),v,t) for a,v,t in I_.outs]; pid=len(s.pll)
        if len(ins)>n or len(outs)>=n or len(I_.signers)>C: return None
        fl=dict(I_._replace(acc=0,ins=tuple(ins),outs=tuple(outs))._asdict(),br=r.name,build=build,fr=fr)
        ck=G(hk,'ck0',*[v if on('ck0.'+k) and not (cv and k=='cv') else 0 for k,v in fl.items()]); pid_=s.ck.setdefault(ck,pid)
        ins+=[None]*(n-len(ins)); po=perm(s.seed,pid_,'o',n-1); L=PARS.get(I_.par,1)
        outs=[outs[i] if i<len(outs) else ('f',G(ck,'fo',J),(L,(G(ck,'f1',J),H('ct',H('ek',G(ck,'fe',J),L),G(ck,'fc',J)),G(ck,'f2',J))),0) for J,i in enumerate(po,1)]
        pi=perm(s.seed,pid_,'i',n); dep=not I_.ins and A.num is not None; Rr=max(A.t,min(C,r.Rs)); TF=File(1,(leaf(Fk(G(ck,'z',0)),UW),),G(ck,'vr'))
        sg=[A.keys[i] for i in I_.signers]; Y=[(Fk(kz(s.sd[sg[g][0]],sg[g][1])),UW) if g<len(sg) and not dep else (Fk(G(ck,'z',g)) if g<Rr else 0,UW) for g in range(C)]
        se={g:Y[g]+(G(ck,'k',g if on('k.g') else 0,Y[g][0] if on('k.Y') else 0),) for g in range(C)}
        q=Req(A.num,s.ro.get(A.id),I_.par,r.name,0,n,Rr,I_.vbal,I_.exp,I_.tp,I_.cv,tuple(ins[i] for i in pi),tuple(outs),I_.w,I_.cap,I_.lmax,G(ck,'r') if OPT.get('narrow') else (G(ck,'r1'),G(ck,'r')),tuple(G(ck,'th',g) for g in range(C)),tuple(F.lv.index(kleaf(s.sd[a],b)) for a,b in sg)+(None,)*(C-len(sg)),0,0,fkd(TF) if dep else 0,())
        ap={}
        for g,(a,b) in enumerate(sg):
            y=Approve(s.sd[a],q._replace(g=g,k=se[g][2],bid=Bid(I_.bids[g],r,*BID[I_.bids[g]])))
            if not y: return None
            if y[0]: ap[g]=y[0]
        if not sg: return None
        if key in s.pl: s.pll[s.pl[key]]['ap']=ap; return s.pl[key]
        P=build_(q,F,fkd(TF),fseat(TF)) if dep else build_(q,F,fkd(F)); s.lab[A.id,I_.par,'c',q.r]=('c',pid)
        s.pl[key]=pid; s.pll.append(dict(I=I_,br=br,build=build,fr=fr,q=q,P=P,se=se,ap=ap,ck=ck,hk=hk,R=Rr,pl=[x[0] for x in P.f.parts],po=po)); return pid
    def ss(s,p,J,tr): return G(p['hk'],'s',p['q'].th[J//2] if on('s.th') else 0,p['P'].m if on('s.m') else 0,J if on('s.slot') else 0,p['fr'],tr if on('s.tr') else 0)
    def aps(s,p,b): return {g:p['ap'].get(g) or aprove(p['q'].br,p['P'].m,g,G(p['ck'],'z',g),p['se'][g][2],G(p['hk'],'ft',p['q'].br,b,p['P'].m,g,p['se'][g][2],G(p['ck'],'z',g))) for g in range(p['R'])}
    def Release(s,pid,tip,l,fee,build,fr,tr,held,to):
        p=s.pll[pid]
        if not s.life(p,tip,l,fee,build,held,to!='c'): return None
        f,x,wi=finish(tip,p['P'],l,fee,{J:s.ss(p,J,tr[J]) for J in range(p['q'].n)},p['se'])
        pr=provef(x,wi,G(p['hk'],'ck1',*[v if on('ck1.'+k) else 0 for k,v in dict(ty=x.ty,build=build,fr=fr,x=x[1:5],wit=tuple(wi)).items()]))
        if not pr: return None
        ap=s.aps(p,p['build'] if held else build)
        if to=='j': return (p['P'].f,wi,{g:a for g,a in ap.items() if g not in p['ap']})
        st=release(0,f,pr[0],pr[1],ap).forms[0][2]; o=release(fkey(f,st),f,pr[0],pr[1],ap)
        if to=='z': return o
        return s.put(CO(o,{o.forms[0][0]:x},{}))
    def put(s,c): s.h.append(c); return len(s.h)-1
    def Reply(s,pid,g): return s.pll[pid]['ap'][g]
    def Take(s,o,tip): c=c_take(tip,o); return c and s.put(c)
    def Join(s,a,b,tip): c=c_join(s.h[a],s.h[b]); return s.put(c) if cjoint(tip,c.o,c.xs) and cjoint(tip,*s.h[b][:2]) else None
    def Cut(s,a,ix,tip): c=c_cut(s.h[a],ix); return s.put(c) if c.o.forms and cjoint(tip,c.o,c.xs) else None
    def Merge(s,hs,sp,prog,dp,keeper,tip):
        r=rule(tip,tip.t); cs=[s.h[a] for a in hs]
        for c,(K,sh,ix) in zip(cs,sp):
            ch=[child(c.o,cts(c),c.o.tops[i]) for i in ix if i is not None]
            if not (r.stage=='M' and cjoint(tip,c.o,c.xs) and all(admits((0,K),x[0],r.Ks) for x in ch) and sum(x[1] for x in ch)<=SMAX and max(udep(c,x[5]) for x in ch)<DMAX): return None
        try: return [s.put(c) for c in c_merge(r,cs,sp,prog,dp,keeper)]
        except Bad: return None
    def Unite(s,a,b,tip): return s.put(c_unite(s.h[a],s.h[b])) if t_unite(tip,s.h[a],s.h[b]) else None
    def Seal(s,a,tip): c=s.h[a]; return s.put(c_seal(rule(tip,tip.t),c)) if cjoint(tip,c.o,c.xs) else None
    def ntops(s,a): return len(s.h[a].o.tops)
    def Publish(s,a): return s.h[a].o if isinstance(s.h[a],CO) else s.h[a]
    def scan(s,A,tip,pars): return sorted(ScanF(s.F[A.id],tip,pars,True,True,A.num in (None,HAC)),key=lambda c:s.pos(tip,c.pos))
    def pos(s,tip,p):
        if p[0]=='m': return (p[1],-1,p[2])
        return (p[1],[k for k,_,_ in chain(tip)[p[1]].blk.forms].index(p[2]),p[3])
    def Post(s,par,b):
        n=ok(par,b)
        if n:
            for ps,A,c in sorted(((s.pos(n,c.pos),A,c) for A in s.acc for c in s.scan(A,n,list(PARS)) if c.t==par.t),key=lambda x:x[0]):
                if o_cm(c.o) not in s.nid: s.nid[o_cm(c.o)]=len(s.notes); s.notes.append((A,c.inp,c.o))
        return n
    def Scan(s,A,tip,bid):
        fps={fp(o[1]):s.sref(o[1]) for p in s.pll for o in p['q'].outs if o[0]=='s'}
        return [(s.pos(tip,c.pos),s.nid.get(o_cm(c.o),'late'),s.lab.get((A.id,)+c.inp[:3],'?'),c.o.v,c.text,c.live,c.rec and tuple((a,v,fps.get(x,x),t) for a,v,x,t in c.rec),c.sure) for c in s.scan(A,tip,BID[bid][0])]
    def Rebuild(s,A,tip,nid,J,x,bid):
        from pay_once import rebuild
        for c in s.scan(A,tip,BID[bid][0]):
            if s.nid[o_cm(c.o)]==nid and c.inp.kind=='c':
                f=[f for k,f,_ in chain(tip)[c.t].blk.forms if k is c.pos[2]][0]; return J<f.n and bool(rebuild(c.F,f,c,J,s.sget(x),Bid(0,0,*BID[bid])))
        return False
    def Coin(s,A,i): return G(G(s.F[A.id].vr,'hk','pA'),'own',i)
    def Dname(s,pid,J,tr,f): p=s.pll[pid]; return None if p['P'].os[J] else name(d_y(s.ss(p,J,tr),f))
    def List(s,nid,f,tell): return name(o_y(s.notes[nid][2],f))
    def Show(s,a): return s.adl[a]['o']
    def View(s,A,par,i): d=dk(s.F[A.id].vr,par,i); return d,H('ek',d,PARS[par])
    def Pak(s,a):
        if isinstance(a,tuple): p=s.pll[a[1]]; A,k=p['I'].acc,(p['I'].par,'c',p['q'].r)
        else: x=s.adl[a]; A,k=x['A'],(x['par'],x['kind'],x['lb'])
        bl,nk=keys(s.F[A.id].vr,*k); return H('ak',bl,fkd(s.F[A.id])),nk
    def Key(s,k): return Fk(kz(s.sd[k[0]],k[1])),UW
    def Tell(s,nid): o=s.notes[nid][2]; return mkpk(*o[:3]),o.v,o.rcm
    def TellOut(s,pid,i): p=s.pll[pid]; J=p['po'].index(i)+1; ow=p['P'].wits[J//2].ow[J%2]; return ow.a[1],p['I'].outs[i][1],ow.a[0]
build_=build
