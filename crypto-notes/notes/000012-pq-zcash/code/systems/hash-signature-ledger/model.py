# Executable model of the pruned ledger: toy sizes, ideal hash, signature and proof boxes.
# Every check and hash input has a name; Par(off=...) removes the named ones (a mutant).
import hashlib, copy, os, collections, multiprocessing
def _call(x): return _job(x)
def pmap(f,xs):
    "map over forked processes (JOBS sets their number); the result does not depend on it"
    global _job; _job=f; xs=list(xs)
    with multiprocessing.get_context("fork").Pool(int(os.environ.get("JOBS",0)) or None) as p: return p.map(_call,xs,max(1,len(xs)//400))
def total(cs):
    t=collections.Counter()
    for c in cs: t.update(c)
    return t
class Refuse(Exception): pass
class Par:
    def __init__(s, C=2, bits=8, M=30, nmax=6, E=2, L=0, K=6, nu=8, d=6, dd=5, off=(), salt=0):
        s.C,s.MOD,s.M,s.nmax,s.E,s.L,s.K,s.nu,s.d,s.dd = C,1<<bits,M,nmax,E,L,K,nu,d,dd
        s.off=frozenset(off); s.salt=salt; s.log=None; s.memo={}
        s.honest={}; s.runs=[]; s.sigs=set(); s.ctr=0
        assert (nmax+2)*M < s.MOD and L<E and nu>nmax and E*nu < 2**d
    def H(s,t,*a):
        k=(t,a); v=s.memo.get(k)
        if v is None:
            v=int.from_bytes(hashlib.sha256(repr((s.salt,k)).encode()).digest(),'big'); s.memo[k]=v
        if s.log is not None: s.log[k]=v
        return v
    def u(s,name,x): return 0 if name in s.off else x
    def need(s,name,ok):
        if not ok and name not in s.off: raise Refuse(name)
    def fresh(s):
        s.ctr+=1; return int.from_bytes(hashlib.sha256(repr(('fresh',s.salt,s.ctr)).encode()).digest(),'big')
    # trees
    def T(s,t,d,l):
        if not l: return 0
        if d==0: return l[0]
        h=1<<(d-1); return s.H(t,s.T(t,d-1,l[:h]),s.T(t,d-1,l[h:]))
    def pth(s,t,d,l,i):
        if d==0: return []
        h=1<<(d-1)
        if i<h: return s.pth(t,d-1,l[:h],i)+[(0,s.T(t,d-1,l[h:]))]
        return s.pth(t,d-1,l[h:],i-h)+[(1,s.T(t,d-1,l[:h]))]
    def climb(s,t,x,p):
        for b,y in p: x=s.H(t,y,x) if b else s.H(t,x,y)
        return x
    def index(s,p): return sum(b<<k for k,(b,_) in enumerate(p[s.d:]))
    def plen(s,p): return len(p)==s.d+s.dd and all(b in (0,1) for b,_ in p)
    def ep(s,l): return max(l-1-s.L,0)//s.E
    # objects
    def ak(s,avk,be): return s.H('ak',s.u('i_ak_avk',avk),be)
    def pk(s,ak,nk): return s.H('pk',s.u('i_pk_ak',ak),s.u('i_pk_nk',s.H('nk',nk)))
    def kap(s,rcm,pk): return s.H('own',s.u('i_own_rcm',rcm),s.u('i_own_pk',pk))
    def cm(s,k,psi,v): return s.H('cm',s.u('i_cm_k',k),s.u('i_cm_psi',psi),s.u('i_cm_v',v))
    def mk(s,nk,ak,rcm,psi): return s.H('mk',s.u('i_mk_nk',nk),s.u('i_mk_ak',ak),s.u('i_mk_rcm',rcm),s.u('i_mk_psi',psi))
    def nf(s,mk,f): return s.H('nf',mk,s.u('i_nf_f',f))
    def alpha(s,kind,th,cm): return s.H('sp' if (kind=='s' or 'i_a_kind' in s.off) else 'out',th,s.u('i_a_cm',cm))
    def afee(s,k,w,cap): return s.H('fee',s.u('i_f_k',k),s.u('i_f_w',w),s.u('i_f_cap',cap))
    def rk(s,ga,aks): return s.H('rk',s.u('i_rk_ga',ga),*[s.u('i_rk_ak',a) for a in aks])
    def rest(s,B,rho,sg,o,eb): return s.H('link',s.u('i_L_B',B),s.u('i_L_rho',rho),s.u('i_L_s',sg),s.u('i_L_o',o),s.u('i_L_e',eb))
    def cell(s,op): return s.H('cell',op[0],s.rest(*op[1:]))
    def pad(s,rho,x): return s.H('pad',s.u('i_pad_rho',rho),x)
    def rho(s,tau,g): return s.H('rho',tau,s.u('i_rho_g',g))
    def pub(s,i): return s.H('pub',i)
    def an(s,e,rt,hist): return s.H('an',s.u('i_an_e',e),s.u('i_an_rt',rt),s.u('i_an_hist',hist))
    def tx(s,f): return s.H('tx',s.u('i_m_n',f.n),s.u('i_m_vb',f.vb),s.u('i_m_id',f.id),s.u('i_m_ext',f.ext),s.u('i_m_memo',f.memo),s.u('i_m_A',tuple(f.As)))
    def msg(s,tx,lo,hi): return s.H('msg',tx,s.u('i_msg_rng',(lo,hi)))
    def rng(s,z,lo,hi): return s.H('rng',z,s.u('i_rng',(lo,hi)))
    def chgpsi(s,A): return s.u('i_cmx_A',A)
    def gaps(s,F):
        q=sorted(F); return list(zip([0]+q,q+[0]))
    def file(s,F): return [s.H('gap',a,b) for a,b in s.gaps(F)]
class Rec(dict):
    __getattr__=dict.__getitem__; __setattr__=dict.__setitem__
    def cp(s,**k): r=Rec(s); r.update(k); return r
class Note(Rec): pass      # pk, v, psi, rcm ; full: ak, nk
def ncm(P,N): return P.cm(P.kap(N.rcm,N.pk),N.psi,N.v)
def nmk(P,N): return P.mk(N.nk,N.ak,N.rcm,N.psi)
def eff(f): return (f.n,f.vb,f.id,f.ext,f.memo,tuple(f.As))
def nat(P,*xs): P.need('nat',all(isinstance(x,int) and 0<=x<P.MOD for x in xs))
def posnote(P,w,p):
    "(kappa, psi, v, cm, mk or None) of used position p"
    a=w.pos[p]
    if a.kind=='s':
        k=P.kap(a.rcm,P.pk(w.aks[p],a.nk)); return k,a.psi,a.v,P.cm(k,a.psi,a.v),P.mk(a.nk,w.aks[p],a.rcm,a.psi)
    psi=P.u('i_psi',P.pad(w.rho,a.s))
    return a.kap,psi,a.v,P.cm(a.kap,psi,a.v),None
def opening(P,w,first,last,vb):
    ns=[posnote(P,w,p) for p in range(len(w.pos))]
    al=[P.alpha(a.kind,a.th,n[3]) for a,n in zip(w.pos,ns)]+[0]*(P.C-len(w.pos))+[P.afee(*w.fn) if last else 0]
    sg=w.prev[3]+sum(a.v if a.kind=='s' else -a.v for a in w.pos)-(vb if first else 0)-(w.fn[1] if last else 0)
    o=int((w.new or w.prev[4]) and not w.clr)
    return (P.rk(w.ga,w.aks),P.H('acts',*al),w.rho,sg%P.MOD,o,w.eb),ns
def V(P,an,f,j,w):
    c=len(f.As); first,last=j==0,j==c-1; prs=f.pairs[j*P.C:(j+1)*P.C]
    if w is None or len(w.pos)!=len(prs) or len(w.aks)!=P.C or w.prev[4] not in(0,1) or not 0<=w.prev[3]<P.MOD: raise Refuse('Vshape')
    P.need('V1',an==P.an(f.e,w.rt,w.hist)); P.need('V2',P.cell(w.prev)==f.As[j-1])
    op,ns=opening(P,w,first,last,f.vb); P.need('V3',P.cell(op)==f.As[j])
    P.need('V4a',w.new or not first); P.need('V4b',not(w.new and w.prev[4])); P.need('V4c',w.new or w.rho==w.prev[2])
    if w.clr:
        P.need('V4d_rho',w.rho==P.rho(w.tau,w.g))
        bycm=any(a.kind=='s' and n[3]==w.g for a,n in zip(w.pos,ns))
        byu=(f.id!=0 or 'V4d_id' in P.off) and w.g==P.pub(f.id)
        P.need('V4d_g',bycm or byu)
    nat(P,*[a.v for a in w.pos]); P.need('V5v',all(a.v<=P.M for a in w.pos)); P.need('V5e',f.e<=w.eb)
    if last:
        k,ww,cap=w.fn; nat(P,f.fee,cap,ww)
        P.need('V5fee',f.fee<=cap); P.need('V5cap',cap<=ww); P.need('V5w',ww<=P.M)
        P.need('V5cm',f.cmx==P.cm(k,P.chgpsi(f.As[j]),(ww-f.fee)%P.MOD))
    nr=0
    for a,n,(t0,t1) in zip(w.pos,ns,prs):
        if a.kind=='o':
            P.need('V6o0',t0==n[3]); P.need('V6o1',t1==P.pad(w.rho,a.s)); continue
        P.need('V6s0',t0==P.nf(n[4],f.e)); P.need('V6s1',t1==P.nf(n[4],f.e+1))
        if not P.plen(a.path): raise Refuse('Vshape')
        P.need('V7',P.climb('nd',n[3],a.path)==w.rt)
        b=P.index(a.path)//P.E
        if 'V7b' in P.off: b=a.get('b',b)
        for g in range(b,f.e):
            r=a.reads.get(g); P.need('V8cover',r is not None)
            if r is None: continue
            nr+=1; lo,hi,p=r; q=P.nf(a.get('mkr',n[4]) if 'V8mk' in P.off else n[4],g)
            if not P.plen(p): raise Refuse('Vshape')
            P.need('V8lo',lo<q); P.need('V8hi',q<hi or hi==0); P.need('V8at',P.index(p)==g)
            P.need('V8in',P.climb('hn',P.H('gap',lo,hi),p)==w.hist)
    P.need('V8K',nr<=P.K)
def S(P,f,j,w):
    if w is None or len(w.bes)!=P.C: raise Refuse('Sshape')
    P.need('S1',f.As[j]==P.H('cell',P.rk(w.ga,[P.ak(w.avk,b) for b in w.bes]),w.rest))
    P.need('S2lo',w.lo<=j); P.need('S2hi',j<w.hi)
    m=P.msg(P.tx(f),w.lo,w.hi); P.need('S3',w.avk not in P.honest or (w.avk,m) in P.sigs)
def N1(P,f):
    P.need('N1lo',1<=f.n); P.need('N1hi',f.n<=P.nmax); P.need('N1len',len(f.pairs)==f.n and len(f.As)==-(-f.n//P.C)); P.need('N1vb',abs(f.vb)<=P.M)
def leaves(b): return [x for f in b for x in [p[0] for p in f.pairs]+[f.cmx]]
def proofs(P,an,f):
    P.tx(f); at=lambda l,j: l[j] if j<len(l) else None
    for j in range(len(f.As)):
        if 'N5V' not in P.off: V(P,an,f,j,at(f.VW,j))
        if 'N5S' not in P.off: S(P,f,j,at(f.SW,j))
class Chain:
    "unpruned rule"
    def __init__(s,P): s.P=P; s.blocks=[]; s.lv=[]; s.roots=[]; s.F={}; s.fr=[]; s.anc=[(P.an(0,0,0),0,0)]; s.ids=set(); s.pool=0
    def __len__(s): return len(s.blocks)
    def forms(s): return [(h,f) for h,b in enumerate(s.blocks) for f in b]
    def apply(s,b):
        P=s.P; h=len(s); y=h//P.E; F={k:set(v) for k,v in s.F.items()}; ids=set(s.ids); pool=s.pool
        P.need('height',h+1<2**P.dd); P.need('room',len(leaves(b))<=P.nu)
        for f in b:
            N1(P,f)
            if 'an' in f and 'N2known' in P.off: an=f.an
            else:
                if not 0<=f.l<=h: raise Refuse('N2known')
                an=s.anc[f.l][0]
            P.need('N2age',y-1<=f.e); P.need('N2idx',f.e<=P.ep(f.l))
            ws=[x for p in f.pairs for x in p]+[f.cmx]; P.need('N3',len(set(ws))==len(ws))
            for t0,t1 in f.pairs:
                held=lambda k: F.get(k,()) if k>=y-1 else ()      # what a validator holds
                P.need('N4p0',t0 not in held(f.e)); P.need('N4p1',t1 not in held(f.e+1))
                if 'N4file' not in P.off and y in (f.e,f.e+1): F.setdefault(y,set()).add(t0 if y==f.e else t1)
            proofs(P,an,f)
            P.need('N6',f.id==0 or f.id not in ids); ids.add(f.id); pool-=f.vb+f.fee
        c=Chain.__new__(Chain); c.P=P; c.blocks=s.blocks+[list(b)]; c.lv=s.lv+[leaves(b)]; c.roots=s.roots+[P.T('nd',P.d,c.lv[-1])]
        c.F=F; c.ids=ids; c.pool=pool; e=P.ep(h+1); c.fr=list(s.fr)
        while len(c.fr)<e: c.fr.append(P.T('hn',P.d,P.file(F.get(len(c.fr),()))))
        rt,hist=P.T('nd',P.dd,c.roots),P.T('hn',P.dd,c.fr[:e]); c.anc=s.anc+[(P.an(e,rt,hist),rt,hist)]
        return c
    def skip(s,k):
        for _ in range(k): s=s.apply([])
        return s
    def to(s,h): return s.skip(h-len(s))
    def path(s,cm,l,last=False):
        P=s.P
        for i in (range(l-1,-1,-1) if last else range(l)):
            if cm in s.lv[i][:2**P.d]: return P.pth('nd',P.d,s.lv[i],s.lv[i].index(cm))+P.pth('nd',P.dd,s.roots[:l],i)
    def gapread(s,f,e,k):
        P=s.P; g=P.gaps(s.F.get(f,())); return g[k]+(P.pth('hn',P.d,P.file(s.F.get(f,())),k)+P.pth('hn',P.dd,s.fr[:e],f),)
    def read(s,q,f,e):
        for k,(a,b) in enumerate(s.P.gaps(s.F.get(f,()))):
            if a<q and (q<b or b==0): return s.gapread(f,e,k)
    def leaf(s,cm): return any(cm in l for l in s.lv)
    def shown0(s,mk): return any(p[0]==s.P.nf(mk,f.e) for _,f in s.forms() for p in f.pairs)
class Fr:
    "frontier: one node a level"
    def __init__(s,P,t,d): s.P,s.t,s.a=P,t,[None]*(d+1)
    def push(s,x):
        for i in range(len(s.a)):
            if s.a[i] is None: s.a[i]=x; return
            x=s.P.H(s.t,s.a[i],x); s.a[i]=None
    def root(s):
        x=None
        for l in s.a[:-1]:
            if l is not None: x=s.P.H(s.t,l,x if x is not None else 0)
            elif x is not None: x=s.P.H(s.t,x,0)
        return x or 0
class Pruned:
    "pruned validator: F_(y-1), F_y, anchors with ep >= y-1, two frontiers"
    def __init__(s,P): s.P=P; s.h=0; s.old=set(); s.cur=set(); s.anc={0:P.an(0,0,0)}; s.nt=Fr(P,'nd',P.dd); s.hf=Fr(P,'hn',P.dd)
    def apply(s,b):
        P=s.P; h=s.h; y=h//P.E; cur=set(s.cur)
        if not(h+1<2**P.dd and len(leaves(b))<=P.nu): raise Refuse('room')
        for f in b:
            N1(P,f)
            if f.l not in s.anc or not y-1<=f.e<=P.ep(f.l): raise Refuse('N2')
            ws=[x for p in f.pairs for x in p]+[f.cmx]
            if len(set(ws))!=len(ws): raise Refuse('N3')
            for t0,t1 in f.pairs:
                if (t0 in cur) if f.e==y else (t0 in s.old or t1 in cur): raise Refuse('N4')
                cur.add(t0 if f.e==y else t1)
            proofs(P,s.anc[f.l],f)
        c=Pruned.__new__(Pruned); c.P=P; c.h=h+1; c.nt=copy.copy(s.nt); c.nt.a=list(s.nt.a); c.hf=copy.copy(s.hf); c.hf.a=list(s.hf.a)
        c.nt.push(P.T('nd',P.d,leaves(b)))
        if y>=1 and h==y*P.E+P.L: c.hf.push(P.T('hn',P.d,P.file(s.old)))
        c.old,c.cur=(cur,set()) if (h+1)%P.E==0 else (s.old,cur)
        c.anc={l:a for l,a in s.anc.items() if P.ep(l)>=(h+1)//P.E-1}; c.anc[h+1]=P.an(P.ep(h+1),c.nt.root(),c.hf.root())
        return c
class Acct:
    def __init__(s,P,honest=True):
        s.P=P; s.sk=P.fresh(); s.r=P.H('key',s.sk,5); s.avk=('vk',s.r); s.vr=P.H('key',s.sk,4); s.hk=P.H('key',s.vr,3)
        if honest: P.honest[s.avk]=s
    def be(s,k): return s.P.H('key',s.vr,1,k)
    def nk(s,k): return s.P.H('key',s.vr,2,k)
    def ak(s,k): return s.P.ak(s.avk,s.be(k))
    def pk(s,k): return s.P.pk(s.ak(k),s.nk(k))
    def full(s,k,N): return Note(N,ak=s.ak(k),nk=s.nk(k),be=s.be(k),avk=s.avk,k=k)
    def recompute(s,q,i):
        P=s.P; c=q.cells[i]; hi=q.lo+len(q.cells)
        al=[P.alpha(k,th,ncm(P,N)) for k,N,th in c.acts]+[0]*(P.C-len(c.acts))+[P.afee(P.kap(c.fn[1],c.fn[0]),c.fn[2],c.fn[3]) if c.fn else 0]
        return P.cell((P.rk(P.rng(c.ze,q.lo,hi),[P.ak(s.avk,b) for b in c.bes]),P.H('acts',*al),c.rho,c.sg,c.o,c.eb))
    def press(s,q):
        "device: q = (hd, lo, cells)"
        P=s.P; hi=q.lo+len(q.cells)
        if not(0<=q.lo<hi<=len(q.hd.As)) or any(len(c.acts)>P.C or len(c.bes)!=P.C for c in q.cells): raise Refuse('Dshape')
        P.need('D1',all(s.recompute(q,i)==q.hd.As[q.lo+i] for i in range(len(q.cells))))
        fn=q.cells[-1].fn; net=sum(N.v if k=='s' else -N.v for c in q.cells for k,N,_ in c.acts)-(fn[2] if fn else 0)
        P.need('D2fee',not fn or net<=q.hd.vb); P.need('D2id',q.hd.id==0 or net<=q.hd.vb); P.need('D2none',fn or net<=0)
        tx=P.tx(q.hd); m=P.msg(tx,q.lo,hi); P.sigs.add((s.avk,m)); P.runs.append(Rec(acct=s,q=q,tx=tx,lo=q.lo,hi=hi,eff=eff(q.hd),net=net,m=m))
    def accept(s,k,N,ch):
        P=s.P
        return ((N.pk==s.pk(k) or 'wPk' in P.off) and (ch.leaf(ncm(P,N)) or 'wLeaf' in P.off) and (not ch.shown0(nmk(P,s.full(k,N))) or 'wSpent' in P.off))
    def plan(s,ins,outs,chg,vb=0,id=0,ext=0,memo=0,eb=99,z=None):
        P=s.P; z=P.fresh() if z is None else z; n=len(ins)+len(outs); pkx,w,cap=chg
        if not(1<=n<=P.nmax and abs(vb)<=P.M and 0<=cap<=w<=P.M and all(0<=N.v<=P.M and N.pk==s.pk(k) for k,N in ins) and all(0<=v<=P.M for _,v in outs)
               and len({ncm(P,N) for _,N in ins})==len(ins) and sum(N.v for _,N in ins)-sum(v for _,v in outs)-w==vb and (ins or id)): raise Refuse('plan')
        req=(tuple((k,N.pk,N.v,N.psi,N.rcm) for k,N in ins),tuple(outs),chg,vb,id,ext,memo,eb); ct=[0]
        def co(): ct[0]+=1; return P.H('co',s.hk,z,P.u('i_co_req',req),ct[0])
        acts=[('s',k,N) for k,N in ins]+[('o',pk,v) for pk,v in outs]; keys=[co() for _ in acts]; rd=list(keys)
        if getattr(P,'force',None) is not None: keys=P.force(n)
        acts=[a for _,_,a in sorted(zip(keys,range(n),acts),key=lambda t:t[:2])]
        rd.append(co()); mask=rd[-1]%P.MOD; tau=co(); c=-(-n//P.C)
        gi=None if id else next(i for i,a in enumerate(acts) if a[0]=='s'); g=P.pub(id) if id else ncm(P,acts[gi][2]); gj=0 if id else gi//P.C
        cells=[]
        for j in range(c):
            A=[]
            for a in acts[j*P.C:(j+1)*P.C]:
                A.append(Rec(kind='s',N=s.full(a[1],a[2]),th=co(),be=s.be(a[1])) if a[0]=='s' else Rec(kind='o',pk=a[1],v=a[2],th=co(),s=co(),rcm=co(),be=co()))
            cells.append(Rec(acts=A,avk=s.avk,pad=[co() for _ in range(P.C-len(A))],ze=co(),rho=P.rho(tau,g),tau=tau if j==gj else 0,g=g if j==gj else 0,new=j==0,clr=j==gj,eb=eb,lo=0,hi=c))
        pl=Draft(P,cells,(pkx,co(),w,cap),vb,id,ext,memo,mask); pl.owner=s; pl.rd=rd; pl.args=(ins,outs,chg,vb,id,ext,memo,eb,z); s.press(pl.req(0,c)); return pl
    def prove(s,pl,ch,l,fee):
        if l>len(ch) or not all(s.accept(a.N.k,a.N,ch) for c in pl.cells for a in c.acts if a.kind=='s'): raise Refuse('prove')
        f=pl.form(ch,l,fee)
        for j in range(len(f.As)): V(s.P,ch.anc[l][0],f,j,f.VW[j])
        return f
class Draft:
    "cells with free openings (honest plans and hostile drafts); o0 = claimed owed bit of the last cell"
    def __init__(s,P,cells,fn,vb=0,id=0,ext=0,memo=0,mask=0,o0=0,n=None):
        s.P,s.cells,s.fn=P,cells,fn; s.ws=[]; s.ops=[]; prev=(0,0,0,mask%P.MOD,o0,0); c=len(cells)
        for j,ce in enumerate(cells):
            bes=[a.be for a in ce.acts]+list(ce.pad); ce.bes=bes
            pos=[Rec(kind='s',v=a.N.v,th=a.th,nk=a.N.nk,psi=a.N.psi,rcm=a.N.rcm) if a.kind=='s' else Rec(kind='o',v=a.v,th=a.th,s=a.s,kap=P.kap(a.rcm,a.pk)) for a in ce.acts]
            aks=[a.get('ak') or P.ak(ce.avk,a.be) for a in ce.acts]+[P.ak(ce.avk,b) for b in ce.pad]
            if 'prev' in ce: prev=ce.prev(prev)
            w=Rec(prev=prev,ga=ce.get('ga') or P.rng(ce.ze,ce.lo,ce.hi),rho=ce.rho,tau=ce.tau,g=ce.g,aks=aks,eb=ce.eb,new=ce.new,clr=ce.clr,pos=pos,fn=(P.kap(fn[1],fn[0]),fn[2],fn[3]))
            op,ns=opening(P,w,j==0,j==c-1,vb); s.ws.append(w); s.ops.append(op); prev=op
            for a,x in zip(ce.acts,ns):
                if a.kind=='o': a.N=Note(pk=a.pk,v=a.v,psi=x[1],rcm=a.rcm)
        if c and 'prev' not in cells[0]: l=s.ops[-1]; s.ws[0].prev=(l[0],l[1],l[2],mask%P.MOD,o0,l[5])
        s.hd=Rec(n=sum(len(c.acts) for c in cells) if n is None else n,vb=vb,id=id,ext=ext,memo=memo,As=[P.cell(o) for o in s.ops])
    def req(s,lo,hi):
        c=len(s.cells)
        return Rec(hd=s.hd,lo=lo,cells=[Rec(acts=[(a.kind,a.N,a.th) for a in ce.acts],bes=ce.bes,ze=ce.ze,rho=ce.rho,sg=op[3],o=op[4],eb=ce.eb,fn=s.fn if j==c-1 else None)
                  for j,(ce,op) in list(enumerate(zip(s.cells,s.ops)))[lo:hi]])
    def outs(s): return [a.N for c in s.cells for a in c.acts if a.kind=='o']
    def chg(s,fee): return Note(pk=s.fn[0],v=(s.fn[2]-fee)%s.P.MOD,psi=s.P.chgpsi(s.hd.As[-1]),rcm=s.fn[1])
    def form(s,ch,l,fee=0,e=None,last=False):
        P=s.P; e=P.ep(l) if e is None else e; an,rt,hist=ch.anc[l]; VW=[]; prs=[]; eh=P.ep(l)
        for w in s.ws:
            pos=[]
            for p,a in enumerate(w.pos):
                x=posnote(P,w,p)
                if a.kind=='o': prs.append((x[3],P.pad(w.rho,a.s))); pos.append(a.cp()); continue
                prs.append((P.nf(x[4],e),P.nf(x[4],e+1))); pt=ch.path(x[3],l,last) or [(0,0)]*P.d+[(1,0)]*P.dd
                rd={g:r for g in range(P.index(pt)//P.E,min(e,eh)) for r in [ch.read(P.nf(x[4],g),g,eh)] if r}
                pos.append(a.cp(path=pt,reads=rd))
            VW.append(w.cp(pos=pos,rt=rt,hist=hist))
        SW=[Rec(avk=c.get('savk',c.avk),ga=w.ga,rest=P.rest(*op[1:]),bes=c.bes,lo=c.get('slo',c.lo),hi=c.get('shi',c.hi)) for c,w,op in zip(s.cells,s.ws,s.ops)]
        return s.hd.cp(As=list(s.hd.As),l=l,e=e,pairs=prs,fee=fee,cmx=ncm(P,s.chg(fee)) if s.cells else 0,VW=VW,SW=SW)
