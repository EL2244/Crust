# symbolic ledger: free terms, ideal proofs, validator rules V1-V11 (no headers), toy sizes
import random, collections
from collections import namedtuple as NT
OFF=set(); OPT={}
def on(x): return x not in OFF
class Tm:
    __slots__=('tag','a','rnd','id')
    def __repr__(s): return '%s#%d'%(s.tag,s.id)
class W: pass
w=W()
def reset(seed):
    w.tb={}; w.rng=random.Random(seed); w.n=0
    w.ground=set(); w.proved={}; w.proveda=set(); w.provedn=set(); w.sealed=set(); w.sigs=set()
    w.tape={}; w.nv={}; w.out=False; w.log=[]; w.addr=[]; w.pid=H('pid')
def H(tag,*a):
    k=(tag,a); t=w.tb.get(k)
    if t is None:
        t=Tm(); t.tag=tag; t.a=a; t.rnd=w.rng.getrandbits(60); t.id=len(w.tb); w.tb[k]=t
    return t
def new(l='n'):
    w.n+=1; return H('$'+l,w.n)
def X(mask,pt): return H('X',mask,pt)          # pt + mask
def unX(mask,x): return x.a[1] if isinstance(x,Tm) and x.tag=='X' and x.a[0] is mask else None
def isT(x,tag): return isinstance(x,Tm) and x.tag==tag
VB=256; MOD=4096; NMAX=8; PL=4; BB=16; FMAX=7; LB=64; SH=2; MD=2; MMAX=4; SUB=600
Rule=NT('Rule','name t0 stage g0 Lam cuts depth Ks Rs pr room cap moved')
Cap=NT('Cap','bytes groups seals xnodes slow time recs')
CAP=Cap(400,8,4,2,5,400,5)
def era(r,t):
    e=0
    for c in r.cuts:
        if t>=c: e+=1
    return min(e,FMAX)
def mkrule(par,t0,stage,g0,Lam,cuts,depth,Ks,Rs,pr,room,cap):
    mv=par is not None and (par.g0,par.Lam,par.cuts,par.depth)!=(g0,Lam,cuts,depth)
    return Rule(H('br',par.name if par else 0,t0,stage,g0,Lam,cuts,depth,Ks,Rs,pr,room,cap),t0,stage,g0,Lam,cuts,depth,Ks,Rs,pr,room,cap,mv)
def idx(r,l): return era(r,max(l-r.g0,0))
def pbit(r,l): return 1 if era(r,l+r.Lam-1)>idx(r,l) else 0
def step(r,e):
    k=[K for K in r.Ks if K>=e and K<FMAX]
    return min(k) if k else None
# keys, notes
def Fk(z): return H('F',z)
def Lk(k,Y): return X(H('P',k),Y)
def leaf(Y,uw): return H('kd',H('vk',Y),uw)
def pad(p): return H('pp',p)
def tree(ls): return H('pn',*[ls[p] if p<len(ls) else pad(p) for p in range(PL)])
def mkkd(rt,hv,tm): return H('po',rt,hv,tm)
def mkpk(kd,bl,nk): return H('pk',H('ak',bl,kd if on('ak.kd') else 0),H('nk',nk,w.pid))
def mkcm(ow,al,j,v): return H('cm',ow,al if on('cm.al') else 0,j if on('cm.j') else 0,w.pid,v)
def wd(y,b,k): return H('wd',y,b+BB*k)
Op=NT('Op','kd bl nk rcm v al j')
def o_cm(o): return mkcm(H('ow',o.rcm,mkpk(o.kd,o.bl,o.nk)),o.al,o.j,o.v)
def o_c(o): return wd(o_cm(o),0,1)
def o_y(o,f):
    c=o_c(o); return H('nf',H('xor',H('k1',o.nk,c),H('k2',o.rcm,c)),w.pid,c,f)
def d_y(s,f): return H('dm',s,w.pid,f)
def name(y): return H('nm',y)
def mkD(ow,wv,cap,lmax,id_,c0,c1):
    x=H('fe0',ow if on('D.ow') else 0,wv if on('D.w') else 0,cap if on('D.cap') else 0,lmax if on('D.lmax') else 0)
    x=H('fe1',x,id_ if on('D.id') else 0)
    return H('D2',H('D1',x,c0 if on('D.c') else 0),c1 if on('D.c') else 0)
def mkB(th,sm,acc,rem,Ds,kd,n,g):
    return H('B',th,sm if on('B.sm') else 0,acc if on('B.acc') else 0,rem if on('B.rem') else 0,H('D3',Ds,kd if on('D.kd') else 0),n if on('B.n') else 0,g if on('B.g') else 0)
def mkal(a,g): return H('bn1',H('bn0',a),g if on('al.g') else 0)
def mintal(t,i): return H('bnm',t if on('mint.t') else 0,i//2),i%2
Form=NT('Form','br n R vbal exp tp a cm parts l fee nf0 nf1 sigs')
def tid(tp): return H('id',*tp[0][0]) if tp and tp[0] else 0
def lam(p): return H('fm',p)
def mk_m(f):
    s=lambda k,v: v if on('m.'+k) else 0
    return H('tx',w.pid,s('br',f.br),s('n',f.n),s('R',f.R),s('vbal',f.vbal),H('fmt',s('exp',f.exp),s('tp',f.tp)),s('a',f.a),s('cm',f.cm[1:]),s('lam',tuple(lam(p) for p in f.parts)))
def core(f): return H('core',f.br,f.n,f.R,f.vbal,f.exp,f.tp,f.a,f.cm,tuple((lam(p),p[0]) for p in f.parts),f.l,f.fee,f.nf0,f.nf1)
def C_(n): return (n+1)//2
def fbytes(n,R,p,tp,plens): return n*(1+p)+(C_(n)+SH-1)//SH+R+(len(tp[0])+len(tp[1]) if tp else 0)+sum(plens)
def floor(r,f,p): return r.pr*fbytes(f.n,f.R,p,f.tp,[x[0] for x in f.parts])
# chain state
class St:
    __slots__=('par','t','rs','files','pool','utxo','mints','blk','rules','info')
def start(rules):      # the empty state
    s=St(); s.par=None; s.t=0; s.rs=(0,); s.files={}; s.pool=0; s.utxo={}; s.mints=(); s.blk=None; s.rules=rules; s.info=()
    return s
def rule(s,t):
    r=None
    for x in s.rules:
        if x.t0<=t: r=x
    return r
def HM(r): return 2**r.depth
def leaves(rc):
    out=[]
    while rc!=0:
        for p,x in enumerate(rc.a[2]): out.append((rc.a[1],p,x))
        rc=rc.a[0]
    return out
_lc={}
def leafset(rc):
    v=_lc.get(rc)
    if v is None: v=_lc[rc]=frozenset(x for _,_,x in leaves(rc))
    return v
def rt(s,l,r): return H('rt',r.depth,s.rs[l])
def nr(s,e):
    x=H('nr0',w.pid)
    for f in range(e): x=H('nr',f,x,s.files.get(f,frozenset()))
    return x
def nrfiles(x):
    d={}
    while x.tag=='nr': d[x.a[0]]=x.a[2]; x=x.a[1]
    return d
Stm=NT('Stm','f core rt nr zid e p ty nx m K')
def stm(s,f,r):
    e=idx(r,f.l); K=step(r,e); R_=rt(s,f.l,r); N_=nr(s,e); z=H('zid',R_,N_) if r.stage=='Q' else 0; c=core(f)
    return Stm(f,c,R_,N_,z,e,pbit(r,f.l),H('ty',r.name,K),H('nx',c if on('nx.core') else mk_m(f),R_ if on('nx.rt') else 0,z),mk_m(f),K)
def slot(x,g,j):
    f=x.f; J=2*g+j
    if J>=f.n: return mkcm(0,mkal(f.a,g),1,0),name(d_y(0,x.e)),(name(d_y(0,x.e+1)) if x.p else None)
    return f.cm[J],f.nf0[J],(f.nf1[J] if x.p else None)
In=NT('In','real bl nk rcm v al j b s')
Seat=NT('Seat','rt hv tm on Y uw ps k')
Wit=NT('Wit','kd th sm acc rem th_ sm_ acc_ rem_ Ds w cap lmax ow vo seat ins ke nu')
def rng_(v,b): return isinstance(v,int) and 0<=v<b
def relation(x,g,W_,free=None):
    """ports (y0,y1,B,B',q), pc if clauses 1-6 hold, else None; free: what a deleted clause leaves to the prover"""
    f=x.f; C=C_(f.n); fee=f.fee if g==0 or not on('c3.fee0') else 0; vb=f.vbal if g==0 else 0
    y0=[];y1=[];cs=[]; fl=None; free=free or {}
    for j,i in enumerate(W_.ins):
        if on('c1.b') and not rng_(i.b,BB): return None
        if on('c3.v') and not rng_(i.v,VB): return None
        if i.real:
            o=Op(W_.kd if on('c1.kd') else free.get(('kd',j),W_.kd),i.bl,i.nk,i.rcm,i.v,i.al,i.j)
            if on('c1.climb') and wd(o_cm(o),i.b,1) not in leafset(x.rt.a[1]): return None
            if on('c2'):
                fl=fl or nrfiles(x.nr)
                for e in range(max(i.b,0),x.e):
                    if name(o_y(o,e)) in fl[e]: return None
            cs.append(o_c(o))
            if on('c1.y') or 's' not in free: y0.append(o_y(o,x.e)); y1.append(o_y(o,x.e+1) if x.p else 0)
            else: y0.append(d_y(free['s'],x.e)); y1.append(d_y(free['s'],x.e+1) if x.p else 0)
        else:
            if on('c1.dv') and i.v!=0: return None
            cs.append(0 if on('c1.dc') else free.get(('c',j),0))
            if on('c1.dm') or ('o',j) not in free: y0.append(d_y(i.s,x.e)); y1.append(d_y(i.s,x.e+1) if x.p else 0)
            else: y0.append(o_y(free['o',j],x.e)); y1.append(o_y(free['o',j],x.e+1) if x.p else 0)
    al=mkal(f.a,g)
    for j in (0,1):
        if on('c3.cm') and slot(x,g,j)[0] is not mkcm(W_.ow[j],al,j,W_.vo[j]): return None
        if on('c3.vo') and not rng_(W_.vo[j],VB): return None
    if on('c3.chg') and W_.vo[0]!=W_.w-fee: return None
    if on('c3.cap') and not fee<=W_.cap: return None
    if on('c3.w') and not (0<=W_.cap<=W_.w<VB): return None
    if on('c3.lmax') and not (f.l<=W_.lmax<LB): return None
    if not all(rng_(v,b) for v,b in ((W_.sm,MOD),(W_.sm_,MOD),(W_.acc,2**PL),(W_.acc_,2**PL),(W_.rem,2**PL),(W_.rem_,2**PL))): return None
    if on('c3.sm') and (W_.sm-W_.sm_-sum(i.v for i in W_.ins)+W_.vo[1]+W_.w+vb)%MOD: return None
    B=mkB(W_.th,W_.sm,W_.acc,W_.rem,mkD(W_.ow[0] if g==0 else 0,W_.w,W_.cap,W_.lmax,tid(f.tp),cs[0],cs[1]),W_.kd,f.n,g)
    B_=mkB(W_.th_,W_.sm_,W_.acc_,W_.rem_,W_.Ds,W_.kd if on('c4.kd') else free.get('kd_',W_.kd),f.n,(g-1)%C)
    s=W_.seat
    if on('c5.kd') and W_.kd is not mkkd(s.rt,s.hv,s.tm): return None
    if on('c5.odd') and not (rng_(s.tm,2**PL) and s.tm%2): return None
    if on('c5.R') and g>=f.R and s.on: return None
    a0,r0=W_.acc_,W_.rem_
    if g==0:
        if on('c5.start'): a0,r0=0,s.tm
        if on('c5.end') and W_.rem_!=0: return None
    if s.on:
        if not rng_(s.ps,PL): return None
        if on('c5.leaf') and not (isT(s.rt,'pn') and s.rt.a[s.ps] is leaf(s.Y,s.uw)): return None
        if on('c5.acc') and a0>>s.ps&1: return None
        if W_.acc!=a0|1<<s.ps or W_.rem!=r0//2: return None
    elif on('c5.copy') and (W_.acc,W_.rem)!=(a0,r0): return None
    q=0
    if x.zid!=0:
        sw=W_._replace(ke=0,kd=0,nu=0); q=(W_.nu,H('tg',W_.ke,W_.nu),X(H('st',W_.ke,W_.nu),sw))
    return (tuple(y0),tuple(y1),B,B_,q),(Lk(s.k,s.Y) if on('c5.pc') else free.get('pc',Lk(s.k,s.Y)))
def Tie(x,g,ports):
    y0,y1,B,B_,q=ports; f=x.f
    for j in (0,1):
        _,n0,n1=slot(x,g,j)
        if on('Tie.nf') and (name(y0[j]) is not n0 or (name(y1[j]) is not n1 if x.p else y1[j]!=0)): return False
    if on('Tie.a') and name(B) is not f.a[g]: return False
    if on("Tie.a'") and name(B_) is not f.a[(g-1)%C_(f.n)]: return False
    return True
