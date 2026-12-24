# ideal ledger of the recursive design (proofs and signatures are oracles; hashes are real)
import hashlib
def enc(x):
    if isinstance(x,int): return b'i'+x.to_bytes(16,'little',signed=True)
    if isinstance(x,str): x=x.encode()
    return len(x).to_bytes(4,'little')+x
import functools
@functools.lru_cache(maxsize=400000)
def H(tag,*a,n=32):
    m=enc(tag)+b''.join(enc(x) for x in a)
    return hashlib.blake2b(m,digest_size=n).digest() if n<=64 else hashlib.shake_128(m).digest(n)
def xor(a,b):
    n=min(len(a),len(b)); return (int.from_bytes(a[:n],'little')^int.from_bytes(b[:n],'little')).to_bytes(n,'little')
Z=bytes(32)
class P:  # toy parameters
    E=16; lag=7; fin=5
def xl(l): return max(l-1-P.lag,0)//P.E
def end(e): return (e+2)*P.E-1
# stub KEM with ML-KEM-1024 lengths; ideal: only code that is given dk calls Decaps
L=1568
def keygen(d): return H('ek',d,n=L)
def encaps(ek,m):
    he=H('he',ek); return xor(m,H('kmask',he))+H('ct',he,m,n=L-32), H('K',m,he)
def decaps(d,ct):
    ek=keygen(d); he=H('he',ek); m=xor(ct[:32],H('kmask',he)); c2,K=encaps(ek,m)
    return K if c2==ct else H('J',d,ct)
def pkof(ak,nk): return H('pk',ak,H('nk',nk))
def kof(rcm,pk): return H('k',rcm,pk)
def cmof(k,psi,v): return H('cm',k,psi,v)
class Note:
    __slots__=('ak','nk','rcm','psi','v','cm','mk','j')
    def __init__(s,ak,nk,rcm,psi,v,j=None):
        s.ak,s.nk,s.rcm,s.psi,s.v,s.j=ak,nk,rcm,psi,v,j
        s.cm=cmof(kof(rcm,pkof(ak,nk)),psi,v); s.mk=H('mk',nk,ak,rcm,psi)
    def __eq__(s,o): return isinstance(o,Note) and s.cm==o.cm
    def __hash__(s): return hash(s.cm)
    def nf(s,e): return H('nf',s.mk,e)
    def __deepcopy__(s,m): return s
class Plan:
    """witness; slots: ('in',Note) | ('out',k,v,s). immutable once sealed"""
    def __init__(s,z,ins,mint=None,vbal=0):
        s.z=z; s.ins=ins; s.mint=mint; s.vbal=vbal
        s.g=H('in',mint) if mint else ins[0].cm
        s.rho=H('rho',H('tau',z),s.g)
    def psi(s,a): return H('pad',s.rho,H('s',s.z,a))
    def seal(s,outs,kchg,w,feemax,emax,expiry):
        # outs: list of (k,v,a)
        sl=[('in',n) for n in s.ins]+[('out',k,v,s.psi(a)) for k,v,a in outs]
        sl.sort(key=lambda t:H('ord',s.z,t[1].cm if t[0]=='in' else t[3]))
        s.sl=sl; s.kchg,s.w,s.feemax,s.emax,s.expiry=kchg,w,feemax,emax,expiry
        assert sum(n.v for n in s.ins)-sum(o[1] for o in outs)-w==s.vbal and w>=feemax>=0, 'balance'
        c=(len(sl)+3)//4; s.D=[]
        for j in range(c):
            al=[H('spend',H('th',s.z,i),t[1].cm) if t[0]=='in' else H('output',H('th',s.z,i),cmof(t[1],t[3],t[2])) for i,t in enumerate(sl) if i//4==j]
            af=H('fee',kchg,w,feemax) if j==c-1 else Z
            s.D.append(H('desc',H('rk',s.z,j),H('link',H('acts',*al,af),s.rho,H('sig',s.z,j),emax)))
        s.A=s.D[-1]; return s
    def setmemo(s,memo):
        s.memo=memo; s.txid=H('txid',len(s.sl),s.vbal,s.expiry,*s.D,memo,s.mint or Z); return s
    def __deepcopy__(s,m): return s
class Form:
    """public: txid,D,memo,pairs,fee,cmchg,e,expiry,mint (the id word; a fresh id issues -vbal, uncapped in the toy),vbal ; anchor (hidden once lifted)"""
    def __init__(s,plan,blk,fee):
        s.plan=plan; s.anc=blk; s.e=xl(blk.l); s.fee=fee; s.txid=plan.txid; s.memo=plan.memo; s.D=plan.D; s.A=plan.A
        s.pairs=[(t[1].nf(s.e),t[1].nf(s.e+1)) if t[0]=='in' else (cmof(t[1],t[3],t[2]),t[3]) for t in plan.sl]
        s.cmchg=cmof(plan.kchg,plan.A,plan.w-fee); s.mint=plan.mint; s.expiry=plan.expiry; s.vbal=plan.vbal
    def size(s): return 60+32*len(s.D)+64*len(s.pairs)+len(s.memo)
    def __deepcopy__(s,m): return s
class Block:
    def __init__(s,par,nonce):
        s.par=par; s.l=par.l+1 if par else 0   # l = length of the chain ending here; height h=l-1
        s.forms=[]; s.nonce=nonce
        s.leaf=dict(par.leaf) if par else {}; s.T={e:set(v) for e,v in par.T.items()} if par else {}
        s.ids=set(par.ids) if par else set(); s.path=(par.path if par else [])+[s]; s.cache={}
    def ok(s,f):
        h=s.l-1
        if f.anc.l>h or s.path[f.anc.l].id!=f.anc.id or h>end(f.e): return False
        if f.expiry and f.expiry<h: return False
        if f.mint and f.mint in s.ids: return False
        ws=[w for p in f.pairs for w in p]+[f.cmchg]
        if len(set(ws))!=len(ws): return False
        a,b=s.T.get(f.e,()),s.T.get(f.e+1,())
        return all(p[0] not in a and p[1] not in b for p in f.pairs)
    def add(s,f,force=False):
        if not s.ok(f) and not (force and (s.l-1)//P.E in (f.e,f.e+1) and f.cmchg not in s.leaf and all(g.txid!=f.txid for g in s.forms)): return False
        h=s.l-1; y=h//P.E; assert y in (f.e,f.e+1)
        for p in f.pairs: s.T.setdefault(y,set()).add(p[y-f.e]); s.leaf.setdefault(p[0],h)
        s.leaf.setdefault(f.cmchg,h)
        if f.mint: s.ids.add(f.mint)
        s.forms.append(f); return True
    def close(s):
        s.forms.sort(key=lambda f:f.txid)
        s.root=H('root',*[w for f in s.forms for w in [p[0] for p in f.pairs]+[f.cmchg]])
        s.id=H('anchor',s.par.id if s.par else Z,s.root,s.l)
        s.dig=H('digest',s.root,*[f.memo for f in s.forms]); s.cum=H('digests',s.par.cum if s.par else Z,s.dig); return s   # a block's digest; a hash of all digests so far
    def has(s,b): return b.l<=s.l and s.path[b.l].id==b.id
    def __deepcopy__(s,m): return s
APPROVED=set()
def prove(plan,blk,fee):
    """ideal prover: any holder of the witness and of the approval. None if a statement is false."""
    e=xl(blk.l)
    if plan.txid not in APPROVED or e>plan.emax or not 0<=fee<=plan.feemax: return None
    for n in plan.ins:
        if n.cm not in blk.leaf: return None
        for f in range(blk.leaf[n.cm]//P.E,e):
            if n.nf(f) in blk.T.get(f,()): return None
    return Form(plan,blk,fee)
def spent(blk,n):
    return n.cm in blk.leaf and any(n.nf(f) in blk.T.get(f,()) for f in range(blk.leaf[n.cm]//P.E,(blk.l-1)//P.E+1))
