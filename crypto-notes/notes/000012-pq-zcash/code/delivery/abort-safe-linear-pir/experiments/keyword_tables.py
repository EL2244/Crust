# keyword tables, chains and server at small size. p=61441, cubic primes, the bin a hash of the word, column 0 of a table zero; the LWE box (n=2048) is in keyword_session.py
import os; os.environ['OPENBLAS_NUM_THREADS']='1'
import numpy as np, hashlib, itertools
p=61441; k=31; m0=32; A1=2; CAP=170; CLR=50; QP=8; T=3*QP+2; EM=17; W=EM+T-1; NX=384; RESET=4; PC=5; n=2048
rng=np.random.default_rng(11); h=lambda *x:hashlib.blake2s(b'|'.join(x)).digest()
def H(cnt,*x):
    v=np.frombuffer(hashlib.shake_128(b'|'.join(x)).digest(2*(cnt+cnt//4+32)),dtype='<u2').astype(np.int64); return v[v<p][:cnt]
INV=np.zeros(p,dtype=np.int64); INV[1]=1
for i in range(2,p): INV[i]=(p-p//i)*INV[p%i]%p
gen=next(g for g in range(2,p) if all(pow(g,(p-1)//f,p)!=1 for f in(2,3,5)))
def minpoly(z):  # K=F[t]/(t^3-gen)
    a,b,c=[int(v) for v in z]
    if b==0 and c==0: b=1
    return np.array([(-3*a)%p,(3*a*a-3*gen*b*c)%p,(-(a**3+gen*b**3+gen*gen*c**3-3*gen*a*b*c))%p])
FORCE={}
def point(w,salt):
    Y=np.zeros((k,3),dtype=np.int64); Y[int(H(1,b'bin',salt,w)[0])%k,0]=1
    return FORCE.get((salt,w),minpoly(H(3,b'pt',salt,w))),Y
def mulX(F,pr):
    a,b,c=[pr[:,None,i] for i in range(3)]; t=F[:,:,2]; return np.stack([-t*c,F[:,:,0]-t*b,F[:,:,1]-t*a],axis=2)%p
def solve(A,Bm):
    N=A.shape[0]; M=np.hstack([A,Bm])%p
    for c in range(N):
        z=np.flatnonzero(M[c:,c])
        if not len(z): return None
        if z[0]: M[[c,c+z[0]]]=M[[c+z[0],c]]
        M[c,c:]=M[c,c:]*INV[M[c,c]]%p; M[c+1:,c:]=(M[c+1:,c:]-np.outer(M[c+1:,c],M[c,c:]))%p
    X=M[:,N:].copy()
    for c in range(N-1,0,-1): X[:c]=(X[:c]-np.outer(M[:c,c],X[c]))%p
    return X
def build(pr,Y,rhs):
    F=np.tile([[[1,0,0]]],(len(pr),1,1)); G=[]
    for e in range(EM): G.append(F); F=mulX(F,pr)
    G=np.array(G); Q=np.zeros((EM,m0),dtype=np.int64); bn=Y[:,:,0].argmax(1)
    for a in set(bn):
        ix=np.flatnonzero(bn==a); d=3*len(ix); X=solve(G[:d,ix,0].reshape(d,d).T,rhs[ix].reshape(-1,1))
        if X is None: return None
        Q[:d,a+1]=X[:,0]
    return Q
def km(a,b):
    c=np.zeros(np.broadcast(a[...,0],b[...,0]).shape+(15,),dtype=np.int64)
    for i in range(8): c[...,i:i+8]=(c[...,i:i+8]+a[...,i:i+1]*b)%p
    c[...,:7]=(c[...,:7]+gen*c[...,8:])%p; return c[...,:8]
one=np.eye(8,dtype=np.int64)[0]
def kp(a,N):
    o=[one]
    for _ in range(N-1): o.append(km(o[-1],a))
    return np.array(o)
def kinv(a):
    r=np.broadcast_to(one,a.shape).copy(); e=p**8-2
    while e:
        if e&1: r=km(r,a)
        a=km(a,a); e>>=1
    return r
def divide(N,pr):
    N=N.copy(); q=np.zeros((len(N),N.shape[1]-3),dtype=np.int64)
    for e in range(N.shape[1]-1,2,-1):
        t=N[:,e]; q[:,e-3]=t
        for j in range(3): N[:,e-1-j]=(N[:,e-1-j]-t*pr[:,j])%p
    return q,N[:,:3]
def verify(Q,pr,Y,rhs):   # a node's test that Q takes the values rhs at the primes, at one hashed point of degree 8
    Uu=np.einsum('ea,iaj->iej',Q[:,1:],Y)%p; N=np.zeros((len(Y),EM+2),dtype=np.int64)
    for j in range(3): N[:,j:j+EM]+=Uu[:,:,j]
    N[:,:EM]+=Q[None,:,0]; N[:,:3]-=rhs
    ga=H(8,b'g',Q.tobytes()); g=kp(ga,len(Y)); Hh=(divide(N%p,pr)[0].T@g)%p
    tp=kp(H(8,b't',Q.tobytes(),Hh.tobytes()),EM); pi=(Q.T@tp)%p
    S=np.einsum('iaj,ac->ijc',Y,pi[1:])%p; S[:,:,0]-=rhs; v=(pi[0]+sum(km(S[:,j]%p,tp[j]) for j in range(3)))%p
    den=(tp[3]+pr[:,0:1]*tp[2]+pr[:,1:2]*tp[1]+pr[:,2:3]*one)%p
    return bool((km(km(v,g),kinv(den)).sum(0)%p==km(Hh,tp[:EM-1]).sum(0)%p).all())
w0=pow(gen,(p-1)//NX,p); XI=np.array([pow(w0,i,p) for i in range(NX)]); VX=np.array([[pow(int(x),e,p) for e in range(W)] for x in XI])
AL=np.array([[pow(a+1,j,p) for j in range(A1)] for a in range(8*A1)]); NC=NX*8*A1
ext=lambda v:np.einsum('lj,...js->...ls',AL,v.reshape(v.shape[:-1]+(A1,16)))%p
def tree(L):
    N=1
    while N<len(L): N*=2
    t=[list(L)+[b'-']*(N-len(L))]
    while len(t[-1])>1: x=t[-1]; t.append([h(x[i],x[i+1]) for i in range(0,len(x),2)])
    return t
path=lambda t,i:[lv[(i>>d)^1] for d,lv in enumerate(t[:-1])]
def climb(x,i,pt):
    for s in pt: x=h(x,s) if i%2==0 else h(s,x); i//=2
    return x
code=lambda v:np.array([v&32767,v>>15,0]); dec=lambda z:int(z[0]+(z[1]<<15)) if z[2]==0 and z[1]<16 and z[0]<32768 else None
cen=lambda v:np.where(v>p//2,v-p,v)
def toep(Q):
    D=np.zeros((W,k,T),dtype=np.int64)
    for t in range(T): D[t:t+EM,:,t]=cen(Q[:,1:])
    return D.reshape(W,-1)
class Chain:   # full node + builder
    def __init__(s,salt): s.salt=salt; s.u=[]; s.hdr=h(salt)
    def mask(s,w,close): return H(3,b'mk',close,w)
    def add(s,blocks):
        tr=[tree([h(b'r',w,pl) for w,pl in bl]) for bl in blocks]
        for t in tr: s.hdr=h(s.hdr,t[-1][0])
        close=s.hdr; at={}
        for bi,bl in enumerate(blocks):
            for li,(w,_) in enumerate(bl): at.setdefault(w,[]).append(bi<<15|li)
        runs=[]; val={}
        for w,pl in at.items():
            if len(pl)>1: val[w]=1<<18|len(runs); runs.append(pl)
            else: val[w]=pl[0]
        cnt={}; stash=[]; ws=[]; P={w:point(w,s.salt) for w in at}
        for w in at:
            ky=tuple(P[w][0]); bn=int(P[w][1][:,0].argmax())
            if (bn,ky) in cnt: stash.append(w); continue
            cnt[bn,ky]=1; c=cnt[bn]=cnt.get(bn,0)+1
            (stash if c>PC else ws).append(w)
        parts=[]
        if len(ws)>=CLR:
            g=1
            while max(np.bincount([h(b'p',close,w)[0]%g for w in ws]))>CAP: g*=2
            for j in range(g):
                x=[w for w in ws if h(b'p',close,w)[0]%g==j]; pr=np.array([P[w][0] for w in x]); Y=np.array([P[w][1] for w in x]); rhs=np.array([(s.mask(w,close)+code(val[w]))%p for w in x])
                r=build(pr,Y,rhs)
                if r is None: return 'no table'
                if not verify(r,pr,Y,rhs): return 'verify fails'
                parts.append(dict(Q=r,x=x,pr=pr,Y=Y,rhs=rhs))
        else: stash+=ws
        rt=tree([h(b'run',repr(r).encode()) for r in runs]+[b'z'])
        meta=(len(parts),[(h(b's',w)[:8],val[w]) for w in stash],rt[-1][0],len(runs))
        u=dict(blocks=blocks,tr=tr,close=close,parts=parts,runs=runs,rt=rt,meta=meta,at=at); s.u.append(u); s.commit(len(s.u)-1); return 'ok'
    def commit(s,b):
        u=s.u[b]; ch,mc=([b'0']*NC,b'0') if b%RESET==0 else (s.u[b-1]['ch'],s.u[b-1]['mc'])
        for q in u['parts']:
            q['cells']=ext(VX[:,:EM]@q['Q']%p).reshape(NC,16); f=q['cells'].astype('<u2'); ch=[h(ch[i],f[i].tobytes()) for i in range(NC)]
        u['ch']=ch; u['mc']=h(mc,repr(u['meta']).encode()); u['ct']=tree(ch); u['root']=h(u['ct'][-1][0],u['mc'])
    def truth(s,needs,lo,hi): return {(w,b,pl) for b in range(lo,hi) for w in needs for pl in s.u[b]['at'].get(w,[])}
class Server:
    def __init__(s,c): s.c=c
    def meta(s,b): return s.c.u[b]['meta']
    def top(s,b): return s.c.u[b]['ct'][-1][0]
    def Q(s,b,j,use): return s.c.u[b]['parts'][j]['Q']
    def bend(s,o,w): pass
    def pi(s,xi,rho): return sum(r*(VX[xi,:EM]@s.Q(*i,'p')%p) for i,r in rho.items())%p
    def cells(s,i,a,e): return [[ext(VX[i//(8*A1),:EM]@s.Q(b,j,'c')%p)[i%(8*A1)] for j in range(len(s.c.u[b]['parts']))] for b in range(a,e+1)],path(s.c.u[e]['ct'],i)
    def run(s,b,i): return s.c.u[b]['runs'][i],path(s.c.u[b]['rt'],i)
    def row(s,b,v):
        u=s.c.u[b]
        return u['blocks'][v>>15][v&32767],path(u['tr'][v>>15],v&32767)
def curve(P,r):  # the query: polynomials with prescribed values at the points P
    q=len(P); pc=np.array([x[0] for x in P]).reshape(q,3); M=np.zeros((T,q,3),dtype=np.int64); v=np.tile([[[1,0,0]]],(q,1,1))
    for e in range(T): M[e]=v[:,0]; v=mulX(v,pc)
    M=M.reshape(T,3*q); top=r.integers(0,p,(k,T))[:,3*q:]; tg=np.array([x[1] for x in P]).reshape(q,k,3).transpose(1,0,2).reshape(k,3*q)
    return np.hstack([solve(M[:3*q].T,((tg-top@M[3*q:])%p).T).T,top]) if q else top,pc
def plain(Q,f):
    R=np.zeros(W,dtype=np.int64); Cc=Q[:,1:]@f%p
    for e in range(EM): R[e:e+T]+=Cc[e]
    R[:EM]+=Q[:,0]; return R%p
def unit(tag,cnt,extra=()):
    rows=[(b'%s.%d'%(tag,i),b'pay') for i in range(cnt)]+list(extra); ix=rng.permutation(len(rows)); rows=[rows[i] for i in ix]; m=len(rows)//2; return [rows[:m],rows[m:]]
