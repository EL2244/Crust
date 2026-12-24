# suite_c.py DIR: second signer and verifier in numpy (fields, relations, rounds, the hash of suite C), against the vectors of shared/aes-signer/build.sh c
import numpy as np, sys, json
U=np.uint64; Z0=U(0); A=lambda x:np.array(x,dtype=U); X=np.bitwise_xor.reduce
np.seterr(over='ignore')
def km(a,b):
    a,b=np.broadcast_arrays(A(a),A(b)); a=a.copy(); r=np.zeros_like(a)
    for i in range(64): r^=a&(Z0-((b>>U(i))&U(1))); a=(a<<U(1))^(U(27)&(Z0-(a>>U(63))))
    return r
def lm(a,b):
    a,b=np.broadcast_arrays(a,b); t=km(np.stack([a[...,0],a[...,1],a[...,0]^a[...,1]]),np.stack([b[...,0],b[...,1],b[...,0]^b[...,1]]))
    return np.stack([t[0]^km(t[1],1<<61),t[2]^t[0]],-1)
lk=lambda a,k:km(a,A(k)[...,None]); L=lambda k:np.stack([A(k),np.zeros_like(A(k))],-1); ONE=A([1,0])
B=np.zeros((128,2),U); B[np.arange(128),np.arange(128)//64]=U(1)<<(np.arange(128,dtype=U)%U(64)); FR=[B]
for j in range(127): FR.append(lm(FR[-1],FR[-1]))
def fr(a,j):
    r=np.zeros_like(a); T=FR[j%128]
    for i in range(128): r^=T[i]&(Z0-((a[...,i//64]>>U(i%64))&U(1)))[...,None]
    return r
kf=lambda a,j:fr(L(a),j)[...,0]
def linv(a):
    r=ONE
    for j in range(1,128): r=lm(r,fr(a,j))
    return r
def solve(cols,t): # F_2 solve: sum x_i cols[i] = t, ints
    bs=[]
    for i,c in enumerate(cols):
        m=1<<i
        for p,q in bs:
            if c^p<c: c^=p; m^=q
        if c: bs.append((c,m)); bs.sort(reverse=True)
    x=0
    for p,q in bs:
        if t^p<t: t^=p; x^=q
    assert t==0; return x
def em(a,b):
    r=0
    for i in range(8): r^=a*(b>>i&1); a=(a<<1)^(0x11b*(a>>7))
    return r
EM=np.array([[em(a,b) for b in range(256)] for a in range(256)],np.uint8)
def ep(a,j):
    for _ in range(j%8): a=EM[a,a]
    return a
xp=[U(1)]
for i in range(7): xp.append(km(xp[-1],0x033ce8beddc8a656)[()])
IM=A([X(A([xp[i] for i in range(8) if v>>i&1]+[0])) for v in range(256)])
pack=lambda b:X(km(IM[np.array(b).reshape(-1,8)],A([1<<j for j in range(8)])),axis=1)
Tr=lambda y,s:X(np.stack([kf(y,i<<s) for i in range(64>>s)]),axis=0)
bt=A([1<<i for i in range(64)]); t3=Tr(km(bt[:,None],bt[None,:8]),3)
DU=A([solve([sum(int(t3[c,i])<<64*i for i in range(8)) for c in range(64)],1<<64*j) for j in range(8)])
INVIM={int(v):i for i,v in enumerate(IM)}
unpack=lambda t:np.array([INVIM[int(v)] for v in Tr(km(A(t)[:,None],DU),3).ravel()],np.uint8)
sq=[int(v) for v in km(bt,bt)^bt]; BE=[1]
for i in range(15): BE.append(solve(sq,BE[-1])&~1)
om=lambda p:X(np.stack([A(BE[i])&(Z0-((A(p)>>U(i))&U(1))) for i in range(16)]),axis=0)
W=BE[8]; assert (int(DU[0]),int(DU[7]),BE[1],W)==(0xffd05360cda3868e,0x5552e0580d53e13a,0x19c9369f278adc02,0x4087b8cbb37a32ec)
LA=np.array([5,0xfe,0x7f,0x5a,0x78,0x59,0xdb,0x6e],np.uint8); a8=np.arange(256,dtype=np.uint8)
LI=X(np.stack([EM[LA[j],ep(a8,j)] for j in range(8)]),axis=0); LIN=np.argsort(LI).astype(np.uint8)
INV=np.array([0]+[int(np.where(EM[a]==1)[0][0]) for a in range(1,256)],np.uint8); assert LIN[INV[0x53]]^0x63==0xed
def eq(c):
    e=ONE[None]
    for x in c: t=lm(e,x); e=np.concatenate([e^t,t])
    return e
IV=[0x6A09E667,0xBB67AE85,0x3C6EF372,0xA54FF53A]; PM=[2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8]; calls=[0]
def H(a,key,blk):
    a=np.atleast_1d(A(a)); key=np.atleast_2d(key); blk=np.atleast_2d(blk); n=max(len(a),len(key),len(blk)); calls[0]+=n
    w=lambda x:list(np.ascontiguousarray(np.broadcast_to(x,(n,x.shape[1]))).view(np.uint32).T); k=w(key); m=w(blk)
    v=[x.copy() for x in k]+[np.full(n,x,np.uint32) for x in IV]+w(a[:,None])+[np.full(n,64,np.uint32),np.full(n,27,np.uint32)]
    def g(a,b,c,d,x,y):
        for z,r,s in((x,16,12),(y,8,7)):
            v[a]=v[a]+v[b]+z; t=v[d]^v[a]; v[d]=t>>r|t<<32-r; v[c]=v[c]+v[d]; t=v[b]^v[c]; v[b]=t>>s|t<<32-s
    for r in range(7):
        for i in range(4): g(i,4+i,8+i,12+i,m[2*i],m[2*i+1])
        for i in range(4): g(i,4+(i+1)%4,8+(i+2)%4,12+(i+3)%4,m[8+2*i],m[9+2*i])
        m=[m[p] for p in PM]
    return np.ascontiguousarray(np.stack([v[i]^v[i+8] for i in range(8)]+[v[i+8]^k[i] for i in range(8)],1)).view(U)
ng,nw,npb=480,496,4; NV=nw+8*npb+8
def u_(b,r,i): return 16*(r-1)+i if b==0 else 224+16*(r-3)+i if r>=3 else 468+i if r==2 and i<4 else 472 if (r,i)==(1,0) else 16*(r-1)+i
sr=lambda i:(i+4*(i%4))%16
def forms():
    def e(i,c=1): f=np.zeros(NV,np.uint8); f[i]=c; return f
    k=lambda c:e(nw+32,c); s=lambda u:e(u)^k(0x63); rk={1:[e(480+i) for i in range(16)],14:[e(nw+i)^s(u_(0,14,sr(i))) for i in range(16)]}
    T=lambda r,i:s(416+4*(r-2)+i)^k(1<<r//2-1 if i==0 and r%2==0 else 0)
    for r in range(3,14,2):
        rk[r]=[]
        for i in range(16): rk[r].append(rk[r-2][i]^(T(r,i) if i<4 else rk[r][i-4]))
    for r in range(14,0,-2): rk[r-2]=[rk[r][i]^(T(r,i) if i<4 else rk[r][i-4]) for i in range(16)]
    x=np.zeros((ng,NV),np.uint8)
    for r in range(2,15):
        for j in range(4): x[416+4*(r-2)+j]=rk[r-1][12+((j+1)%4 if r%2==0 else j)]
    for b in (1,0):
        for r in range(1,15):
            for i in range(16):
                if r==1: f=k(b if i==0 else 0)^rk[0][i]
                else: c=[s(u_(b,r-1,sr(i-i%4+(i+j)%4))) for j in range(4)]; f=EM[2,c[0]]^EM[3,c[1]]^c[2]^c[3]^rk[r-1][i]
                x[u_(b,r,i)]=f
    return x,np.array([e(208+sr(i))^e(400+sr(i))^e(nw+i)^e(nw+16+i) for i in range(16)])
XF,CF=forms(); RID=1; CL=[[(ONE,CF)]]; MU=A([])
def p5(mu,rid=2): # switch the module to instance P5 (rid 2) or P4 (rid 3)
    global ng,nw,npb,NV,XF,CL,RID,MU,ORD
    f5=rid==2; ng,nw=(1536,1600) if f5 else (1088,1136); npb,RID,MU=10,rid,mu.ravel(); NV=nw+8*npb+8; XF=np.zeros((ng,NV),np.uint8); seen={}; nx=[1512 if f5 else 1052]; out=[]; ORD=[]
    def e(i,c=1): f=np.zeros(NV,np.uint8); f[i]=c; return f
    k=lambda c:e(nw+80,c)
    def box(u,f): XF[u]=f; ORD.append(u); return e(u)^k(0x63)
    def ks256(o,kb):
        rk=[[e(o+i) for i in range(16)],[e(o+16+i) for i in range(16)]]
        for r in range(2,15):
            t=[]
            for i in range(16): t.append(rk[r-2][i]^(box(kb+4*(r-2)+i,rk[r-1][12+((i+1)%4 if r%2==0 else i)])^k(1<<r//2-1 if i==0 and r%2==0 else 0) if i<4 else t[i-4]))
            rk.append(t)
        return rk
    def ks128(o,kb):
        rk=[[e(o+i) for i in range(16)]]; rc=1
        for r in range(1,11):
            t=[]
            for i in range(16): t.append(rk[r-1][i]^(box(kb+4*(r-1)+i,rk[r-1][12+(i+1)%4])^k(rc if i==0 else 0) if i<4 else t[i-4]))
            rk.append(t); rc=em(rc,2)
        return rk
    RK=[ks256(ng,1408),ks256(ng+32,1460)] if f5 else [ks256(ng,960),ks128(ng+32,1012)]; nb=5 if f5 else 4
    for b in range(2+nb):
        rk=RK[b>1]; c=[0]*16; R=len(rk)-1
        if b==1: c[0]=1
        if b>1: c[0],c[4],c[8]=(b-2)&1,(b-2)>>1&1,(b-2)>>2&1
        s=[k(c[i])^rk[0][i]^(e(nw+64+i) if b>1 and not f5 else 0) for i in range(16)]
        for r in range(1,R+1):
            t=[]
            for i in range(16):
                if r>=3: t.append(box((192*b if f5 or b<2 else 128+128*b)+16*(r-3)+i,s[i])); continue
                h=s[i].tobytes()
                if b in(0,2): seen[h]=box((1344 if f5 else 896)+16*b+16*(r-1)+i,s[i])
                elif h not in seen: seen[h]=box(nx[0],s[i]); nx[0]+=1
                t.append(seen[h])
            t=[t[sr(i)] for i in range(16)]
            if r<R: t=[EM[2,t[i]]^EM[3,t[i-i%4+(i+1)%4]]^t[i-i%4+(i+2)%4]^t[i-i%4+(i+3)%4] for i in range(16)]
            s=[t[i]^rk[r][i] for i in range(16)]
        out.append(np.array(s))
    assert nx[0]==(1532 if f5 else 1067); CL=[[(ONE,out[2+j]^np.array([e(nw+16*j+i) for i in range(16)]))]+([(ONE,out[j])] if j<2 else [(mu[j-2],out[0]),(mu[j-1],out[1])]) for j in range(nb)]
def wires5(sec,d=None):
    v=np.zeros(NV,np.uint8); v[ng:nw]=sec; v[nw+80]=1
    if d is not None: v[nw+64:nw+80]=unpack(d)
    for u in ORD: v[u]=LIN[INV[X(EM[XF[u],v])]]
    return v[:nw],np.concatenate([X(np.stack([lm(m,pack(X(EM[F,v[None]],axis=1))) for m,F in c])) for c in CL]+([] if d is None else [d]))
def trace(z):
    v=np.zeros(nw,np.uint8); v[480:]=z[16:]; rk=[list(z[:16]),list(z[16:])]; q=[]
    def S(u,x): v[u]=LIN[INV[x]]; return int(v[u])^0x63
    for r in range(2,15):
        o=[]
        for i in range(16): o.append(int(rk[r-2][i])^(S(416+4*(r-2)+i,rk[r-1][12+((i+1)%4 if r%2==0 else i)])^(1<<r//2-1 if i==0 and r%2==0 else 0) if i<4 else o[i-4]))
        rk.append(o)
    for b in (0,1):
        s=[int(rk[0][i])^(b if i==0 else 0) for i in range(16)]
        for r in range(1,15):
            t=[S(u_(b,r,i),s[i]) for i in range(16)]; t=[t[sr(i)] for i in range(16)]
            if r<14: t=[em(2,t[i])^em(3,t[i-i%4+(i+1)%4])^t[i-i%4+(i+2)%4]^t[i-i%4+(i+3)%4] for i in range(16)]
            s=[t[i]^int(rk[r][i]) for i in range(16)]
        q+=s
    return v,np.array(q,np.uint8)
def adj(c,F):
    r=np.zeros((F.shape[1],2),U); i,j=np.nonzero(F); np.bitwise_xor.at(r,j,lk(c[i],IM[F[i,j]])); return r
class Bad(Exception): pass
class S:
  def __init__(s,net,fmt,N,ht,k,l,eta,g1,g,cap,nz,plain=0):
    s.__dict__.update(locals()); s.ka=k.bit_length()-1; s.hb=(N-1).bit_length(); s.d=k+l-1; s.G=4<<nz; s.T=-(-ng//s.G); s.n=nz+(s.T-1).bit_length(); s.gt=(s.n-1).bit_length()
    s.np_=s.T+9+2*nz; s.kr=-(-nw//(8*k)); hz=(s.kr*k-nw//8)//2; s.lr=max(2,-(-(s.np_-hz+2)//k)); s.rows=2*s.lr+2+s.kr; s.nr=s.rows+2+eta
    c=[((2*i,j),(2*i+1,j)) for i in range(s.lr) for j in range(k) if j or i>1]; wc=lambda w:(2*s.lr+2+w//k,w%k); s.wc=[wc(w) for w in range(nw//8)]
    s.pc=(c+[(wc(w),wc(w+1)) for w in range(nw//8,s.kr*k-1,2)])[:s.np_]+[((2*s.lr,j),(2*s.lr+1,j)) for j in range(k)]
    s.gid=H(s.ad(0),net,A([1,RID,N+(k<<16)+(l<<32)+(eta<<48),g1+(g<<16)+(cap<<32)+(nz<<48),ht,plain,0,0]))[0,:4]
    s.len=32+8*eta*(s.d+1)+16*(s.np_+1+2*s.ka+s.d)+(16 if plain else 3*(g1>0)+7+nz+s.ka)+8*s.rows*l+32*cap
  def ad(s,t,e=0,i=0,f=0): return A((14<<54)+(t<<48)+(e<<40)+(i<<32)+((s.fmt if t!=1 else 0)<<24))+A(f)
  def ch(s,t,e,f,st,w):
    w=np.atleast_2d(w); w=np.pad(w,((0,0),(0,-w.shape[1]%8)))
    for i in range(w.shape[1]//8): st=H(s.ad(t,e,i,f),st,w[:,8*i:8*i+8])[:,:4]
    return st
  def gen(s,seed,idx):
    b=np.concatenate([s.net,A([1,idx,0,0])]); z=H(s.ad(1),seed,b)[0,:4]; v,q=trace(z.view(np.uint8)); return z,H(s.ad(1,0,1),seed,b)[0,:4],v,pack(q)
  def ev(s,P,p=None): # rows (..,d+1) at all points, or at the list p
    lg=(P.shape[1]-1).bit_length(); P=np.pad(P,((0,0),(0,(1<<lg)-P.shape[1])))[None]
    for b in range(lg-1,-1,-1):
        if p is None: q=np.arange(-(-s.N>>b)); P=P[q>>1 if b<lg-1 else q*0]
        else: q=A(p)>>U(b)
        P=P[:,:,:1<<b]^km(P[:,:,1<<b:],om(q)[:,None,None])
    return P[:,:,0]
  def io(s,x,n):
    if s.w: s.o+=x; return x
    s.p+=n; return s.sig[s.p-n:s.p]
  def JJ(s,c):
    h=s.ht if s.plain else s.hb; f=64//h; return [(int(c[i//f])>>h*(i%f)&(1<<h)-1)+(i<<h if s.plain else 0) for i in range(s.l)]
  def sib(s,J): return [(v,p^1) for v in range(s.ht) for p in sorted({j>>v for j in J},key=lambda p:p^1) if p^1 not in {j>>v for j in J}]+[(s.ht,p) for p in range(s.N>>s.ht) if p not in {j>>s.ht for j in J}]
  def rd(s,M,n,nb,gb,nc,test=None):
    if s.plain: nb=gb=0; test=None
    if s.e: M=np.frombuffer(s.io(M.tobytes() if s.w else 0,8*n),U)
    M=M.ravel(); w=np.pad(M,(0,8-n%8)); st=s.ch(8,s.e,0,s.st,w[:-8]) if n>=8 else s.st; x0=0 if s.w else int.from_bytes(s.io(0,nb),'little')
    while 1:
        xs=np.arange(x0,min(x0+(min(4<<gb,4096) if s.w else 1),256**nb),dtype=U)
        if not len(xs): raise Bad
        b=np.repeat(w[None,-8:],len(xs),0); b[:,n%8]=xs; o=H(s.ad(9,s.e),st,b)
        for i in np.where(o[:,3]&U((1<<gb)-1)==0)[0]:
            c=o[i,[0,1,4,5,6,7]]
            if nc>6: c=np.concatenate([c,H(s.ad(9,s.e,0,np.arange(1,(nc+1)//8+1)),st,b[i]).ravel()])
            if test is None or test(c):
                if s.w: s.o+=int(xs[i]).to_bytes(nb,'little')
                s.st=o[i,:4]; s.e+=1; return M,c[:nc]
        if not s.w: raise Bad
        x0+=len(xs)
  def run(s,pub,m,root,P=None,v=None):
    k,l,d,T,nz,n,rows,w=s.k,s.l,s.d,s.T,s.nz,s.n,s.rows,s.w; s.st=root; s.e=0; l2=lambda t:(t[0].reshape(-1,2),t[1].reshape(-1,2)); M=None
    Ga=s.rd(np.concatenate([s.gid,pub,MU,m]),8+npb+len(MU),3*(s.g1>0),s.g1,rows+s.eta+1)[1]
    GM=np.stack([Ga[e:e+rows+2] for e in range(s.eta)])
    if w: M=P[rows+2:]^X(km(GM[:,:,None],P[None,:rows+2]),axis=1)
    if w: pad=A([[P[a[0],l+a[1]],P[b[0],l+b[1]]] for a,b in s.pc]); M0=P[rows:rows+2].T; ze=pad[T+6:]
    R,tau=s.rd(M,s.eta*(d+1),2,s.gt,2*n); tau=tau.reshape(-1,2); vq=np.concatenate([v if w else np.zeros(nw,np.uint8),unpack(pub),[1]+[0]*7]).astype(np.uint8); o4=om(np.arange(4))
    if w:
        x=X(EM[XF,vq[None]],axis=1); y=LI[v[:ng]]; z=lambda a:np.pad(a,(0,(4<<n)-ng)).reshape(-1,4); a,b,c=z(IM[x]),z(IM[ep(y,7)]^km(W,IM[ep(y,1)])),z(IM[ep(x,7)]^km(W,IM[y]))
        co=lambda f:(X(km(f,km(o4,o4)),axis=1),X(km(f,o4),axis=1),X(f,axis=1)); (a1,a2,a3),(b1,b2,b3)=co(a),co(b); E=eq(tau)
        M=np.stack([X(lk(E,t)) for t in (km(a3,b1)^km(a2,b2)^km(a1,b3),km(a3,b2)^km(a2,b3),km(a3,b3))])^ze[:3]
    ms,r=l2(s.rd(M,6,2,3,2)); r=r[0]; r2=fr(r,1); pw=[fr(r,2)^r]; pw+=[lm(pw[0],r),lm(pw[0],r2)]; ms=list(ms); Lh=lm(r2,r)^lk(r2,o4)^lk(r,km(o4,o4)); Lh[0]^=ONE; cs=[]
    if w: a,b,c=[X(lk(Lh[None],f),axis=1) for f in (a,b,c)]
    for i in range(nz):
        if w: E=eq(tau[i+1:]); da,db,dc=[f[::2]^f[1::2] for f in (a,b,c)]; M=np.stack([X(lm(E,lm(a[::2],db)^lm(da,b[::2])^dc)),X(lm(E,lm(da,db)))])^ze[3+2*i:5+2*i]
        mm,ci=l2(s.rd(M,4,1,1,2)); ms+=list(mm); ci=ci[0]; cs.append(ci); pw+=[tau[i]^ci,tau[i]^fr(ci,1)]
        if w: a,b,c=a[::2]^lm(ci,da),b[::2]^lm(ci,db),c[::2]^lm(ci,dc)
    if w: M=X(lm(pad[:T],b[:T]))^X(np.stack([fr(pad[T+j],1<<j) for j in range(6)]))^X(lk(pad[-k:],om(np.arange(k))))^X(M0[l:])
    cp,chi=s.rd(M,2,0,0,2); pw=np.stack(pw); Y=cp^lm(chi,X(lm(pw,np.stack(ms)))); ce=lm(chi,eq(tau[nz:])[:T]); lam=np.tile(lm(eq(cs)[:,None],Lh[None]).reshape(-1,2),(T,1))[:ng]; tt=np.arange(ng)//s.G; de=[]
    epv=lm(ce,a[:T])^pad[:T] if w else np.frombuffer(s.sig[s.p:s.p+16*T],U).reshape(-1,2); i8=np.arange(8)
    nn=lm(lam[:,None],(lk(epv[:,None],IM[ep(LA[(i8+1)%8],7)]^km(W,IM[ep(LA[(i8-1)%8],1)]))^lk(ce[:,None],km(W,IM[LA])))[tt]); mx=lm(lam,ce[tt])
    for j in range(3):
        b=1<<j; I=np.arange(b,8,2*b); rn,rm=fr(nn[:,I],-b),fr(mx,-b)
        if w: M=pad[T+j]^X(lk(rn,np.stack([IM[ep(v[:ng],i-b)] for i in I],1)).reshape(-1,2))^X(lk(rm,IM[ep(x,8-2*b)])); M=M if j else np.concatenate([epv,M[None]])
        o,c=l2(s.rd(M,2 if j else 2*T+2,0,0,2 if j<2 else 2*T+2+2*len(CL))); o=o[-1]; de.append(c[0]); Y=Y^fr(o,b)^lm(c[0],o); nn[:,I-b]^=lm(c[0],rn); mx=lm(c[0],rm)
    th=c[1:T+1]; Y=Y^X(lm(th,epv)); ga=adj(lm(lm(th,ce)[tt],lam)^mx,XF)^X(np.stack([adj(lm(lm(c[T+1+i],mu),B[[j%8+64*(j//8) for j in range(16)]]),F) for i,cl in enumerate(CL) for mu,F in cl])); ga[:ng]^=nn[:,0]; t=pack(vq)
    for j in (3,4,5):
        b=1<<j; rg=fr(ga,-b)
        if w: M=pad[T+j]^X(lk(rg,Tr(km(t[:,None],DU),j+1).ravel()))
        o,c=s.rd(M,2,0,0,2); de.append(c); Y=Y^fr(o,b)^lm(c,o); ga^=lm(c,rg)
    aw=X(lk(ga.reshape(-1,8,2),DU),axis=1); pr=-(-(npb+1)//k); a=np.zeros((rows+1+pr,k,2),U); tb=np.zeros_like(a); a[rows]=ONE
    a[rows+1:].reshape(-1,2)[:npb+1]=aw[nw//8:]; tb[rows+1:].reshape(-1,2)[:npb+1,0]=t[nw//8:]
    for c,x in zip(s.wc,aw): a[c]=x
    xs=np.concatenate([th,np.stack(de),lm(chi,pw),L(om(np.arange(k)))])
    for (c0,c1),x,xz in zip(s.pc,xs,lm(xs,A([0,1]))): a[c0]=x; a[c1]=xz
    if w: tb[:rows,:,0]=P[:rows,l:]; tb[rows]=M0[l:]; assert (X(lm(a,tb).reshape(-1,2))==Y).all()
    rho=[]
    for j in range(s.ka):
        da,dt=a[:,::2]^a[:,1::2],tb[:,::2]^tb[:,1::2]
        if w: M=np.stack([X(lm(a[:,::2],tb[:,::2]).reshape(-1,2)),X(lm(da,dt).reshape(-1,2))])
        g,c=l2(s.rd(M,4,1,1,2,lambda c:c[:2].any())); c=c[0]; rho.append(c); Y=g[0]^lm(c,Y^g[1])^lm(fr(c,1),g[1]); a=a[:,::2]^lm(c,da); tb=tb[:,::2]^lm(c,dt)
    a=a[:,0]; Y=Y^X(lm(a[rows+1:],tb[rows+1:,0])); nv=d+s.plain
    if w: M=(M0^X(lk(a[:rows,None],P[:rows])))[:nv]
    def tj(c): J=s.JJ(c); return max(J)<s.N and len(set(J))==l and len(s.sib(J))<=s.cap
    V,c=s.rd(M,2*nv,3,s.g,-(-l//(64//(s.ht if s.plain else s.hb))),tj); return R.reshape(s.eta,-1),GM,V.reshape(-1,2),a[:rows],Y,eq(rho),s.JJ(c)
  def sign(s,seed,idx,bid,m,req,noise,keys=None):
    z,zp,v,pub=keys or s.gen(seed,idx); hs=np.concatenate([pub,MU]); sid=s.ch(2,0,0,s.gid,np.concatenate([hs,m]))[0]; kc=s.ch(3,0,0,zp,np.concatenate([bid,s.gid,hs,m,req,noise,z]))[0]; s.dbg=(sid,kc)
    P=np.stack([H(s.ad(4,r,0,np.arange(s.d//8+1)),zp,np.concatenate([kc,sid])).ravel()[:s.d+1] for r in range(s.nr)])
    for (r,j),t in zip(s.wc,pack(v)): P[r,s.l+j]=t
    C=s.ev(P); tr=[s.ch(5,0,np.arange(s.N),sid,C)]
    for h in range(1,s.ht+1): tr.append(H(s.ad(6,h,0,np.arange(s.N>>h)),sid,tr[-1].reshape(-1,8))[:,:4])
    root=s.ch(7,0,0,sid,tr[-1].ravel())[0]; s.w=1; s.o=root.tobytes(); J=s.run(pub,m,root,P,v)[-1]
    s.o+=C[J,:s.rows].tobytes()+b''.join(tr[h][p].tobytes() for h,p in s.sib(J)); return pub,s.o+bytes(s.len-len(s.o))
  def verify(s,pub,m,sig):
    if len(sig)!=s.len: return False
    s.w=0; s.sig=sig; s.p=0; sid=s.ch(2,0,0,s.gid,np.concatenate([pub,MU,m]))[0]; root=np.frombuffer(s.io(0,32),U)
    try: R,GM,V,a,Y,e,J=s.run(pub,m,root)
    except Bad: return False
    if s.plain:
        if (X(lm(e,V[s.l:]))!=Y).any(): return False
    else: V=np.concatenate([V,lm(Y^X(lm(e[:-1],V[s.l:])),linv(e[-1]))[None]])
    C=np.frombuffer(s.io(0,8*s.rows*s.l),U).reshape(s.l,-1); C=np.concatenate([C,s.ev(V.T,J)^X(lk(a[None],C),axis=1)],1); C=np.concatenate([C,s.ev(R,J)^X(km(GM[None],C[:,None]),axis=2)],1)
    nd={(0,p):x for p,x in zip(J,s.ch(5,0,A(J),sid,C))}
    for q in s.sib(J): nd[q]=np.frombuffer(s.io(0,32),U)
    for h in range(1,s.ht+1):
        q=sorted({j>>h for j in J}); nd.update({(h,p):x[:4] for p,x in zip(q,H(s.ad(6,h,0,A(q)),sid,np.stack([np.concatenate([nd[h-1,2*p],nd[h-1,2*p+1]]) for p in q])))})
    return bool((s.ch(7,0,0,sid,np.concatenate([nd[s.ht,p] for p in range(s.N>>s.ht)]))[0]==root).all() and not any(sig[s.p:]))
if __name__=='__main__':
    w=lambda i:A([i,i+1,i+2,i+3])
    for a in ((2,1024,6,8,20,5,0,9,98,5),(1,3328,7,8,15,5,10,6,107,5)):
        s=S(w(1),*a); pub,sg=s.sign(w(9),0,w(20),w(30),w(40),w(50)); calls[0]=0; ok=s.verify(pub,w(30),sg); c=calls[0]; b=bytearray(sg); b[1500]^=4
        print('own key, format',a[0],len(sg),'bytes verify',ok,'calls',c,'other message',s.verify(pub,w(31),sg),'flipped bit',s.verify(pub,w(30),bytes(b)))
    import glob,os; w=lambda h:np.frombuffer(bytes.fromhex(h),U)
    fns=glob.glob(glob.escape(sys.argv[1])+'/vec*.json') or sys.exit('no vectors in '+sys.argv[1])
    for fn in sorted(fns,key=lambda f:('-p4' in f or '-p5' in f,f)):
        if 'outer' in fn: continue
        vs=json.load(open(fn))
        for n,v in enumerate(vs if isinstance(vs,list) else [vs]):
            par=v.get('par') or [v[k] for k in 'fmt N ht k l eta g1 g cap nz'.split()]; Ks=None
            if v['rel']>1: p5(w(v['mu']).reshape(-1,2),v['rel']); Ks=(w(v['sec']),w(v['zc']),*wires5(w(v['sec']).view(np.uint8),w(v['pub'])[8:] if v['rel']==3 else None))
            elif 'seed' not in v: wv,q=trace(w(v['sec']).view(np.uint8)); Ks=(w(v['sec']),w(v['zc']),wv,pack(q))
            s=S(w(v['net']),*par); pub,sg=s.sign(w(v['seed']) if 'seed' in v else 0,v.get('index',0),w(v['bid']),w(v['m']),w(v['req']),w(v['noise']),Ks); ref=bytes.fromhex(v['sig']); b=bytearray(ref); b[1500]^=1
            print(os.path.basename(fn),'vector',n,'format',par[0],len(sg),'bytes equal',sg==ref,'verify ref',s.verify(pub,w(v['m']),ref),'flip rejected',not s.verify(pub,w(v['m']),bytes(b)),flush=True)
