# approval.py file.jsonl [prove] : Derive, Unpack, Check on a body and the prover, with every weight computed from its definition
import numpy as np,hashlib,struct,json,sys
from Crypto.Hash import TurboSHAKE256
U=np.uint16
def em(a,b):
    r=0
    while b:
        if b&1:r^=a
        a<<=1;b>>=1
        if a&256:a^=0x11b
    return r
EM=[[em(a,b) for b in range(256)] for a in range(256)]
def bm0(a,b):
    a0,a1,b0,b1=a&255,a>>8,b&255,b>>8;h=EM[a1][b1]
    return (EM[a0][b0]^h)|(EM[a0][b1]^EM[a1][b0]^EM[0x21][h])<<8
for g in range(256,999):
    e=[1]
    while 1:
        x=bm0(e[-1],g)
        if x==1:break
        e.append(x)
    if len(e)==65535:break
EX=np.zeros(4*65535+1,U);EX[:65535]=e;EX[65535:131070]=e;LG=np.zeros(65536,np.int64);LG[np.array(e)]=np.arange(65535);LG[0]=131070
def bm(a,b):return EX[LG[a]+LG[b]]
def bi(a):
    a=np.asarray(a);assert (a!=0).all();return EX[(65535-LG[a])%65535]
def bp(a,n):
    a=np.asarray(a);return np.where(a==0,0,EX[(LG[a]*n)%65535]).astype(U)
def bprod(a,ax):assert (a!=0).all();return EX[LG[a].sum(ax)%65535]
X=lambda a,ax=0:np.bitwise_xor.reduce(a,ax)
Y1=256
def my(c):
    n=c.shape[-1]
    if n==1:return bm(c,Y1)
    h=n//2;return np.concatenate([c[...,h:],c[...,:h]^my(c[...,h:])],-1)
def lm(a,b):
    n=a.shape[-1]
    if n==1:return bm(a,b)
    h=n//2;a0,a1,b0,b1=a[...,:h],a[...,h:],b[...,:h],b[...,h:];p=lm(a0,b0);q=lm(a1,b1);r=lm(a0^a1,b0^b1)
    return np.concatenate([p^q,r^p^q^my(q)],-1)
def li(a):
    n=a.shape[-1]
    if n==1:return bi(a)
    h=n//2;a0,a1=a[...,:h],a[...,h:];t=a0^my(a1);d=li(lm(a0,t)^lm(a1,a1));return np.concatenate([lm(t,d),lm(a1,d)],-1)
sc=lambda s,a:bm(np.asarray(s)[...,None],a)
def emb(s):
    s=np.asarray(s,U);o=np.zeros(s.shape+(8,),U);o[...,0]=s;return o
TB=np.zeros((16,256,16),np.uint8)
for b in range(16):TB[b,:,b]=np.arange(256)
t=TB.view(U).reshape(16,256,8).copy();PH=[]
for j in range(128):PH.append(t);t=lm(t,t)
assert (t==PH[0]).all()
def ph(a,j):
    a=np.ascontiguousarray(a);T=PH[j%128];v=a.view(np.uint8);o=T[0][v[...,0]].copy()
    for b in range(1,16):o^=T[b][v[...,b]]
    return o
def lprod(a):
    while len(a)>1:
        h=len(a)//2;a=np.concatenate([lm(a[:h],a[h:2*h]),a[2*h:]])
    return a[0]
al=np.arange(65536).astype(U);sq=bm(al,al)^al;be=[1]
for i in range(1,16):be.append(int(np.nonzero(sq==be[-1])[0][0]))
def om(p):
    p=np.asarray(p);o=np.zeros(p.shape,U)
    for i in range(16):o^=np.where(p>>i&1,be[i],0).astype(U)
    return o
def Nb(z,n):
    W=[np.asarray(z,U)]
    for i in range(7):W.append(bm(W[-1],W[-1])^W[-1])
    o=[np.ones_like(W[0])]
    for i in range(1,n):h=i.bit_length()-1;o.append(bm(o[i-(1<<h)],W[h]))
    return np.stack(o,-1)
def NL(r,n):
    W=[r]
    for i in range(7):W.append(lm(W[-1],W[-1])^W[-1])
    o=[emb(1)]
    for i in range(1,n):h=i.bit_length()-1;o.append(lm(o[i-(1<<h)],W[h]))
    return np.stack(o),W
def minv(M):
    n=len(M);A=np.concatenate([M,np.eye(n,dtype=U)],1)
    for c in range(n):
        p=c+int(np.nonzero(A[c:,c])[0][0]);A[[c,p]]=A[[p,c]];A[c]=bm(A[c],bi(A[c,c]));f=A[:,c].copy();f[c]=0;A^=bm(f[:,None],A[c][None])
    return A[:,n:]
def mm(A,B):
    o=0
    for i in range(A.shape[1]):o=o^bm(A[:,i].reshape((-1,)+(1,)*(B.ndim-1)),B[i][None])
    return o
I16=minv(Nb(om(np.arange(16)),16));I64=minv(Nb(om(np.arange(64)),64))
c=int(bi(0x21));einv=[0]+[next(b for b in range(256) if EM[a][b]==1) for a in range(1,256)]
rot=lambda x,k:(x<<k|x>>8-k)&255;Lin=lambda x:x^rot(x,1)^rot(x,2)^rot(x,3)^rot(x,4);LI=[0]*256
for x in range(256):LI[Lin(x)]=x
bs=np.array([1<<i for i in range(8)],U);la=mm(minv(np.stack([bp(bs,1<<j) for j in range(8)],1)),np.array([LI[x] for x in bs],U))
for v in(3,200):assert X(bm(la,np.array([bp(v,1<<j) for j in range(8)])))==LI[v]
AL=np.array([bm(bp(c,1<<j%8),bp(la[(j+1)%8],128)^bm(Y1,bp(la[(j-1)%8],2))) for j in range(16)],U);GA=np.array([bm(bp(c,1<<j%8),bm(Y1,la[j%8])) for j in range(16)],U)
CALLS=[0]
def h(t,w,d,n=64):
    d=d+bytes((128-len(d))%136)+(w+(t<<51)).to_bytes(7,'little');CALLS[0]+=(len(d)+1)//136+(n-1)//136;return TurboSHAKE256.new(data=d,domain=0x1f).read(n)
RT,MS,TP=[x<<40 for x in(5,6,8)]
def G(role,d,a=1):
    cc=(b'pq logged G '+role).ljust(40);k=max(len(d)-1,0)//80;r=len(d)-80*k;P=[d[:r]]+[d[r+80*i:r+80*i+80] for i in range(k)];cl=lambda f,l,j,cc,p:hashlib.blake2b((bytes([a,f+2*l,r*f,0])+struct.pack('<I',j)+cc+p).ljust(128,b'\0')).digest()
    for j in range(k):cc=cl(int(j==0),0,j,cc,P[j])[:40]
    return lambda j:cl(int(k==0),1,j,cc,P[k])
st=lambda g,a,n:b''.join(g(j) for j in range(a//64,(a+n+63)//64))[a%64:a%64+n]
# the relation: AES-256, three blocks under z and seven under k
n,nw=2112,2176;E8=np.array(EM,np.uint8)
def rel():
    F={};seen={};cnt=[1920]
    def w(i):a=np.zeros(nw+2,np.uint8);a[i]=1;return a
    def k(x):a=np.zeros(nw+2,np.uint8);a[nw+1]=x;return a
    def box(f,u=None):
        if u is None:
            key=f.tobytes()
            if key not in seen:seen[key]=cnt[0] if cnt[0]<n else 571;assert cnt[0]<=n;cnt[0]+=1
            u=seen[key]
        F[u]=f;return w(u)^k(0x63)
    def ks(o):
        W=[[w(o+4*i+b) for b in range(4)] for i in range(8)];rc=1
        for i in range(8,60):
            t=W[i-1]
            if i%8==0:t=[box(x) for x in t[1:]+t[:1]];t[0]=t[0]^k(rc);rc=em(rc,2)
            elif i%8==4:t=[box(x) for x in t]
            W.append([a^b for a,b in zip(W[i-8],t)])
        return [x for y in W for x in y]
    K=[ks(n),ks(n+32)];O=[]
    for q in range(10):
        R=K[q>2];j=q if q<3 else q-3;s=[R[i]^k((j>>i//4&1) if i in(0,4,8) else 0) for i in range(16)]
        for r in range(1,15):
            s=[None if (q,r,i)==(2,14,11) else box(s[i],192*q+16*(r-3)+i if r>2 else None) for i in range(16)];s=[s[(i+4*(i%4))%16] for i in range(16)]
            if r<14:s=[E8[2][s[i]]^E8[3][s[i&12|i+1&3]]^s[i&12|i+2&3]^s[i&12|i+3&3] for i in range(16)]
            s=[k(0) if s[i] is None else s[i]^R[16*r+i] for i in range(16)]
        O.append(np.stack(s))
    assert cnt[0]==n+1 and len(F)==n;return np.stack([F[u] for u in range(n)]),np.stack(O)
FX,FO=rel()
def sp(M):i,j=np.nonzero(M);return i,j,M[i,j].astype(U)
SX=sp(FX);SO=sp(FO.reshape(160,-1))
def adj(S,wt):
    o=np.zeros((nw+2,8),U);np.bitwise_xor.at(o,S[1],sc(S[2],wt[S[0]]));return o
def fw(S,vt,m):
    o=np.zeros(m,U);np.bitwise_xor.at(o,S[0],bm(S[2],vt[S[1]]));return o
P4,m_,q_,s_=4,528,551,3;OU=om(np.arange(n));XI=om(4096+np.arange(q_));jt=lambda t:8*(t%2) if t<8 else t-8;pad=lambda t:1088+24*(t-(t>8))
def dz(p):M=p[:,None]^p[None];np.fill_diagonal(M,1);return bprod(M,1)
ZD=np.concatenate([dz(OU[528*p:528*p+528]) for p in range(4)]);TD=dz(XI);pu=np.arange(n)//528
assert all(ZD[u]==bprod(om(np.array([b^u//16 for b in range(33*(u//528),33*(u//528)+33) if b!=u//16])),0) for u in range(0,n,7))
L=lambda b:np.frombuffer(b,U).reshape(-1,8).copy()
y4=np.zeros(8,U);y4[4]=bi(Y1);Tr=lambda a:X(np.stack([ph(a,16*i) for i in range(8)]));assert (Tr(y4)==emb(1)).all()
def cop(J):
    op={(hh,j>>hh) for j in J for hh in range(6)};C=[(hh,y) for hh in range(6) for y in range(1024>>hh) if (hh,y) not in op and (hh==5 or (hh+1,y>>1) in op)];return sorted(C,key=lambda x:x[1]<<x[0])
def tyf(pid,hm,cap,bd):return st(G(b'ty s',struct.pack('<11I',71,32,5,29,4,23,3,60,4,cap,bd)+pid[:32]+hm+pid[32:]),0,32)
class D:
    def __init__(s,ty,m,g,hm,cap,bd):s.ty,s.m,s.g,s.mu,s.cap,s.bd,s.lk,s.d=ty,m,g,L(hm),cap,bd,bytes(32),[]
    def q(s,d):
        s.d.append(d);i=len(s.d);g=G(b'q a',s.ty+s.m+s.lk+struct.pack('<3I',i,s.g,0)+bytes(20)+b''.join(x.ljust(64,b'\0') for x in s.d[:-1])+d,4);s.lk=g(0)[32:];return g
    def r1(s,d):
        g=s.q(d);s.Ga=np.frombuffer(st(g,64,350),U);r=L(st(g,414,48));s.r=np.stack([r[i]^sc((int(Tr(r[i])[0])^i+1)&3,y4) for i in range(3)])
        s.K=sc(bi(ZD)[None],li(s.r[:,None]^emb(OU)[None]));s.Z=np.stack([[lprod(s.r[i]^emb(OU[528*p:528*p+528])) for p in range(4)] for i in range(3)])
        s.T=np.stack([lprod(s.r[i]^emb(XI)) for i in range(3)]);s.U=lm(s.T[:,None],sc(bi(TD)[None],li(s.r[:,None]^emb(XI)[None])));s.N=np.stack([NL(s.r[i],24)[0] for i in range(3)])
        o=[s.T]
        for i in range(6):o.append(lm(o[-1],s.r))
        s.rho=np.stack(o,1);s.zk=lm(s.Z[:,pu],s.K)
        W4=NL(s.r[0],2)[1][4];assert (lprod(W4^emb(om(np.arange(33,66))))==s.Z[0,1]).all()
        tau=TB[np.arange(16),1].view(U).reshape(16,8);cw=np.zeros((3,10,8),U)
        for i in range(7):
            cw[:,3+i]^=s.rho[:,i]
            for j in range(3):cw[:,j]^=lm(s.rho[:,i],s.mu[i+j])
        s.cw=sc(c,lm(cw[:,:,None],tau[None,None])).reshape(3,160,8)
    def co(s,i,t,g):
        # coefficients of part (i,t) on v~, x~, f~, pads, Q after phi^-j; g = None: the share free of g
        j=jt(t);o={}
        if t<8:k=sc(c,s.K[i]);k[pu!=t//2]=0;o['x']=k
        else:
            o['v']=sc(GA[j],s.K[i])
            if g is not None:o['v']=o['v']^lm(ph(g[:,i,j],j)[pu],sc(AL[j],s.zk[i]))
            if j%8==7:o['x']=sc(bp(c,128),s.K[i])
            if j%8==0:o['f']=s.cw[i]
            if j==0:o['Q']=s.U[i]
        if t!=8:o['a']=s.N[i]
        return {k:ph(v,-j) for k,v in o.items()}
    def r2(s,d):
        z=L(st(s.q(d),64,58*16));s.th,s.ep,s.ze,s.z1,s.z2=z[:3],z[3:27],z[27:39].reshape(4,3,8),z[39:55],z[55:];s.de=np.stack([[lm(s.ep[t],ph(s.th[i],-jt(t))) for t in range(24)] for i in range(3)])
    def wts(s,g):
        wv,wx,wf,w=np.zeros((nw+2,8),U),np.zeros((n,8),U),np.zeros((160,8),U),np.zeros((2192,8),U)
        for i in range(3):
            for t in range(24):
                for k,v in s.co(i,t,g).items():
                    v=lm(v,s.de[i,t][None])
                    if k=='v':wv[:n]^=v
                    if k=='x':wx^=v
                    if k=='f':wf^=v
                    if k=='Q':w[1640:2191]^=v
                    if k=='a':w[pad(t):pad(t)+24]^=v
        wv^=adj(SX,wx)^adj(SO,wf);w[:1088]=sc(Y1^0x21,wv[0:nw:2])^wv[1:nw:2];return w.reshape(137,16,8),sc(Y1,wv[nw+1])
    def r3(s,d):
        g=s.q(d);s.la=L(st(g,64,29*16));s.J,s.draws=list(range(29)),s.bd+1
        for t in range(1,s.bd+1):
            x=int.from_bytes(g(8+t),'little');J=list(dict.fromkeys(x>>10*i&1023 for i in range(51)))[:29]
            if len(J)==29 and len(cop(J))<=s.cap:s.J,s.draws=sorted(J),t;break
        s.C=cop(s.J);s.z=om(np.array(s.J)+32);s.Nz=Nb(s.z,61);s.Lz=mm(s.Nz[:,:16],I16)
    def tail(s,pt):return np.stack([[[ph(pt[i,2*p]^ph(pt[i,2*p+1],8),-j) for j in range(16)] for i in range(3)] for p in range(4)])
    def wz(s,w,P):return X(bm(mm(s.Lz,w.transpose(1,0,2)),P[:,:len(w),None]),1)
def derive(ty,m,g,hm,cap,bd,stub):
    s=D(ty,m,g,hm,cap,bd);s.r1(stub[:60]);s.r2(stub[60:120]);s.r3(stub[120:]);return s
def chain(s,B):
    c1=h(30,(s.g<<36)+(1<<32),B['key']+s.m+h(31,RT,B['rk']+b''.join(B['subroots'])));c2=h(30,2<<32,c1+h(31,MS+2,s.m+B['m2']));c3=h(30,3<<32,c2+h(31,MS+3,s.m+B['m3']));return c1[:60]+c2[:60]+c3[:60]
def unpack(s,w):
    if len(w)!=13616+64*s.cap or any(w[13616+64*len(s.C):]):return None
    rk=L(w[32:144]);R=np.frombuffer(w[144:2214],U).reshape(45,23);pt=np.insert(L(w[2214:3318]).reshape(3,23,8),8,0,1);g=s.tail(pt)
    for i in range(3):pt[i,8]=X(np.stack([ph(pt[i,8+j],j) for j in range(1,16)]))^X(lm(s.rho[i],rk))
    wt,c0=s.wts(g);V=np.insert(L(w[3318:4278]),15,c0^X(lm(s.de,pt).reshape(-1,8)),0);P=np.zeros((29,176),U);sa=[]
    for i in range(29):o=4278+322*i;sa.append(w[o:o+32]);P[i,:145]=np.frombuffer(w[o+32:o+322],U)
    P[:,145:153]=mm(s.Nz,V)^sc(s.Nz[:,16],P[:,137:145])^s.wz(wt,P);P[:,153:]=mm(s.Nz[:,:45],R)^np.stack([X(bm(s.Ga[e:e+153][None],P[:,:153]),1) for e in range(23)],1)
    lf=[sa[i]+P[i].tobytes() for i in range(29)];H={x:w[13616+64*i:13680+64*i] for i,x in enumerate(s.C)}
    for i,j in enumerate(s.J):H[0,j]=h(28,0,lf[i])
    for a in range(1,6):
        for y in {j>>a for j in s.J}:H[a,y]=h(29,a,H[a-1,2*y]+H[a-1,2*y+1])
    return dict(key=w[:32],rk=w[32:144],subroots=[H[5,y] for y in range(32)],m2=R.tobytes()+bytes(10)+pt.tobytes()+g.tobytes(),m3=V.tobytes(),lf=lf,nd=[[H[a,j>>a&~1]+H[a,j>>a|1] for a in range(5)] for j in s.J])
def check(s,B,stub):
    f=[];CALLS[0]=0
    if chain(s,B)!=stub:f.append('digest')
    if any(B['m2'][2070:2080]):f.append('fixed')
    for i,j in enumerate(s.J):
        x=h(28,0,B['lf'][i])
        for a in range(5):
            o=64*(j>>a&1)
            if B['nd'][i][a][o:o+64]!=x:f.append('link')
            x=h(29,a+1,B['nd'][i][a])
        if x!=B['subroots'][j>>5]:f.append('link')
    s.calls=CALLS[0];rk=L(B['rk']);R=np.frombuffer(B['m2'][:2070],U).reshape(45,23);pt=L(B['m2'][2080:3232]).reshape(3,24,8);g=L(B['m2'][3232:]).reshape(4,3,16,8);V=L(B['m3']);P=np.stack([np.frombuffer(x[32:],U) for x in B['lf']])
    br=np.stack([g[:,:,0]^(ph(g[:,:,j],j) if j else (pt[:,0:8:2]^ph(pt[:,1:8:2],8)).transpose(1,0,2)) for j in range(16)],2);vb=X(np.stack([ph(pt[:,8+j],j) for j in range(16)]))^X(lm(s.rho,rk[None]),1)
    if (X(lm(lm(s.ze[:,:,None],s.z1[None,None]),br).reshape(-1,8))^X(lm(s.z2,vb))).any():f.append('T1')
    if not hasattr(s,'w0'):
        s.w0,s.c0=s.wts(None);s.wg={}
        for i in range(3):
            for j in range(16):
                v=lm(ph(sc(AL[j],s.zk[i]),-j),s.de[i,8+j][None]);v=sc(Y1^0x21,v[0::2])^v[1::2]
                for p in range(4):
                    w=np.zeros((1072,8),U);w[264*p:264*p+264]=v[264*p:264*p+264];r0=264*p//16;w=w.reshape(67,16,8);assert not w[:r0].any() and not w[r0+17:].any();s.wg[p,i,j]=X(bm(s.Lz[:,None,:,None],w[None,r0:r0+17]),2)
    if (V[15]^s.c0^X(lm(s.de,pt).reshape(-1,8))).any():f.append('T3')
    if (P[:,153:]^mm(s.Nz[:,:45],R)^np.stack([X(bm(s.Ga[e:e+153][None],P[:,:153]),1) for e in range(23)],1)).any():f.append('fit R')
    t=X(lm(s.la,mm(s.Nz,V)^P[:,145:153]^sc(s.Nz[:,16],P[:,137:145])^s.wz(s.w0,P)))
    for (p,i,j),w in s.wg.items():r0=264*p//16;t=t^lm(g[p,i,j],X(lm(s.la,X(bm(w,P[:,r0:r0+17,None]),1))))
    if t.any():f.append("T4'")
    return sorted(set(f))
def wit(z,k):
    v=np.zeros(nw+2,np.uint8);v[n:n+32]=list(z);v[n+32:nw]=list(k);v[nw+1]=1;done=np.zeros(nw+2,bool);done[n:]=1;x=np.zeros(n,np.uint8);nz=[np.nonzero(r)[0] for r in FX]
    while not done.all():
        for u in range(n):
            if not done[u] and done[nz[u]].all():x[u]=X(E8[FX[u,nz[u]],v[nz[u]]]);v[u]=Lin(einv[x[u]]);done[u]=1
    return v
def prove(seed,pid,hm,inp,cap,bd,hook=lambda *a:None):
    ty,z,k,m,name,g=inp[:32],inp[32:64],inp[64:96],inp[96:128],inp[192:224],struct.unpack('<I',inp[224:])[0];assert z==st(G(b'zn',seed+pid[:32]+name),0,32)
    tk=st(G(b'tk',st(G(b'tn',seed+pid[:32]+name),0,32)+inp.ljust(256,b'\0')),0,32);T=np.stack([np.frombuffer(h(31,TP+i,tk,352),U) for i in range(45)],1).copy();ce=T[:,:16].reshape(-1).copy()
    v=wit(z,k);vv=v.astype(U);O=np.ascontiguousarray(fw(SO,vv,160).astype(np.uint8)).view(U).reshape(10,8);mu=L(hm);rk=np.stack([O[3+i]^X(lm(mu[i:i+3],O[:3])) for i in range(7)])
    hook('v',v,rk);vv=v.astype(U);ce[:1088]=vv[0:nw:2]|vv[1:nw:2]<<8;x=fw(SX,vv,n);y=np.array(LI,U)[v[:n]];Bs=bp(y,128)|bp(y,2)<<8;Cs=bp(x,128)|y<<8
    K=bi(bm(ZD[None],XI[:,None]^OU[None]));Nx=Nb(XI,24);H=[X(bm(Nx,bp(ce[pad(t):pad(t)+24],1<<jt(t))[None]),1) if t!=8 else 0 for t in range(24)];Q=X(np.stack(H[9:]))
    for p in range(4):a=slice(528*p,528*p+528);f=lambda w:X(bm(K[:,a],w[a][None]),1);Q=Q^bm(bm(f(x)^H[2*p]^H[2*p+1],bprod(XI[:,None]^OU[a][None],1)),f(Bs))^f(Cs)
    ce[1640:2191]=Q;c2=ce.reshape(176,16);c2[145:153,15]=X(c2[145:153,:15],1);hook('c',c2);T[:,:16]=mm(I16,c2.T).T
    Ev=mm(Nb(om(np.arange(1024)+32),45),T.T);sa=b''.join(h(31,TP+4096+j,tk,128) for j in range(256));key=h(31,TP+8192,tk,32);lf=[sa[32*p:32*p+32]+Ev[p].tobytes() for p in range(1024)];Hh={(0,p):h(28,0,lf[p]) for p in range(1024)}
    for a in range(1,6):
        for yy in range(1024>>a):Hh[a,yy]=h(29,a,Hh[a-1,2*yy]+Hh[a-1,2*yy+1])
    B=dict(key=key,rk=rk.tobytes(),subroots=[Hh[5,yy] for yy in range(32)],m2=b'',m3=b'');s=D(ty,m,g,hm,cap,bd);s.r1(chain(s,B)[:60]);R=T[153:].T^np.stack([X(bm(s.Ga[e:e+153,None],T[:153])) for e in range(23)],1);hook('R',R)
    vt=np.zeros(nw+2,U);vt[0:nw:2]=bm(Y1^0x21,ce[:1088]);vt[1:nw:2]=ce[:1088];vt[nw+1]=Y1;val=dict(v=vt[:n],x=fw(SX,vt,n),f=fw(SO,vt,160),Q=ce[1640:2191]);pt=np.zeros((3,24,8),U);gg=None
    for t in range(24):
        if t==8:hook('e',pt);gg=s.tail(pt);hook('g',gg)
        for i in range(3):
            for kk,w in s.co(i,t,gg).items():pt[i,t]^=X(sc(val[kk] if kk!='a' else ce[pad(t):pad(t)+24],w))
    hook('p',pt,gg,s,rk);B['m2']=R.tobytes()+bytes(10)+pt.tobytes()+gg.tobytes();s.r2(chain(s,B)[60:120]);w,c0=s.wts(gg);N=Nb(om(np.arange(64)),45);P=mm(N,T.T);s.Lz=mm(N[:,:16],I16)
    V=mm(I64,P[:,145:153]^sc(N[:,16],P[:,137:145])^s.wz(w,P));assert not V[61:].any();V=V[:61];hook('V',V,s,pt,c0);B['m3']=V.tobytes();stub=chain(s,B);s.r3(stub[120:]);B['lf']=[lf[j] for j in s.J];B['nd']=[[Hh[a,j>>a&~1]+Hh[a,j>>a|1] for a in range(5)] for j in s.J]
    wire=key+B['rk']+R.tobytes()+np.delete(pt,8,1).tobytes()+np.delete(V,15,0).tobytes()+b''.join(lf[j][:322] for j in s.J)+b''.join(Hh[xx] for xx in s.C);return stub,wire.ljust(13616+64*cap,b'\0'),B,s
if __name__=='__main__':
    for l in open(sys.argv[1]):
        d=json.loads(l);b={k:bytes.fromhex(v) for k,v in d.items() if isinstance(v,str)};ty=tyf(b['pid'],b['hm'],d['cap'],d['bound']);i=ty+b['in'][32:];s=derive(ty,i[96:128],d['g'],b['hm'],d['cap'],d['bound'],b['stub']);B=unpack(s,b['wire'])
        r=check(s,B,b['stub']);print('bad',d['bad'],'ty',ty==b['ty']==i[:32],'nc',len(s.C),d['nc'],'draws',s.draws,d['draws'],'fails',r,'calls',s.calls,'C ok',d['ok'],end=' ',flush=True)
        if len(sys.argv)>2 and not d['bad']:o=prove(b['seed'],b['pid'],b['hm'],i,d['cap'],d['bound']);print('prover: stub',o[0]==b['stub'],'wire',o[1]==b['wire'],'body',o[2]==B,end='')
        print()
