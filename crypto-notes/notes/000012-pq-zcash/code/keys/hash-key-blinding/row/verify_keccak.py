# Verifier of the row on SHAKE128 calls, 4-ary trees, GF(2^128) in the polynomial basis.
# Kinds of the verifier's calls: 1 step, 2 column, 3 node, 4 squeeze, 7 format constant.
# Field elements are kept "spread": bit i sits at bit 8i, so one integer product is a carry-less product.
import json, hashlib, struct, functools, relation, rowfile
M2=int.from_bytes(b'\1'*256,'little'); LO=(1<<1024)-1
_SPB=[bytes((b>>q)&1 for q in range(8)) for b in range(256)]
def fb(b): return int.from_bytes(b''.join([_SPB[x] for x in b]),'little')
def fi(n): return fb(n.to_bytes(16,'little'))
_Z=int.from_bytes(b'0'*128,'little')
def ti(a): return int((a|_Z).to_bytes(128,'big'),2)
def mul(a,b):
    p=(a*b)&M2; h=p>>1024
    p=(p&LO)^h^(h<<8)^(h<<16)^(h<<56); h=p>>1024
    return (p&LO)^h^(h<<8)^(h<<16)^(h<<56)
def sq(a): return mul(a,a)
def frob(a,k):
    for _ in range(k): a=mul(a,a)
    return a
def inv(a):
    r=1
    for _ in range(127): a=mul(a,a); r=mul(r,a)
    return r
XP=[1<<(8*l) for l in range(128)]
def tables(im):   # F2-linear map given by 128 images -> 16 byte tables
    T=[]
    for p in range(len(im)//8):
        t=[0]*256
        for v in range(1,256):
            lo=v&-v; t[v]=t[v^lo]^im[8*p+lo.bit_length()-1]
        T.append(t)
    return T
def app(T,bs):
    r=0
    for t,b in zip(T,bs): r^=t[b]
    return r
def solver(cols):  # cols[i] = image (int) of bit i; returns solve(y)->x or None
    piv={}
    for i,c in enumerate(cols):
        x=1<<i
        while c:
            h=c.bit_length()
            if h not in piv: piv[h]=(c,x); break
            c^=piv[h][0]; x^=piv[h][1]
    def s(y):
        x=0
        while y:
            h=y.bit_length()
            if h not in piv: return None
            x^=piv[h][1]; y^=piv[h][0]
        return x
    return s,len(piv)
_s,_=solver([ti(sq(XP[i])^XP[i]) for i in range(128)])
B=[1]
for _i in range(1,65): B.append(fi(_s(ti(B[-1]))&~1))
def om(a):
    r=0;i=0
    while a:
        if a&1:r^=B[i]
        a>>=1;i+=1
    return r
TT=[B[1<<i] for i in range(7)]
BETA=[1]
for _t in TT: BETA+= [mul(x,_t) for x in BETA]
_vi=[BETA[p+16*q] for p in range(16) for q in range(8)]
VAL=tables(_vi)
_s,_r=solver([ti(x) for x in _vi]); assert _r==128
UNV=tables([_s(1<<i) for i in range(128)])
def val(s): return app(VAL,s)
def unval(a): return app(UNV,ti(a).to_bytes(16,'little')).to_bytes(16,'little')
TF=[]   # TF[i][k]=t_i^(2^k)
for _t in TT:
    l=[_t]
    for _ in range(127): l.append(sq(l[-1]))
    TF.append(l)
XF=[XP[1]]
for _ in range(127): XF.append(sq(XF[-1]))
TA6=mul(XP[64],inv(1^XP[64]))
def eqv(r):
    v=[1]
    for x in r:
        h=[mul(y,x) for y in v]; v=[a^b for a,b in zip(v,h)]+h
    return v
def Nall(x,K):
    v=[1];j=0
    while len(v)<K:
        o=om(x>>j); v+= [mul(y,o) for y in v[:K-len(v)]]; j+=1
    return v
def dot(a,b):
    r=0
    for x,y in zip(a,b): r^=mul(x,y)
    return r
def lg(n): return (n-1).bit_length()
class Rej(Exception): pass
@functools.lru_cache(None)
def load(name):
    return json.load(open('prog/%s.json'%name))
class Tr:
    def __init__(s,pf,x): s.pf=pf;s.pos=0;s.x=x
    def rd(s,n):
        if s.pos+n>len(s.pf): raise Rej('short')
        s.pos+=n; return s.pf[s.pos-n:s.pos]
    def el(s,n): b=s.rd(16*n); s.ab(b); return [fb(b[16*i:16*i+16]) for i in range(n)]
K_=lambda cv,m,k,n,i=0:hashlib.shake_128(cv+m.ljust(160-len(cv),b'\0')+(i|k<<32|n<<40).to_bytes(7,'little')).digest(168)
class TN(Tr):
    def ab(s,b): s.buf+=b
    def close(s,c):
        b=[s.buf[i:i+128] for i in range(0,len(s.buf),128)]; s.buf=b''
        for i,m in enumerate(b): s.O=K_(s.st,m,1,s.n,c*(i+1==len(b))); s.st=s.O[:32]; s.n+=1
    def coin(s,g,fix=0):
        g+=(s.x-2)*(1-fix); s.close(struct.unpack('<I',s.rd(4))[0])
        if int.from_bytes(s.O[160:],'little')%2**g: raise Rej('grind')
        return s.more(0)
    def more(s,j): return fb(s.O[32+16*j:48+16*j])
def words(b): return list(struct.unpack('<%dQ'%(len(b)//8),b))
def _verify(name,shape,pin,msg,proof,psi=bytes(32),cid=None):   # psi: the label; cid: the format constant
    P=load(name); d,t,w,m,rho,gq,gx=shape  # the caller pins (program, shape)
    NW,NR=P['NW'],P['NR']
    nu=6+lg(-(-NR//64)); LR=lg(w); H0=t+1; K0=H0+m; K1=K0+rho-1; NSYM=(w+1)*m
    R0=1+2*LR; PA=R0+2*(nu+13); PS=PA+3; NP=PS+14
    # side conditions
    if not(len(pin)==8*P['NPI'] and len(msg)==len(psi)==32 and t<=56 and d<=16 and rho<=10 and 7<=nu<=9 and w<6
           and NW//2<min(w*m,NSYM-NP) and R0<=m and NW%2==0): raise Rej('shape')
    cf=d&1; T=TN(proof,gx); T.st=cid or rowfile.cid(rowfile.row_file(name,shape,relation.CHAIN)); T.n=0; T.buf=msg+pin+psi; T.close(0); D=T.st
    cap=T.st=T.rd(32); T.n=1-(-(t<<cf)//4); z=b''.join(K_(cap,b'',4,j)[:160] for j in range(2)); seeds=[(fb(z[32*e:][:16]),fb(z[32*e+16:][:16])) for e in range(rho)]
    g=T.el(K1); pub=words(pin)+P['consts']
    T.coin(2+lg(nu-1)); ta=[T.more(j) for j in(0,1,2,3,4,5,6,7,6)]; ta[6]=TA6
    S=0; pw={}; nx=R0; rh=[]
    for j in range(nu):
        h0,h1=T.el(2); r=T.coin(3); rh.append(r)
        a,b=ta[j]^r,ta[j]^sq(r); S^=mul(a,h0)^mul(b,h1); pw[nx]=a; pw[nx+1]=b; nx+=2
    def plain(S,W,nx):
        h0,h1=T.el(2); r=T.coin(3); r2=sq(r)
        for k in W: W[k]=mul(W[k],r)
        W[nx]=1; W[nx+1]=r^r2
        return h0^mul(r,S^h1)^mul(r2,h1),r
    s=[]
    for j in range(6): S,r=plain(S,pw,nx); s.append(r); nx+=2
    ab,bb=T.el(2); th=T.coin(3); t2=sq(th)
    S^=mul(ab,bb)^mul(th,ab)^mul(t2,bb)
    pw[PA]=bb^th; pw[PA+1]=ab^t2; pw[PA+2]=1
    es=eqv(s); ps=es[63]
    gA=[mul(mul(th,es[l]),XP[l]) for l in range(64)]; gB=[mul(t2,x) for x in es]; gC=[mul(ps,XP[l]) for l in range(64)]
    GX=[]   # weight of bit l of a word under kind k
    for kd in P['kinds']:
        f,_,_,m1,m2=kd[0]; gy=[]
        for l in range(64):
            v=0
            if m1>>l&1:
                if f&1:v^=gA[l]
                if f&2:v^=gB[l]
                if f&4:v^=gC[l]
            if f&8 and m2>>((l-1)&63)&1: v^=gC[(l-1)&63]
            gy.append(v)
        gx=[0]*64
        for _,r,m0,_,_ in kd:
            for l in range(64):
                if m0>>((l+r)&63)&1: gx[l]^=gy[(l+r)&63]
        GX.append(gx)
    e=eqv(rh); acc={}; it=iter(P['terms'])
    for c,h in enumerate(P['hd']):
        for _ in range(h):
            i,k=next(it); acc[i,k]=acc.get((i,k),0)^e[c]
    for (i,k),v in acc.items():
        if i>=NW:
            x=pub[i-NW]; u=0
            for l in range(64):
                if x>>l&1: u^=GX[k][l]
            S^=mul(u,v)
    rr=[]
    for j in range(7): S,r=plain(S,pw,nx); rr.append(r); nx+=2
    assert nx==PA
    er=eqv(rr); GK=[(dot(er[:64],gx),dot(er[64:],gx)) for gx in GX]; mu=[0]*(NW//2)
    for (i,k),v in acc.items():
        if i<NW: mu[i>>1]^=mul(v,GK[k][i&1])
    sg=[]
    for b in range(7):
        h,=T.el(1); c=T.coin(2); sg.append(c); S^=h^mul(c,frob(h,1<<b)); pw[PS+b]=1; pw[PS+7+b]=c
    ck=[]
    for k in range(128):
        c=1
        for i in range(7): c=mul(c,1^mul(TF[i][-k%128],1^rr[(i+3)%7]))
        for b in range(7):
            if k>>b&1: c=mul(sg[b],frob(c,1<<b))
        ck.append(c)
    im=[]
    for l in range(128):
        v=0
        for c in ck: v^=c
        im.append(v); ck=[mul(c,x) for c,x in zip(ck,XF)]
    AT=tables(im); A=[app(AT,ti(x).to_bytes(16,'little')) for x in mu]+[0]*(w*m-NW//2)
    pe={}
    for k,v in pw.items():
        if NSYM-1-k<w*m: A[NSYM-1-k]=v
        else: pe[k]=v
    u=[]
    for j in range(LR): S,r=plain(S,pe,1+2*j); u.append(r)
    eu=eqv(u)[:w]; a=[dot(eu,A[c::m]) for c in range(m)]; ee=[pe.get(m-1-c,0) for c in range(m)]
    n0,n1,n3=T.el(3); be=T.coin(4); Y=T.el(K0); b2=sq(be)
    if dot([mul(be,x)^y for x,y in zip(a,ee)],Y[H0:])!=n0^mul(be,n1)^mul(b2,S)^mul(mul(b2,be),n3): raise Rej('inner')
    T.coin(gq,1)
    zs=[]
    for ph,psi in seeds:
        l=[ph]
        for _ in range(w+1): l.append(mul(l[-1],psi))
        zs.append(l)
    tops=b''
    for j in range(t):
        x=(j<<d)+struct.unpack('<H',T.O[48+2*j:50+2*j])[0]%(1<<d)
        lf=T.rd(128); sy=[lf[i//4*64+i%4:][:64:4] for i in range(w+1)]; U=[val(y) for y in sy]; N=Nall(x,K1)
        U.append(dot(Y,N)^mul(be,dot(eu,U))^mul(b2,U[w])); sy.append(unval(U[-1]))
        v=dot(g,N)
        for q in range(rho): v^=mul(N[q],dot(zs[q],U))
        sy.append(unval(v))
        sy+=[bytes(16)]*(8-len(sy))
        if lf!=bytes(sy[4*G+k][p] for G in range(2) for p in range(16) for k in range(4)): raise Rej('column')
        h=K_(msg,lf,2,0,x)[:32]; grp=lambda l,n:b''.join(y for _,y in sorted([((x>>l^i)%n,T.rd(32) if i else h) for i in range(n)]))
        for l in range(0,d-cf,2): h=K_(b'',grp(l,4),3,l//2+1,x>>l+2)[:32]
        tops+=grp(d-cf,1<<cf)
    if T.pos!=len(proof): raise Rej('long')
    for i in range(0,len(tops),128): D=K_(D,tops[i:i+128],1,1+i//128)[:32]
    if D!=cap: raise Rej('cap')
class Failed(str): __bool__=lambda s:False
def verify(*a):   # True, or the name of the failed check (false as a condition)
    try: _verify(*a); return True
    except Rej as e: return Failed(e)
