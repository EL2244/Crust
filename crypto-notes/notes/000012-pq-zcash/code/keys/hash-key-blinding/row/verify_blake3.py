# Verifier of the row on tagged BLAKE3 compressions, binary trees, GF(2^128) as a quadratic extension of GF(2^64).
# Kinds of the verifier's calls: 1 step, 2 column, 3 node, 4 squeeze, 7 format constant.
# Field elements are kept "spread": bit i sits at bit 8i, so one integer product is a carry-less product.
import json, struct, functools, relation
M2=int.from_bytes(b'\1'*256,'little')
_SPB=[bytes((b>>q)&1 for q in range(8)) for b in range(256)]
def fb(b): return int.from_bytes(b''.join([_SPB[x] for x in b]),'little')
def fi(n): return fb(n.to_bytes(16,'little'))
_Z=int.from_bytes(b'0'*128,'little')
def ti(a): return int((a|_Z).to_bytes(128,'big'),2)
L5=(1<<512)-1
def km(a,b):
    p=(a*b)&M2
    for _ in 0,1: h=p>>512; p=(p&L5)^h^(h<<8)^(h<<24)^(h<<32)
    return p
def mul(a,b):
    l=km(a&L5,b&L5); return l^km(km(a>>512,b>>512),1<<488)|(km(a&L5^a>>512,b&L5^b>>512)^l)<<512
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
for _i in range(1,33): B.append(fi(_s(ti(B[-1]))&~1))
def om(a):
    r=0;i=0
    while a:
        if a&1:r^=B[i]
        a>>=1;i+=1
    return r
TT=[B[1<<i] for i in range(6)]+[XP[64]]
def unval(a): return ti(a).to_bytes(16,'little')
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
    def coin(s,g,fix=0):
        if not fix: g+=s.x-2
        c=struct.unpack('<I',s.rd(4))[0]; s.close(c)
        if c and not g: raise Rej('nonce')
        if struct.unpack('<I',s.O[60:64])[0]&((1<<g)-1): raise Rej('grind')
        return fb(s.O[32:48])
def HH(k,n,i,cv,m):  # one compression, flags 27, length 64, counter = prefix | kind | number | index
    c=list(struct.unpack('<8I',cv)); v=c+[0x6A09E667,0xBB67AE85,0x3C6EF372,0xA54FF53A,i,0xe0b10000|k<<8|n,64,27]; m=struct.unpack('<16I',m.ljust(64,b'\0')); Q=2**32-1; ro=lambda x,n:(x>>n|x<<32-n)&Q; assert n<256
    for r in range(7):
        for g in range(8):
            a,b,e,d=[4*q+(g+q*(g>>2))%4 for q in range(4)]
            for j,(p,q) in enumerate(((16,12),(8,7))): v[a]=v[a]+v[b]+m[2*g+j]&Q; v[d]=ro(v[d]^v[a],p); v[e]=v[e]+v[d]&Q; v[b]=ro(v[b]^v[e],q)
        m=[m[i] for i in(2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8)]
    return struct.pack('<16I',*[v[i]^v[i+8] for i in range(8)],*[v[i+8]^c[i] for i in range(8)])
class TB(Tr):
    def ab(s,b): s.buf+=b
    def close(s,c):
        for i in range(0,len(s.buf),64): s.n+=1; s.O=HH(1,s.n,c*(i+64>=len(s.buf)),s.st,s.buf[i:i+64]); s.st=s.O[:32]
        s.buf=b''
    def more(s,j): return fb(HH(4,s.n,j//4,s.st,b'')[j%4*16:][:16])
def words(b): return list(struct.unpack('<%dQ'%(len(b)//8),b))
def _verify(name,shape,pin,msg,proof,cid=None):   # cid: the format constant
    P=load(name); d,t,w,m,rho,gq,gx=shape  # the caller pins (program, shape)
    NW,NR=P['NW'],P['NR']
    nu=6+lg(-(-NR//64)); LR=lg(w); H0=t+1; K0=H0+m; K1=K0+rho-1; NSYM=(w+1)*m
    R0=1+2*LR; PA=R0+2*(nu+13); PS=PA+3; NP=PS+14
    # side conditions
    if not(len(pin)==8*P['NPI']==32 and len(msg)==32 and t<=32 and d<=16 and rho<=16 and nu>=7 and 2<w<6
           and NW//2<min(w*m,NSYM-NP) and R0<=m and NW%2==0): raise Rej('shape')
    T=TB(proof,gx); T.n=-1; T.st=cid or relation.cid(name,shape,HH); T.buf=msg+pin; T.close(0); D=T.st; n0_=T.n
    cap=T.st=T.rd(32); T.n+=(t+1)//2; seeds=[(T.more(2*e),T.more(2*e+1)) for e in range(rho)]
    g=T.el(K1); pub=words(pin)+P['consts']
    T.coin(2+lg(nu-1)); ta=[T.more(j) for j in range(nu)]; ta[6]=TA6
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
    im=[];c0=ck
    for l in range(128):
        v=0
        if l==64: ck=[mul(c,x) for c,x in zip(c0,TF[6])]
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
    T.coin(gq,1); hh=lambda l,i,m:(HH(3,l,i,D,m) if l else HH(2,1,i,HH(2,0,i,msg,m[:64])[:32],m[64:]))[:32]; pz=HH(4,T.n,0,T.st,b'')
    zs=[]
    for ph,psi in seeds:
        l=[ph]
        for _ in range(w+1): l.append(mul(l[-1],psi))
        zs.append(l)
    tops=b''
    for j in range(t):
        x=(j<<d)+struct.unpack('<H',pz[2*j:2*j+2])[0]%(1<<d)
        sy=[T.rd(16) for _ in range(w+1)]; U=[fb(y) for y in sy]; N=Nall(x,K1)
        U.append(dot(Y,N)^mul(be,dot(eu,U))^mul(b2,U[w])); sy.append(unval(U[-1]))
        v=dot(g,N)
        for q in range(rho): v^=mul(N[q],dot(zs[q],U))
        sy.append(unval(v))
        sy+=[bytes(16)]*(8-len(sy))
        h=hh(0,x,b''.join(sy))
        for l in range(1,d+1):
            sb=T.rd(32); h=hh(l,x>>l,sb+h if x>>(l-1)&1 else h+sb)
        tops+=h
    if T.pos!=len(proof): raise Rej('long')
    T.n,T.st,T.buf=n0_,D,tops; T.close(0)
    if T.st!=cap: raise Rej('cap')
class Failed(str): __bool__=lambda s:False
def verify(*a):   # True, or the name of the failed check (false as a condition)
    try: _verify(*a); return True
    except Rej as e: return Failed(e)
