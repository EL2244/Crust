# ML-DSA verification as the rows of bits of S6. Each symbol reads one row and has degree at most 4. Hash calls are computed by hashlib.
# The first argument names the set: 44, 65 or 87.
# Kinds of row: bal = byte rows (SampleInBall), zin = response rows, vin = hint rows, ntt = butterfly rows, red = reduction rows, mu = product rows.
import numpy as np, hashlib, sys
SET=int(sys.argv[1])
# FIPS 204: k, l, tau, beta, omega, lg gamma1, (q-1)/(2 gamma2), bytes of c~. Layout: words W, butterflies and products per row.
K,L,TAU,BETA,OM,G1,MD,CB,VW,NB,NP={44:(4,4,39,78,80,17,44,32,8,3,5),65:(6,5,49,196,55,19,16,48,16,4,3),87:(8,7,60,120,75,19,16,64,16,4,4)}[SET]
ZB=G1+1; WB=(MD-1).bit_length(); B0=256-TAU; L1=L+1; NG=(K+L1)//NB; NH=L1//NP
q=8380417; inv=lambda a:pow(a,q-2,q); I2=inv(2)
H23=((1<<23)-1)*I2%q; H24=((1<<24)-1)*I2%q; MM=17*q
brv=lambda x:int(f'{x:08b}'[::-1],2); Z=[pow(1753,brv(i),q) for i in range(256)]
class W:
    __slots__=('v','d')
    def __init__(s,v,d): s.v=v; s.d=d; assert d<=4
    def __xor__(s,o): return W(s.v^o.v,max(s.d,o.d))
    def __and__(s,o):
        if s.d and o.d: R.cur.mul+=1
        return W(s.v&o.v,s.d+o.d)
    def __invert__(s): return W(s.v^1,s.d)
ZERO=W(np.uint8(0),0); ONE=W(np.uint8(1),0)
def X(l):
    r=ZERO
    for a in l: r=r^a
    return r
maj=lambda a,b,c:a^((a^b)&(a^c))
cst=lambda c,n:[ONE if c>>i&1 else ZERO for i in range(n)]
val=lambda w:sum(np.asarray(b.v,dtype=np.int64)<<i for i,b in enumerate(w))
class R:   # a row type on N rows; store=None fills, else reads stored bits
    cur=None
    def __init__(s,S,name,N): s.S,s.name,s.N=S,name,N; s.bits=[]; s.mul=0; s.pub=0; R.cur=s; s.st=S.store.get(name); S.rows[name]=s
    def com(s,v):
        v=np.broadcast_to(np.asarray(v,dtype=np.uint8),(s.N,)).copy() if s.st is None else s.st[len(s.bits)]
        h=s.S.hook
        if h and h[0]==s.name and h[1]==len(s.bits): v=v.copy(); v[h[2]]^=1
        s.bits.append(v); return W(v,1)
    def word(s,x,n): return [s.com(x>>i&1) for i in range(n)]
    def pubw(s,x,n): s.pub+=n; return [W((x>>i&1).astype(np.uint8),1) for i in range(n)]
    def eq(s,f,a,b=ZERO): s.S.err(s.name[:3]+'.'+f,(a^b).v)
    def fix(s,f,e): c=s.com(e.v); s.eq(f,c,e); return c
    def heap(s,f,ops,w):   # ops (bits, shift); sum mod 2^w as degree-2 symbols
        col=[[] for _ in range(w+1)]
        for b,sh in ops:
            for i,x in enumerate(b):
                if i+sh<w and x is not ZERO: col[i+sh].append(x)
        out=[]
        for j in range(w):
            if j==w-1: out.append(X(col[j])); break
            lo=[x for x in col[j] if x.d<=1]; hi=[x for x in col[j] if x.d>1]
            while len(lo)>=3 or (len(lo)==2 and len(hi)%2==0):
                a,b=lo.pop(),lo.pop(); c=lo.pop() if lo else ZERO
                col[j+1].append(maj(a,b,c) if c is not ZERO else a&b); lo.append(a^b^c)
            hi+=lo
            while len(hi)>=2:
                a,b=hi.pop(),hi.pop(); c=hi.pop() if hi else ZERO
                col[j+1].append(s.fix(f,maj(a,b,c) if c is not ZERO else a&b)); hi.append(a^b^c)
            out.append(hi[0] if hi else ZERO)
        return out
    def ge(s,f,x,c):       # [x >= c], c constant; committed every third step
        g=ONE
        for i,b in enumerate(x):
            if g.d==4: g=s.fix(f,g)
            g=(b&g) if c>>i&1 else (b^g^(b&g) if g is not ONE else ONE)
        return g
    def modq(s,f,ops,tot,x,nk,w):  # tot (integer value of ops) = x + q kap, over Z; x a bit list or []
        kap=s.word((tot-(val(x) if x else 0))//q,nk)
        l=s.heap(f,ops+[(kap,13)],w); r=s.heap(f,[(x,0),(kap,0),(kap,23)],w)
        for a,b in zip(l,r): s.eq(f+'=',a,b)
class Sys:
    def __init__(s,store={},hook=None): s.store,s.hook,s.rows,s.bad=store,hook,{},set()
    def err(s,f,v):
        if np.any(v): s.bad.add(f)
    def tie(s,f,a,b): s.err('tie.'+f,np.asarray(a)!=np.asarray(b))
def vrow(r,x):
    w=r.word(x,24); r.eq('rng',r.ge('c',w,2*q)); h=r.fix('h',~r.ge('c',w,(q+1)//2)^r.ge('c',w,(3*q+1)//2))
    if MD==44:   # W + 43 = 44 Q + w1 over Z, w1 < 44
        Q=r.word((val(w)+43)//44,19); w1=r.word((val(w)+43)%44,6); r.eq('w1',r.ge('c',w1,44))
        for a,b in zip(r.heap('m',[(w,0),(cst(43,6),0)],25),r.heap('m',[(Q,2),(Q,3),(Q,5),(w1,0)],25)): r.eq('m=',a,b)
        return w,h,w1
    a,b,c,d=[~t for t in w[:4]]; return w,h,[a,w[1]^a,w[2]^(a&b),w[3]^(a&b&c)]
def zrow(r,u):
    w=r.word(u,ZB); r.eq('lo',~r.ge('c',w,BETA+1)); r.eq('hi',r.ge('c',w,(1<<ZB)-BETA))
    return w,r.heap('a',[([~t for t in w],0),(cst(q-(1<<G1)+1,24),0)],24)
def ntt(a):
    a=a.copy(); m=0; ln=128
    while ln:
        for s in range(0,256,2*ln):
            m+=1; t=Z[m]*a[...,s+ln:s+2*ln]%q; a[...,s+ln:s+2*ln]=(a[...,s:s+ln]-t)%q; a[...,s:s+ln]=(a[...,s:s+ln]+t)%q
        ln//=2
    return a
def intt(a):
    a=a.copy(); m=256; ln=1
    while ln<256:
        for s in range(0,256,2*ln):
            m-=1; t=a[...,s:s+ln].copy(); u=a[...,s+ln:s+2*ln].copy(); a[...,s:s+ln]=(t+u)%q; a[...,s+ln:s+2*ln]=(q-Z[m])*((t-u)%q)%q
        ln*=2
    return a*8347681%q
def unpack(b,n): x=int.from_bytes(b,'little'); return np.array([x>>(n*i)&((1<<n)-1) for i in range(len(b)*8//n)],dtype=np.int64)
pack=lambda v,n:sum(int(x)<<(n*i) for i,x in enumerate(v)).to_bytes(len(v)*n//8,'little')
def expand(pk):   # the key as hashed: tr and digits B[k,l,n]
    A=np.zeros((K,L1,256),dtype=np.int64)
    for r in range(K):
        for s in range(L):
            t=unpack(hashlib.shake_128(pk[:32]+bytes([s,r])).digest(1008),24)&0x7fffff; A[r,s]=MD*t[t<q][:256]%q
    A[:,L]=-(MD<<13)*ntt(unpack(pk[32:],10).reshape(K,256))%q
    return hashlib.shake_256(pk).digest(64),(A+(1<<24)-1)*I2%q
def decode(sig):   # refuses any string that encode does not give
    if len(sig)!=CB+32*ZB*L+OM+K: raise ValueError('signature length')
    u=unpack(sig[CB:CB+32*ZB*L],ZB).reshape(L,256); y=sig[CB+32*ZB*L:]; h=np.zeros((K,256),dtype=np.int64); j=0
    for i in range(K):
        while j<min(y[OM+i],OM): h[i,y[j]]=1; j+=1
    if encode(sig[:CB],u,h)!=sig: raise ValueError('hint encoding')
    return sig[:CB],u,h
def encode(ct,u,h):
    if h.sum()>OM: return None
    y=bytearray(OM+K); j=0
    for i in range(K):
        for n in np.nonzero(h[i])[0]: y[j]=n; j+=1
        y[OM+i]=j
    return ct+pack(u.flatten(),ZB)+bytes(y)
def ball(ct):
    s=hashlib.shake_256(ct).digest(272); sg=int.from_bytes(s[:8],'little'); c=[0]*256; t=0; st=[]
    for b in s[8:]:
        st.append((c[:],t))
        if t<TAU and b<=B0+t: c[B0+t]=c[b]; c[b]=1-2*(sg>>t&1); t+=1
    return s,st,np.array(c),t
def rows(S,tr,B,Mp,ct,u,h):
    s,st,c,t=ball(ct)
    # ball: one row a byte
    r=R(S,'bal',264); C=np.array([x[0] for x in st]); Tn=np.array([x[1] for x in st]); by=np.frombuffer(s[8:],dtype=np.uint8).astype(np.int64)
    nz=[r.com(C[:,x]!=0) for x in range(256)]; sg=[r.com(C[:,x]<0) for x in range(256)]; T=[r.com(Tn==i) for i in range(TAU+1)]
    sb=[r.com(s[i//8]>>(i%8)&1) for i in range(TAU)]; j=r.word(by,8)
    oh=lambda b,v:(b[0] if v&1 else ~b[0])&(b[1] if v&2 else ~b[1])&(b[2] if v&4 else ~b[2])&(b[3] if v&8 else ~b[3])
    lo=[r.fix('oh',oh(j[:4],v)) for v in range(16)]; hi=[r.fix('oh',oh(j[4:],v)) for v in range(16)]
    rej=T[TAU]; G=ZERO
    for i in range(TAU-2,-1,-1): x=B0+1+i; G=G^(hi[x>>4]&lo[x&15]); rej=rej^(T[i]&G)
    ac=r.fix('acc',~rej); gh=[r.fix('g',ac&x) for x in hi]; O=[gh[x>>4]&lo[x&15] for x in range(256)]
    P=r.fix('P',X(o&a for o,a in zip(O,nz))); Ps=r.fix('P',X(o&a for o,a in zip(O,sg))); s1=r.fix('s',X(a&b for a,b in zip(T,sb)))
    nz2=[nz[x]^(O[x]&~nz[x])^(T[x-B0]&P if x>=B0 else ZERO) for x in range(256)]
    sg2=[sg[x]^(O[x]&(sg[x]^s1))^(T[x-B0]&Ps if x>=B0 else ZERO) for x in range(256)]
    T2=[T[i]^(ac&(T[i]^(T[i-1] if i else ZERO))) for i in range(TAU+1)]
    a=np.array([x.v for x in nz+sg+T]); b=np.array([x.v for x in nz2+sg2+T2])
    S.tie('bchain',a[:,1:],b[:,:-1]); S.tie('b0',a[:,0],np.arange(513+TAU)==512); S.tie('bend',b[512+TAU,-1],1)
    S.tie('bbyte',val(j),by); S.tie('bsign',np.array([x.v for x in sb]),np.array([[s[i//8]>>(i%8)&1] for i in range(TAU)]))
    cw=(b[:256,-1]^b[256:512,-1]).astype(np.int64)+(q-1)*b[256:512,-1].astype(np.int64)
    # z rows, 16 a row
    r=R(S,'zin',16*L); uu=u.reshape(-1,16); zo=[zrow(r,uu[:,i]) for i in range(16)]
    S.tie('u',np.array([val(x[0]) for x in zo]).T,uu); zw=np.array([val(x[1]) for x in zo]).T.reshape(L,256)
    # honest W
    xh=ntt(np.vstack([zw,cw[None]])%q); Aq=(2*B-(1<<24)+1)%q; v0=-intt((Aq*xh[None]%q).sum(1)%q)%q
    Wv=np.where((v0>(q-1)//2)^(h==1),v0,v0+q)
    if S.hook and S.hook[0]=='W': Wv=S.hook[1](Wv)
    r=R(S,'vin',256*K//VW); ww=Wv.reshape(-1,VW); vo=[vrow(r,ww[:,i]) for i in range(VW)]
    hv=np.array([x[1].v for x in vo]).T.astype(np.int64); cum=127-OM+np.concatenate([[0],np.cumsum(hv.sum(1))[:-1]])
    ai=r.word(cum,7); ao=r.heap('w',[(ai,0)]+[([x[1]],0) for x in vo],8); r.eq('wt',ao[7])
    S.tie('wt0',val(ai)[0],127-OM); S.tie('wchain',val(ai)[1:],val(ao[:7])[:-1]); S.tie('h',hv,h.reshape(-1,VW))
    w1=np.array([val(x[2]) for x in vo]).T.flatten(); mu=hashlib.shake_256(tr+Mp).digest(64)
    S.tie('ctilde',hashlib.shake_256(mu+pack(w1,WB)).digest(CB)==ct,True)
    Y=np.vstack([zw,cw[None],np.array([val(x[0]) for x in vo]).T.reshape(K,256)])
    # butterflies: NB polynomials a row
    for lv in range(8):
        ln=128>>lv; p=np.arange(128); ja=p//ln*2*ln+p%ln; ze=np.tile(np.array([Z[(1<<lv)+x] for x in p//ln]),NG)
        r=R(S,f'ntt{lv}',128*NG); tb=[]; c0=0
        for i in range(15):
            e=ze*pow(4,i,q)%q; t0=(H23-3*e*I2)%q; t1=(H23-e*I2)%q; c0=(c0+3*e*I2-H23)%q; tb.append((r.pubw(t0,23),r.pubw(t0^t1,23)))
        c0=r.pubw(c0,23); Y2=Y.copy()
        for sl in range(NB):
            ya=Y[sl::NB][:,ja].flatten(); yb=Y[sl::NB][:,ja+ln].flatten(); a=r.word(ya,30); b=r.word(yb,30)
            S.tie('na',val(a),ya); S.tie('nb',val(b),yb)
            pp=[([t0^((b[2*i]^b[2*i+1])&d)^b[2*i+1] for t0,d in zip(*tb[i])],0) for i in range(15)]
            y0=r.heap('y0',pp+[(c0,0),(a,0)],31); y1=r.heap('y1',[(a,1),([~x for x in y0],0),(cst(MM+1,31),0)],31)
            Y2[sl::NB][:,ja]=val(y0).reshape(NG,128); Y2[sl::NB][:,ja+ln]=val(y1).reshape(NG,128)
        Y=Y2
    r=R(S,'red',256); X1=np.zeros((L1,256),dtype=np.int64); X3=X1.copy()
    for l in range(L1):
        y=r.word(Y[l],31); S.tie('ry',val(y),Y[l]); yy=val(y); a=r.word((yy+H24)%q,24); b=r.word((3*val(a)+2*q-2*H24)%q,24)
        r.modq('1',[(y,0),(cst(H24,23),0)],yy+H24,a,8,32); r.modq('3',[(a,0),(a,1),(cst(2*q-2*H24,24),0)],3*val(a)+2*q-2*H24,b,3,27); X1[l],X3[l]=val(a),val(b)
    KK=-L1*H24*((4**12-1)//3)%q; acc=Y[L1:].flatten()
    for hf in range(NH):
        r=R(S,f'mu{hf}',256*K); a=r.word(acc,50 if hf else 31); S.tie('macc',val(a),acc); ops=[(a,0)]
        for l in range(NP*hf,NP*hf+NP):
            k=r.word(B[:,l].flatten(),24); x1=r.word(np.tile(X1[l],K),24); x3=r.word(np.tile(X3[l],K),24)
            S.tie('key',val(k),B[:,l].flatten()); S.tie('x',val(x1),np.tile(X1[l],K)); S.tie('x',val(x3),np.tile(X3[l],K))
            ops+=[([e^(~(k[2*i]^k[2*i+1])&(e^f))^~k[2*i+1] for e,f in zip(x1,x3)],2*i) for i in range(12)]
        if hf==0: ops.append((cst(KK,23),0))
        if hf<NH-1: acc=val(r.heap('h',ops,50))
        else: r.modq('t',ops,sum(val(b)<<sh for b,sh in ops),[],28,52)
    return S
