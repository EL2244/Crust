# check.py: Derive, expand, Check as a list of hash-linear tests; tower arithmetic only. usage: check.py file.jsonl [flips]
import sys,json,random,numpy as np
from Crypto.Hash import TurboSHAKE256 as TS
from Crypto.Cipher import AES
U=np.uint16
def em(a,b):
    r=0
    while b:
        if b&1:r^=a
        b>>=1;a=a<<1^(283 if a>>7 else 0)
    return r
def bs(a,b):
    a0,a1,b0,b1=a&255,a>>8,b&255,b>>8;h=em(a1,b1);return em(a0,b0)^h|(em(a0,b1)^em(a1,b0)^em(h,0x21))<<8
for g in range(256,999):
    c=[bs(g,1<<i) for i in range(16)];T=[[0]*256,[0]*256]
    for i in range(16):
        for v in range(1<<i%8,2<<i%8):T[i//8][v]=T[i//8][v-(1<<i%8)]^c[i]
    e=[1]
    while len(e)<65536 and(len(e)<2 or e[-1]!=1):e.append(T[0][e[-1]&255]^T[1][e[-1]>>8])
    if len(e)==65536:break
EX=np.array(e[:-1]*2+[0]*140000,U);LG=np.zeros(65536,np.int64);LG[EX[:65535]]=np.arange(65535);LG[0]=131070
bm=lambda a,b:EX[LG[a]+LG[b]];bi=lambda a:EX[65535-LG[a]];cat=lambda a,b:np.concatenate(np.broadcast_arrays(a,b),-1)
def bp(a,j):
    for _ in range(j%16):a=bm(a,a)
    return a
def my(x):
    n=x.shape[-1]//2;return cat(x[...,n:],x[...,:n]^my(x[...,n:])) if n else bm(x,256)
def mul(a,b):
    n=a.shape[-1]//2
    if not n:return bm(a,b)
    p,q=mul(a[...,:n],b[...,:n]),mul(a[...,n:],b[...,n:]);return cat(p^q,mul(a[...,:n]^a[...,n:],b[...,:n]^b[...,n:])^p^q^my(q))
sc=lambda a,t:bm(a,np.asarray(t)[...,None]);X=lambda a,ax=0:np.bitwise_xor.reduce(a,ax);KA=np.eye(8,dtype=U);ONE=KA[0];up=lambda t:sc(ONE,t)
def fr(a,j):
    for _ in range(j):a=mul(a,a)
    return a
RK=fr(KA,127);rt=lambda a:X(sc(RK,bp(a,15)),-2)
def cj(a):
    o=[a]
    for _ in range(15):o.append(rt(o[-1]))
    return o
sq=bm(np.arange(65536),np.arange(65536))^np.arange(65536);OM=np.array([0,1],U)
for i in range(15):OM=np.concatenate([OM,OM^U(np.argmax(sq==OM[1<<i]))])
C=int(bi(0x21));LA=[5,254,127,90,120,89,219,110];AL=[bm(bp(C,j),bp(LA[(j+1)%8],7)^bm(256,bp(LA[(j-1)%8],1))) for j in range(8)];GA=[bm(bp(C,j),LA[j]<<8) for j in range(8)];J=[0,8]+list(range(16))*2
h=lambda m:TS.new(domain=0x1f).update(m[:-1]).read(64);G=lambda r,d,a,n=32:GG(r,d,32*a+n)[32*a:];sy=lambda b:np.frombuffer(b,'<u2').copy();Ls=lambda b:sy(b).reshape(-1,8)
import os,hashlib,struct
def GG(r,d,n):
    k=(len(d)-1)//80;q=len(d)-80*k;a=4 if r=="q a" else 1;t=256|a|q<<16;m=(("pq logged G %-28s"%r).encode()+d[:q]).ljust(120,b"\0");H=lambda t,j:hashlib.blake2b(struct.pack("<II",t,j)+m).digest()
    for i in range(k):m=H(t,i)[:40]+d[q+80*i:q+80*i+80];t=a
    return b"".join(H(t|512,j) for j in range(n//64+1))[:n]
def rel(nz,nk):  # forms: dict var -> byte; 'k',i secrets; -1 the constant
    x={};seen={};nx=[192*(nz+nk)]
    def ad(*fs):
        o={}
        for f,c in fs:
            for v,a in f.items():o[v]=o.get(v,0)^(a if c==1 else em(a,c))
        return {v:a for v,a in o.items() if a}
    def box(f,u=None):
        t=frozenset(f.items())
        if t not in seen:
            if u is None:u=nx[0];nx[0]+=1
            seen[t]=u;x[u]=f
        return {seen[t]:1,-1:0x63}
    def keys(w):
        rc=1
        for i in range(8,60):
            t=w[-4:]
            if i%8==0:t=[box(f) for f in t[1:]+t[:1]];t[0]=ad((t[0],1),({-1:rc},1));rc*=2
            elif i%8==4:t=[box(f) for f in t]
            w+=[ad((t[j],1),(w[4*i-32+j],1)) for j in range(4)]
        return w
    W=[keys([{10**4+32*z+i:1} for i in range(32)]) for z in (0,1)];o=[]
    for q in range(nz+nk):
        w=W[q>=nz];j=q-nz*(q>=nz);s=[ad((w[i],1),({-1:j>>i//4&1 if i in(0,4,8) else 0},1)) for i in range(16)]
        for r in range(1,15):
            H=nz==3 and(q,r)==(2,14);s=[{} if H and i==11 else box(s[i],192*q+16*(r-3)+i if r>2 else None) for i in range(16)];s=[s[(i+4*(i%4))%16] for i in range(16)]
            s=[ad((w[16*r+i],1),*([(s[i],1)] if r==14 else[(s[(i&12)+(i+a)%4],(2,3,1,1)[a]) for a in range(4)])) for i in range(16)]
        o.append(s[:15]+[{}] if H else s)
    n=nx[0]
    if nz==3:n-=1;x[571]=x.pop(n)
    w0=n+n%2;nw=w0+64;fx=lambda f:[(nw if v<0 else v-10**4+w0 if v>=10**4 else 571 if v==n else v,a) for v,a in f.items()]
    gr=[g for i in range(nk) for g in[(i,-1,nz+i)]+[(i,i+j,j) for j in range(nz)]]
    F=[fx(x[u]) for u in range(n)]+[fx(f) for b in o for f in b];return n,nw,gr,np.array([(u,v,a) for u,f in enumerate(F) for v,a in f]).T
def lagB(pts,z):  # Lagrange values on points of B at z in B (list of z)
    o=np.ones((len(z),len(pts)),U)
    for i,a in enumerate(pts):m=bm(z[:,None]^a,bi(pts^a)[None]);m[:,i]=1;o=bm(o,m)
    return o
def lagL(pts,y):
    o=np.tile(ONE,(len(pts),1))
    for i,a in enumerate(pts):m=sc(y^up(a),bi(pts^a));m[i]=ONE;o=mul(o,m)
    return o
u32=lambda *n:np.array(n,'<u4').tobytes()
class Ty:
  def __init__(s,par,pid,hm,b):
    s.b=b
    s.nz,s.nk,s.S,s.lv,s.l,s.ka,s.eta,s.s,s.dw=par;s.n,s.nw,s.gr,s.T=rel(s.nz,s.nk);k=s.k=1<<s.ka;s.d=k+s.l-1;s.A=s.d+k+1;s.nb=-(-(s.n+8*s.s)//k);s.n1=k*s.nb;s.bo=1<<(s.nb-1).bit_length()
    s.pc=-(-(s.nw//2)//k)*k;s.ru=-(-(s.pc+272*s.s)//k);s.rows=s.ru+s.nb+8;s.nr=s.rows+8+s.eta;s.po=16*s.nk;id=16+16*s.nz+s.nk;u=lambda *a:np.array(a,'<u4').tobytes()
    nh=s.nk+s.nz-1;s.ty=G('ty a',u(id,*par[2:],*b)+pid+hm[:16*nh]+bytes(32),0);s.mu=Ls(hm)
  def derive(s,x,g,stub):
    lk=bytes(32);co=[];d=[stub[s.dw*i:s.dw*i+s.dw] for i in range(3)]
    for i in range(3):
        m=(s.ty+x+lk+u32(i+1,g,0,0,0,0,0,0)+b''.join(y.ljust(64,b'\0') for y in d[:i+1]))[:-4]
        if G('q a',m,0)[0]%(1<<s.b[i]):return
        lk=G('q a',m,1);co.append(G('q a',m,2,1024))
    return d,co,x,g
  def tests(s,rec):  # reads the record only. Strings name -> (tag, symbols); equation = (terms, constant, target); term = (string, first symbol, coefficients in L)
    d,co,m_,g_=rec;k,S,ns,nb,q3=s.k,s.S,s.s,s.nb,34;Ga=sy(co[0][:2*s.nr-2]);r=Ls(co[0][2*s.nr-2:][:16*ns]);c2=Ls(co[1][:16*(4*ns+35)]);th,ep,ze,xi=c2[:ns],c2[ns:ns+34],c2[ns+34:-1],c2[-1]
    t=r
    for j in(64,32,16):t=t^fr(t,j)
    r[:,4]^=bm((t[:,0]^np.arange(1,ns+1))&(1<<ns.bit_length())-1,bi(256));La=0;wq=0;rho=[];u=np.arange(s.n1);de=np.array([mul(ep[q],cj(th)[J[q]]) for q in range(34)])
    for i in range(ns):
        w=[r[i]]
        for _ in range(s.ka):w.append(mul(w[-1],w[-1])^w[-1])
        a=mul(lagL(OM[:nb],w[-1]),th[i])[u>>s.ka];Z=ONE;N=np.tile(ONE,(k,1))
        for b in range(s.ka):a=mul(a,w[b]^up(OM[u>>b]^1));m=np.arange(k)>>b&1>0;N[m]=mul(N[m],w[b])
        for b in range(nb):Z=mul(Z,w[-1]^up(OM[b]))
        La=La^a;wq=wq^mul(mul(lagL(OM[s.bo:s.bo+nb],w[-1]),mul(Z,de[18,i]))[:,None],N[None]);p=[mul(Z,Z)]
        for _ in range(s.nk):p.append(mul(p[-1],r[i]))
        rho.append(p)
    rho=np.array(rho);Y=cj(La);g=np.zeros((s.nw+1,8),U);g[:s.n]=X([mul(sc(ep[2+j],bp(AL[j%8],-j))^sc(ep[18+j],bp(GA[j%8],-j)),Y[j][:s.n]) for j in range(16)])
    fw=np.zeros((s.n+16*(s.nz+s.nk),8),U);fw[:s.n]=sc(X([mul(ep[q],Y[J[q]][:s.n]) for q in(0,1,25,33)]),C);tau=sc(KA[np.arange(16)//2],[C,C<<8]*8)
    for i,m,b in s.gr:y=X(mul(th,rho[:,i]));y=mul(y if m<0 else mul(y,s.mu[m]),tau);fw[s.n+16*b:s.n+16*b+16]^=mul(ep[18],y)^mul(ep[26],cj(y)[8])
    np.bitwise_xor.at(g,s.T[1],sc(fw[s.T[0]],s.T[2]));w=np.zeros((s.ru*k,8),U);w[:s.nw//2]=sc(g[0:s.nw:2],0x121)^g[1:s.nw:2];c0=sc(g[s.nw],256)
    w[s.pc:s.pc+272*ns]=np.concatenate([mul(ep[q],Y[J[q]][-8*ns:]) for q in range(34)]);w=np.concatenate([w.reshape(-1,k,8),wq]);s.w,s.r=w,r
    a=list(range(S));P=[]
    for i in range(s.l):x=int.from_bytes(co[2][6*i:6*i+4],'little');j=i+(x*(S-i)>>32);a[i],a[j]=a[j],a[i];P.append(a[i]<<s.lv|int.from_bytes(co[2][6*i+4:6*i+6],'little')%(1<<s.lv))
    P.sort();nR=s.eta*(s.d+1);p0=16+-(-nR//8)*8;t0=p0+8*q3*ns;NS=31<<51;po=s.po//2;L={'rt':(NS|5<<40,po+32*S),'m2':(NS|6<<40|2,t0+8*(4*ns-1)),'m3':(NS|6<<40|3,16+8*s.A)};E=[];Z8=np.zeros(8,U);pk=lambda c:mul(c[:,None],KA).reshape(-1,8)
    E.append(([('m2',p0+8*q3*i,pk(de[:,i])) for i in range(ns)],c0,('m3',16+8*(k-1),8),'T3'))
    def link(a,b,offs,sel,n=32):  # out of a = the words of b picked by 0/1 weights
        for j in range(0,n,8):E.append(([(a+'>',j,KA)]+[(b,o+j,KA*0) for o in offs if o!=sel],Z8,(b,sel+j,8),'link'))
    z=np.array(P)+32;Lg=lagB(OM[:k],OM[z])
    for n,p in enumerate(P):
        c='c%d'%n;L[c]=(28<<51,16+s.nr);N=np.ones(128,U)
        for b in range(7):m=np.arange(128)>>b&1>0;N[m]=bm(N[m],OM[z[n]>>b])
        v=pk(up(N[:s.A]));E.append(([('m3',16,v),(c,16,X(sc(w,Lg[n]),1)),(c,8+s.rows,sc(KA,N[k]))],Z8,(c,16+s.rows,8),'T4V'))
        for e in range(0,s.eta,8):
            m=min(8,s.eta-e);E.append(([('m2',16+i*s.eta+e,sc(KA[:m],N[i])) for i in range(s.d+1)]+[(c,16,np.array([np.pad(Ga[e+i:e+i+m],(0,8-m)) for i in range(s.rows+8)]))],Z8,(c,24+s.rows+e,m),'T4R'))
        for b in range(s.lv):y='n%d.%d'%(n,b);L[y]=(29<<51|b+1,64);link(c,y,(0,32),32*(p>>b&1));c=y
        link(c,'rt',range(po,po+32*S,32),po+32*(p>>s.lv))
    E0=[([],Z8,('m2',16+nR,p0-16-nR),'fixed')]*(p0>16+nR)
    for i in range(3):
        k_=l_='k%d'%i;L[k_]=(30<<51|i+1<<32|g_*(i==0)<<36,64);y=sy(d[i].ljust(64,b'\0'));link('m%d'%(i+1) if i else 'rt',k_,(),32)
        if i:link('k%d'%(i-1),k_,(),0)
        E0+=[([],sy(m_)[j:j+8],('m%d'%(i+1),j,8) if i else(k_,16+j,8),'fixed') for j in(0,8)]
        for j in range(0,s.dw//2,8):E.append(([(l_+'>',j,KA[:min(8,s.dw//2-j)])],y[j:j+8],None,'digest'))
    for n,(w_,c) in list(L.items()):  # zero fill, number, tag, pad: whole blocks of 68 symbols
        e=-(-(c+4)//68)*68;L[n]=(w_,e,c);y=np.pad(sy((w_|0x9f<<56).to_bytes(8,'little')),(0,8));f=2*(n[0]=='k' and s.b[int(n[1])]>0);E0+=[([],Z8,(n,j,min(8,e-4-j)),'fixed') for j in range(c,e-4,8)]+[([],y[f:f+8],(n,e-4+f,4-f),'fixed')]
    E=E0+E
    zc=cj(ze);hint=[[('m2',p0+8*(q3*i+q),pk(zc[j][3*i+(q+14)//16][None])) for i in range(ns) for q in range(34) if J[q]==j] for j in range(16)]
    T1=[('m2',t0+8*(ns*b+i),pk(ze[3*i+b][None])) for i in range(ns) for b in range(3)]+[('rt',0,pk(mul(ze[3*i+2],rho[i,:s.nk]))) for i in range(ns)]
    a=pk(lagL(OM[:ns],xi));T2=[[('m2',t0,a)],[('m2',t0+8*ns,a)],[('m2',t0+16*ns,pk(lagL(OM[:2*ns-1],xi)))]];return L,E,hint,T1,T2,P,rho,p0,t0
  def val(s,L,B,t):
    o=np.zeros(8,U)
    for n,f,c in t:
        if n not in B:B[n]=sy(h(B[n[:-1]].tobytes()))
        if c.any():o=o^X(sc(c,B[n][f:f+len(c)]))
    return o
  def expand(s,T,wire):
    L,E,_,_,_,P,rho,p0,t0=T;B={n:np.zeros(v[1],U) for n,v in L.items()};w=sy(wire);p=0;ns,q3,k=s.s,34,s.k
    def rd(n,f,c):
        nonlocal p;B[n][f:f+c or None]=w[p:p+c];p+=c
    rd('k0',0,16);rd('rt',0,s.po//2);rd('k0',-4,2*(s.b[0]>0));rd('m2',16,s.eta*(s.d+1))
    for i in range(ns):rd('m2',p0+8*q3*i,144);rd('m2',p0+8*q3*i+152,8*q3-152)
    rd('k1',-4,2*(s.b[1]>0));rd('m3',16,8*k-8);rd('m3',16+8*k,8*(s.A-k));rd('k2',-4,2*(s.b[2]>0))
    for n,x in enumerate(P):
        rd('c%d'%n,0,16+s.rows)
        for b in range(s.lv):rd('n%d.%d'%(n,b),32*(~x>>b&1),32)
    for i in range(s.S):
        if i not in[x>>s.lv for x in P]:rd('rt',s.po//2+32*i,32)
    assert p==len(w);q=B['m2'][p0:t0].reshape(ns,q3,8);e,f,v=[X([fr(q[:,i],J[i]) for i in range(34) if (i+14)//16==b]) for b in range(3)]
    q[:,18]=v^mul(e,f)^X(mul(rho[:,:s.nk],B['rt'][:8*s.nk].reshape(-1,8)),1);g=lagB(OM[:ns],OM[:2*ns-1]);B['m2'][t0:t0+32*ns-8]=np.concatenate([e,f,mul(X(sc(e,g),1),X(sc(f,g),1))]).ravel()
    for t,c,g,_ in E:
        if g:B[g[0]][g[1]:g[1]+g[2]]=(s.val(L,B,t)^c)[:g[2]]
    return {n:v for n,v in B.items() if n in L}
  def check(s,T,B,only=None):
    L,E,hint,T1,T2=T[:5];B=dict(B);bad=[]
    for t,c,g,nm in E:
        t=t+([(g[0],g[1],KA[:g[2]])] if g else[])
        if(not only or nm in only)and(s.val(L,B,t)^c).any():bad.append(nm)
    if(X([fr(s.val(L,B,t),j) for j,t in enumerate(hint)])^s.val(L,B,T1)).any():bad.append('T1')
    a,b,c=[s.val(L,B,t) for t in T2];return bad+['T2']*int((mul(a,b)^c).any())
if __name__=='__main__':
  TY={}
  for ln in open(sys.argv[1]):
    v=json.loads(ln);y=TY.setdefault(str(v['par']),None) or Ty(v['par'],bytes.fromhex(v['pid']),bytes.fromhex(v['hm']),v['b']);TY[str(v['par'])]=y;H=bytes.fromhex;T=y.tests(y.derive(H(v['x']),v['g'],H(v['stub'])));B=y.expand(T,H(v['wire']));
    if 'm2' in v:  # the prover's own strings
        for n in('m2','m3'):q=sy(H(v[n]));B[n][16:16+len(q)]=q
        for t,c,g,nm in T[1]:
            if g and nm!='T3':B[g[0]][g[1]:g[1]+g[2]]=(y.val(T[0],B,t)^c)[:g[2]]
        B={n:B[n] for n in T[0]}
    I=H(v['in']);z=G('zn',H(v['seed'])+H(v['pid'])+I[192:224],0);Ek=lambda k,n:Ls(AES.new(k,1).encrypt(b''.join(bytes([j&1,0,0,0,j>>1&1,0,0,0,j>>2]+[0]*7) for j in range(n))));Y=Ek(z,y.nz);Y[2,7]&=255 if y.nz==3 else 65535
    pc=all((Ek(I[64:96],7)[j]^X(mul(y.mu[j:j+3],Y))==B['rt'][8*j:8*j+8]).all() for j in range(y.nk))
    K=lambda k,a:TS.new(data=k.ljust(128,b'\0')+(31<<51|8<<40|a).to_bytes(7,'little'),domain=31).read(128);tk=G('tk',G('tn',H(v['seed'])+H(v['pid'])+I[192:224],0)+(y.ty+I[32:228]).ljust(256,b'\0'),0);pc&=all(K(tk,a)[b:b+32]==B[n][:16].tobytes() for n,a,b in[('k0',8192,0)]+[('c%d'%i,4096+p//4,32*(p&3)) for i,p in enumerate(T[5])])
    bad=y.check(T,B);print('pc,key,salts by libraries',pc,v['par'],'n',y.n,'ty',y.ty==H(v['ty']),'accept',not bad,'C++',v['ok'],sorted(set(bad)))
    if len(sys.argv)>2:
        L,E=T[:2];from collections import Counter;cn=Counter(e[3] for e in E);tm=Counter()
        for t,c,g,nm in E:tm[nm]+=sum(int(c.any(1).sum()) for _,_,c in t)+(g[2] if g else 0)
        print(' strings',len(L),'calls',sum(b[1]//68 for b in L.values()),[L[n][1]//68 for n in('c0','rt','m2','m3')],'data symbols',sum(b[2] for b in L.values()),'wire symbols',len(v['wire'])//4,'eqs',dict(cn),'nonzero terms',dict(tm),'hint terms',sum(len(c) for t in T[2] for _,_,c in t),'T1',sum(len(c) for _,_,c in T[3]),'T2',sum(len(t[0][2]) for t in T[4]))
        random.seed(1);a=b=0;n=int(sys.argv[2]);p0,t0=T[7:]
        for i in range(n):
            nm=random.choice(['k0','k1','m2','m3','rt',random.choice(list(L))]);D=dict(B);D[nm]=B[nm].copy();D[nm][random.randrange(len(D[nm]))]^=1<<random.randrange(16);a+=not y.check(T,D,('link','digest','fixed'))
            D=dict(B);nm,lo,hi=random.choice([('m2',16,p0-8),('m2',p0,t0),('m2',t0,t0+32*y.s-8),('m3',16,16+8*y.A),('c3',16,16+y.nr)]);D[nm]=B[nm].copy();D[nm][random.randrange(lo,hi)]^=1<<random.randrange(16);b+=not y.check(T,D,('T3','T4V','T4R'))
        print(' flips accepted: by links',a,'by field tests alone',b,'of',n)
