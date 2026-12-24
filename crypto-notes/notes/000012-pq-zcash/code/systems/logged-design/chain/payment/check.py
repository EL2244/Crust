# check.py ser stm stub wire [flips] : unpack, Derive, Check and Tie of the payment proof in plain numpy with library hashes; shares only the tables (.ser) with the C code
import numpy as np,sys,os,struct,random;from hashlib import blake2b;from Crypto.Hash import TurboSHAKE256 as TS
U=np.uint16;xr=lambda a,ax=0:np.bitwise_xor.reduce(a,axis=ax);le=lambda v,n=8:int(v).to_bytes(n,'little');num=lambda s:int.from_bytes(s,'little');u64=lambda *a:b''.join(map(le,a));xo=lambda a,b:bytes(x^y for x,y in zip(a,b))
hl=lambda t,d,w:TS.new(data=d+bytes(-(len(d)+8)%136)+le(w|t<<51,7),domain=0x1F).read(64);sub=lambda k,d,w=0:hl(31,d,k<<40|w)
def Gr(role,d,n=32,a=1):   # 128-byte calls: oracle | flags (1 first, 2 last) | first length | 0 | place 4 | role or link 40 | data 80
    a=4 if role=='q' else a;r=(len(d)-1)%80+1 if d else 0;x=[d[:r]]+[d[i:i+80] for i in range(r,len(d),80)];c=('pq logged G '+role).ljust(40).encode();B=lambda i,f,j:blake2b((bytes([a,f|(i==0),r*(i==0),0])+le(j,4)+c+x[i]).ljust(128,b'\0')).digest()
    for i in range(len(x)-1):c=B(i,0,i)[:40]
    return b''.join(B(len(x)-1,2,j) for j in range(-(-n//64)))[:n]
def name(y):v=num(hl(12,y,0)[:32]);return le(v&-2|~v>>1&1,32)
def g8(a,b):
    r=0
    while b: r^=a*(b&1); a<<=1; a^=0x11b*(a>>8); b>>=1
    return r
def bs(a,b): z=g8(a>>8,b>>8); return g8(a&255,b&255)^z|(g8(a&255,b>>8)^g8(a>>8,b&255)^g8(0x21,z))<<8
for g in range(256,999):
    t=[bs(1<<i,g) for i in range(16)]; lo=[0]; hi=[0]
    for i in range(8): lo+=[x^t[i] for x in lo]; hi+=[x^t[8+i] for x in hi]
    e=[1]
    while len(e)<65536 and (len(e)<2 or e[-1]!=1): e.append(lo[e[-1]&255]^hi[e[-1]>>8])
    if len(e)==65536 and e[-1]==1: break
EX=np.array(e[:-1]*2+[0]*140000,U); LG=np.zeros(65536,np.int32); LG[EX[:65535]]=np.arange(65535); LG[0]=131072
bm=lambda a,b:EX[LG[a]+LG[b]]
def mt(c):      # times the top generator of the subfield
    n=c.shape[-1]//2; return np.concatenate([c[...,n:],c[...,:n]^mt(c[...,n:])],-1) if n else bm(c,U(256))
def M(a,b,*r):
    if r: return M(M(a,b),*r)
    n=a.shape[-1]//2
    if not n: return bm(a,b)
    p,q=M(a[...,:n],b[...,:n]),M(a[...,n:],b[...,n:]); return np.concatenate([p^q,M(a[...,:n]^a[...,n:],b[...,:n]^b[...,n:])^p^q^mt(q)],-1)
K=lambda b:np.frombuffer(b,U).reshape(-1,8); ki=lambda x:K(le(x,16))[0]; ONE=ki(1); dot=lambda a,b:xr(M(a,b)); kb=lambda a:np.pad(np.asarray(a,U)[...,None],[(0,0)]*np.ndim(a)+[(0,7)])
al_=np.arange(65536).astype(U); sq=bm(al_,al_)^al_; WB=np.zeros(1,U); c=1
for i in range(16):
    WB=np.concatenate([WB,WB^U(c)])
    if i<15: c=int(np.nonzero(sq==c)[0][0])
def xs(r,n,mul=M,one=ONE):      # X_j(r), j < n
    o=one[None]
    while len(o)<n: o=np.concatenate([o,mul(o,r)]); r=mul(r,r)^r
    return o[:n]
def inv(a):
    r=ONE
    for _ in range(127): a=M(a,a); r=M(r,a)
    return r
def lagr(r,m): n=M(xs(r,m+1)[m],inv(r^kb(WB[:m]))); return M(n,inv(xr(n)))      # vanishing polynomial over (r + a), scaled to sum 1
def binv(rows):      # inverse of a bit matrix given by rows
    n=len(rows); a=[x|1<<n+i for i,x in enumerate(rows)]
    for i in range(n):
        p=next(k for k in range(i,n) if a[k]>>i&1); a[i],a[p]=a[p],a[i]; a=[x^a[i] if k!=i and x>>i&1 else x for k,x in enumerate(a)]
    return [x>>n for x in a]
bits=lambda a:np.unpackbits(np.ascontiguousarray(a).view(np.uint8),axis=-1,bitorder='little')
RC=[0]*24; s_=1
for i in range(168): RC[i//7]|=(s_&1)<<(1<<i%7)-1; s_=s_<<1^(0x171 if s_&128 else 0)
RHO={(0,0):0}; x,y=1,0
for t in range(24): RHO[x,y]=(t+1)*(t+2)//2%64; x,y=y,(2*x+3*y)%5
def th(A): C=[xr(A[x::5]) for x in range(5)]; return np.array([A[i]^C[(i-1)%5]^np.roll(C[(i+1)%5],1,0) for i in range(25)])
def pr(A):
    B=A.copy()
    for (x,y),r in RHO.items(): B[y+5*((2*x+3*y)%5)]=np.roll(A[x+5*y],r,0)
    return B
def lin(A): return pr(th(A))
def lini(B):
    A=B.copy()
    for (x,y),r in RHO.items(): A[x+5*y]=np.roll(B[y+5*((2*x+3*y)%5)],-r,0)
    for _ in range(191): A=th(A)      # theta has order 192
    return A
n1=[i//5*5+(i+1)%5 for i in range(25)]; n2=[i//5*5+(i+2)%5 for i in range(25)]
chi=lambda B:B^M(B[n1]^ONE,B[n2]); pk=lambda A,l,o=0:xr(np.array([bm(A[i],U(1<<(i-o)%8)) for i in l])); p4=lambda A:[pk(A,range(g,min(g+8,25))) for g in(0,8,16,24)]
sq8=lambda A,o:xr(np.array([bm(A[o+i],U(g8(1<<i,1<<i))) for i in range(8)]))
def syms(x,sp,rc):
    a=x.copy()
    for j in range(3): a[0]^=rc[j]; a=chi(lin(a)) if j<2 else a
    X_=x^M(x[n1]^ONE,chi(x)[n2]); I=lini(X_); q=p4(I); s1,s2=sp[63],sp[62];z=0*q[0];b=p4(x)
    return p4(lin(a))+p4(X_)+q+[M(s1,q[0]^q[1]),M(s2,q[0]^pk(I,range(4,12),4)),M(s1,s2)^z]+[pk(a,range(*r)) for r in((0,2),(2,4),(4,8),(8,16),(16,17),(17,24),(24,25))]+[pk(M(x[:8],x[8:16]),range(8)),z,z,z,b[0]^M(sq8(x,0),b[1]),b[1]^M(sq8(x,8),b[0])]
mtab=lambda T,k:[num(M(ki(T['mu'][k//4*2]|T['mu'][k//4*2+1]<<64),ki(1<<j+64*(k&1))).tobytes())>>64*(k>>1&1)&2**64-1 for j in range(64)]   # a quarter of the product by hm_(k div 4)
def pvec(T,p,W):
    o=np.zeros((1664,8),U)
    for s,d,n,m in p:
        w=W[d:d+n];assert s+(1 if m==1 else n)<=1600
        if m==0:o[s:s+n]^=w
        elif m==1:o[s]^=xr(w)
        elif m==2:o[s:s+n-1]^=np.bitwise_xor.accumulate(w[::-1])[::-1][1:]
        else:assert 3<m<40 and n==64 and s%64==d%64==0 and len(W)==128;o[s:s+64]^=K(b''.join(le(x<<d,16) for x in mtab(T,m-4)))
    return o
def tabs(f):
    w=np.fromfile(f,np.uint64).tolist();p=[65];T={'pm':Gr('pm',open(f,'rb').read())}
    def rd(n,k=0):p[0]+=n*(k or 1);x=w[p[0]-n*(k or 1):p[0]];return [x[i:i+k] for i in range(0,n*k,k)] if k else x
    de,T['K'],be,T['NB'],kk,zl,tq,m3,T['WD'],ns,om,T['ne']=rd(12);T['GB']=rd(7);T['c']=rd(be,64);T['TN']=ns>>20&511;T['OM']=om&255
    assert (de,kk,zl%2**32,tq,m3,ns>>60,ns>>8&7)==(2**64-1,6496,7168,40+256,4*be+1,15,1),'shape'
    for k in'lx':T[k]=[rd(rd(1)[0],4) for _ in range(rd(1)[0])]
    for k,n,s in zip('TLCPER',rd(6),(7,6,11,8,7,5)):T[k]=rd(n,s)
    T['O']=rd(rd(1)[0],5);T['mu']=rd(24);fl,T['NPW'],md,sw,th,_=rd(6);assert (md,sw,th,fl&0x30ffff)==(640|0x1001b<<32,1024,20,0x300201);T.update(C6=fl>>16&1,SD=fl>>24&3,Rs=u64(*rd(27+8*T['TN'])),npub=rd(1)[0])
    g=[32*(4*h+s)+i for _,h,i,s,_ in T['O']];lv={32*(4*h+x[2])+x[1] for h in range(be) for x in T['T']+T['L'] if x[0] in T['c'][h]}|{32*(4*x[1]+x[4])+x[3] for x in T['E']}|{32*(4*x[0]+x[3])+x[2] for x in T['P']};T['g']=g+sorted(lv-set(g));assert T['NB']==1-len(T['g'])//-64;return T
def ustm(T,b):
    S=dict(zip('n K e p l pad fee vp vn'.split(),struct.unpack_from('<6I3Q',b)));o=48
    for k,n in zip('pid m a id al ap ty nx nr nf cm rt zid sl'.split(),(32,32,32,64,32,32,32,32,32,128,128,64,32,64)):S[k]=b[o:o+n];o+=n
    n=len(T['Rs']);S['R']=[b[o+n*f:o+n*f+n] for f in range(T['K'])];assert o+n*T['K']==len(b);S['N'],S['g']=S['pad']&4095,S['pad']>>12;S['c']=S['N']+1>>1;return S
def pubs(T,S):
    g=S['g'];return S['pid']+b'\0'+S['pid'][:31]+S['al']+S['id']+S['cm']+S['rt']+b''.join(le(x,16) for x in(S['e'],S['e']+1,S['fee'],S['l'],S['vp'],S['vn'],S['pad'],S['N']|(g-1)%S['c']<<12,(2**128-1)*(g==0),65535*(g==0)|(g>=num(S['sl']))<<16,0xffffffff*(g==0)))
def sane(T,S):
    ok=S['n']==2 and S['K']==T['K']>=S['e'] and S['p']<2 and S['N']>1 and S['g']<S['c'] and (not S['fee']|S['vp']|S['vn'] if S['g'] else S['fee']) and max(S['fee'],S['vp'],S['vn'])<2**51 and not S['vp']*S['vn'] and not S['pid'][31] and not any(S['cm'][62:64]+S['cm'][126:]) and all(r==T['Rs'] for r in S['R'][S['e']:]) and (S['p'] or not any(S['nf'][64:]))
    nr=Gr('nr',S['pid']);a=hl(24,bytes(32)+b'\xff'*96,0);d=hl(24,b'\xff'*128,0)
    for j in range(1,20):a,d=hl(25,a+d,j),hl(25,d+d,j)
    ok=ok and T['Rs']==(d+u64(0,1)+a).ljust(len(T['Rs']),b'\0') and u64(*T['mu'][:18])==Gr('hm',S['pid'],144,3) and min(S['c'],2)<=num(S['sl'])<=min(S['c'],16)
    for f,r in enumerate(S['R'][:S['e']]):n=num(r[72:80]);ok=ok and 0<n<=T['TN'] and r[:72]==T['Rs'][:72] and r[-136:-64]==le(f|1<<32|19<<40|n<<48,72);nr=Gr('nr',le(f,4)+nr+Gr('rec',r[-136:]+r[80:80+64*n]))
    return ok and nr==S['nr']
def ntt(a,inv):   # coefficients on X_j <-> values on the first len points, axis 0
    a=a.copy();n=len(a);m=n.bit_length()-1
    for k in range(m) if inv else range(m-1,-1,-1):
        b=a.reshape(n>>k+1,2,-1);t=WB[0:n>>k:2,None]
        if inv:b[:,1]^=b[:,0]
        b[:,0]^=bm(b[:,1],t)
        if not inv:b[:,1]^=b[:,0]
    return a
gf2=lambda a,W:np.packbits((a.astype(np.float32)@bits(W).astype(np.float32)).astype(np.int32).astype(np.uint8)&1,axis=-1,bitorder='little').view(U)   # bit rows times words
def check(T,stm,stub,wire,fast=0):
    S=ustm(T,stm);be=len(T['c']);m3=4*be+1;De=93+m3;n3=5*m3-4;ng=len(T['g']);WD,SD,C6,g=T['WD'],T['SD'],T['C6'],S['g'];bad=[];t=lambda k,v:v or bad.append(k);p=[0];PC=112
    def rd(n):p[0]+=n;return wire[p[0]-n:p[0]]
    key=rd(32);po=rd(128)+(rd(128) if S['p'] else bytes(128));po+=rd(64)*2 if S['c']<2 else rd(128);po+=rd(16*T['NPW']-384-PC-8*C6)+bytes(8*C6)+rd(PC);m=[0]+[rd(n) for n in(10240,5056,2496,16*n3,16*(1624+De),14016)];no=struct.unpack('<7I',rd(28).ljust(28))
    sb=[[rd(64) if (g>>h^1)<<h<S['c'] else bytes(64) for h in range(SD)] for i in range(7)];cw=[(rd(126)+bytes(2),rd(2*ng),rd(16),rd(640)) for q in range(40)];un=[rd(64) for q in range(24)]
    if p[0]!=len(wire) or len(stub)!=7*WD:return ['len']
    t('stm',sane(T,S));d=[stub[WD*i:WD*i+WD] for i in range(7)];lk=bytes(32);rho=[]
    for i,b in enumerate(T['GB']):r=Gr('q',S['ty']+S['nx']+S['nr']+lk+b''.join(x.ljust(60,b'\0')+le(g>>SD|j+1<<24,4) for j,x in enumerate(d[:i+1])),64+max(20480,7696+T['ne']//64*16));t('ground',num(r[:4])%2**b==0);lk=r[32:64];rho.append(r[64:])
    y=struct.unpack_from('<64I',rho[6]);pe=list(range(64));off=[]
    for i in range(24):j=i+(y[40+i]*(64-i)>>32);off.append(pe[j]);pe[j]=pe[i]
    st=[s for s in range(64) if s not in off];lo=[v>>22 for v in y[:40]];xq=1024*np.array(st)+lo;top=dict(zip(sorted(off),un))
    for q,(a,b,s,w) in enumerate(cw):
        y=hl(28,a[:16]+s+a[16:]+b+bytes(-len(b)%8),0)
        for j in range(10):z=w[64*j:64*j+64];y=hl(29,z+y if lo[q]>>j&1 else y+z,j+1)
        top[st[q]]=y
    for i in range(7):
        y=c=hl(30,c+sub(6,S['nx']+m[i],i+1) if i else key+S['nx']+po[:-PC]+sub(5,po[-PC:]+b''.join(top[s] for s in range(64))),i+1<<32|no[i]*(SD==0))
        for h,z in enumerate(sb[i]):y=sub(7,z+y if g>>h&1 else y+z,i+1<<34|h+1<<32|no[i]*(h==2))
        t('digest',y[:WD]==d[i])
    t('tie',[name(po[i:i+64]) for i in range(0,384,64) if S['p'] or i//128!=1]==[S['nf'][i:i+32] for i in range(0,64+64*S['p'],32)]+[S['a'],S['ap']])
    if bad and fast:return bad
    ZE=np.array([ki(1<<b) for b in range(128)]);C=K(rho[1]);al,kp,ph,et,de,ps=C[:64],C[68:84],C[128:192],C[192:224],C[224:480].reshape(8,32,8),C[480:];ga=M(C[64:68,None],ZE[::8]).reshape(64,8)
    r=[next((x for x in K(rho[i+2])[:4] if x[1:].any() or x[0] not in WB[:n]),None) for i,n in enumerate((64,32,m3))];te=next((x for x in K(rho[5])[1:5] if x[4:].any()),None)
    if any(x is None for x in r+[te]):return bad+['draw']
    La,Lb=lagr(r[0],64),lagr(r[1],32);e=kb(WB[:m3]);Lc=np.tile(ONE,(m3,1));dn=Lc.copy();xi=K(rho[5])[0]
    for j in range(m3):k=np.arange(m3)!=j;Lc[k]=M(Lc[k],r[2]^e[j]);dn[k]=M(dn[k],e[k]^e[j])
    Lc=M(Lc,inv(dn));P=[K(x) for x in m[2:5]];vm=K(m[5]);v0=vm[1624:];v=np.concatenate([vm[64:1624],vm[21:61],vm[:21],0*vm[:40],vm[61:64]]);cl=np.array(T['c']);GG=np.concatenate([bm(ga,U(1<<u)) for u in range(8)]);dk=lambda c,to,pl,sh=0:M(de[c,to],kp[pl],ZE[sh])
    lam=lambda e:M(ph[e&63],ps[e>>6]);gd=lambda b:gf2(bits(np.frombuffer(b,np.uint8)).reshape(-1,512),GG);A0=[xr(M(xr(al[None]*(cl==c)[...,None],1),et[:be])) for c in range(8)];aL=M(al,La)
    A1=np.array([[xr(M(xr(aL[None]*(cl==c)[...,None],1),et[:be],Lc[s:4*be:4])) for s in range(4)] for c in range(8)]);y0=0*ONE;pu=pubs(T,S)
    for e in T['C']:y0^=M(dk(*e[:3]),gd(u64(*e[3:]))[0],A0[e[0]])
    y0^=dot(lam(np.array([e[0] for e in T['R']])),K(b''.join(u64(a,b) if k==0 else (pu,po)[k-1][16*i:16*i+16] for _,k,i,a,b in T['R'])))
    on=lambda p,n:xr(bm(p,xr(xs(WB[:n],len(p),bm,np.ones(n,U)),1)[:,None]))   # sum of p over the first n points
    t('1',(on(P[0],64)==y0).all());t('2',(on(P[1],32)==dot(P[0],xs(r[0],316))).all());t('2b',(on(P[2],m3)==dot(P[1],xs(r[1],156))).all())
    def acc(n,i,x):o=np.zeros((n,8),U);np.bitwise_xor.at(o,i,x);return o
    c,i,s,y,to,pl,sh=np.array(T['T']).T;WE=acc(28,y,M(A1[c,s],Lb[i],dk(c,to,pl,sh)));assert not WE[23:26].any();c,i,s,to,pl,q=np.array(T['L']).T;wl=acc(len(T['l']),q,M(A1[c,s],Lb[i],dk(c,to,pl)))
    e,h_,a,i,s,q,bp=np.array(T['E']).T;wx=acc(len(T['x']),q,M(lam(e),La[a],Lb[i],Lc[4*h_+s])*((bp==0)|S['p']).astype(U)[:,None]);AL=np.zeros((1664,8),U)
    for q,W,sc in((T['l'],GG,wl),(T['x'],ZE,wx)):
        for q,x in zip(q,sc):z=pvec(T,q,W);k=z.any(1);AL[k]^=M(z[k],x)
    h_,a,i,s,to,pl,bt,f=np.array(T['P']).T;TN=T['TN'];assert (bt==64).all() and (f%(TN+2)==2).all();w=acc(T['K'],f//(TN+2),M(aL[a],et[h_],Lb[i],Lc[4*h_+s],dk(cl[h_,a],to,pl)));e0,pd=gd(T['Rs'][80:144]+T['Rs'][:64])
    for x,R in zip(w,S['R']):n=min(TN,num(R[72:80]));AL[64:64+n]^=M(gd(R[80:80+64*n])^e0,x);AL[64+n:64+TN]^=M(e0^pd,x)
    for e,h_,i,s,f in T['O']:AL[1620]^=M(lam(e),dot(La[:16],ZE[16*f:16*f+16]),Lb[i],Lc[4*h_+s])
    rc=[xr(np.array([xr(Lc[s:4*be:4])*bits(np.frombuffer(le(RC[12+3*s+j]),np.uint8))[:,None] for s in range(4)])) for j in range(3)];ps_=[];pw=[]
    for i,n in enumerate((64,32,m3)):
        x=[ONE]
        for _ in range(5):x.append(M(x[-1],r[i]))
        pw+=x[1:];z=M(*[L[0] for j,L in enumerate((La,Lb,Lc)) if j!=i])
        for _ in range(n-1):ps_.append(z);z=M(z,x[5])
    t('3',(dot(P[2],xs(r[2],n3))==dot(WE,xr(M(np.array(syms(v[:1600].reshape(25,64,8),v[1600:],rc)),ga),1))^dot(AL,v)^dot(np.array(ps_),v0)).all())
    z=np.frombuffer(m[6],U);XT=xs(te,1752);t('4',(xr(XT*(z[3::4]&1)[:,None])==dot(vm[:1624],XT[:1624])^M(xi,dot(v0,XT[:De]))).all())
    if bad and fast:return bad
    XX=xs(WB[xq],7008,bm,np.ones(40,U));col=np.array([np.frombuffer(a+b+bytes(-len(b)%16),U) for a,b,_,_ in cw]);ns=col.shape[1];gm=np.zeros((ns,4,16,8),U);G_=np.array(T['g']);gm[64:64+ng]=M(M(Lb[G_&31],Lc[G_>>5])[:,None],La).reshape(ng,4,16,8)
    wd=M(np.array([Lc[-1],xi]+[M(xi,p) for p in pw])[:,None],ZE).reshape(-1,8);gm[62,3,0]=wd[0];wd[0]=0;gm[16:62,1:]=np.pad(wd,((0,32),(0,0))).reshape(46,3,16,8)
    ti=binv([num(y.tobytes()) for y in XT[:128]]);TQ=XX[::4];im=np.array([xr(TQ[:128]*bits(ki(y))[:,None]) for y in ti]);mth=TQ[128]^xr(im*bits(XT[128])[:,None])   # [zeta_b]_theta and m_theta at each point
    pm=lambda a,b:b and (a*(b&1))^pm(a<<1,b>>1);md=lambda a:a if a<16 else md(a^18<<a.bit_length()-5);Xp=[1,2,6,12];bt=binv([sum((md(pm(a,b))>>3)<<j for j,b in enumerate(Xp)) for a in Xp]);du=binv([sum((bs(1<<a,1<<b)&1)<<b for b in range(16)) for a in range(16)])
    eb=bm(np.array([xr(XX[:4]*np.array([b>>j&1 for j in range(4)],U)[:,None]) for b in bt])[:,None],np.array(du,U)[:,None]).reshape(64,40);R_=xr(bm(gf2(bits(gm.reshape(-1,8)),im).reshape(ns,64,40),eb),1);R_[8]=mth;n=len(T['O']);R_[64:64+n]^=bm(np.frombuffer(rho[5][128:128+2*n],U)[:,None],mth)
    Mc,a=K(rho[0])[:640],K(rho[0])[640:1280];Uh=col.reshape(40,-1,8);u=np.zeros((2048,41,8),U);u[:640,40]=Mc;u[640,40]=ONE;x=M(a,a);assert Uh.shape[1]<=256
    for e in range(2,Uh.shape[1]):x=M(x,a);u[:640,:40]^=M(x[:,None],Uh[:,e])   # exponent e + 1
    Sh=np.zeros((2048,1,8),U);Sh[384:1024,0]=K(rho[5][448:448+10240]);hi=ntt(M(ntt(u,0),ntt(Sh,0)),1)[1024:];ev=lambda c:xr(bm(c,XX[:len(c),:,None]));Mx=ev(u[:641,40:])
    if not Mx.any(1).all():return bad+['M']
    om=M(M(ev(hi[:,40:]),inv(Mx)),ev(u[:640,:40])^Uh[:,1]^ev(K(m[1])[:,None]))^ev(hi[:,:40]);t('5',(xr(bm(R_,col.T))^bm(mth,om[:,0])==xr(bm(z[:,None],XX))).all());return bad
if __name__=='__main__':
    A=sys.argv;T=tabs(A[1]);rb=lambda x:open(x,'rb').read();nf=int((A+[0])[5]);n=0;random.seed(1)
    J=[(lambda s,u,w,f=0:check(T,s,u,w,f),[rb(x) for x in A[2:5]])]
    for f,a in J:print(A[3],len(a[2]),'B, refused by',f(*a))
    for i in range(nf):f,a=random.choice(J);k=(2,2,1,0)[i%4];b=bytearray(a[k]);j=random.randrange(min(688,len(b)) if k==0 else len(b));b[j]^=1<<random.randrange(8);x=f(*a[:k],bytes(b),*a[k+1:],1);n+=not x;x or print('taken',k,j)
    print('flips taken',n,'of',nf)
    if nf:      # one flip in each number and each 16-byte word of the statement before its records. Check reads neither m nor zid: pay_stm derives m and nx from the form, zid enters nx, and the approval reads m
        f,a=J[0];o=0;w=[]
        for k,l in zip('n K e p l pad fee vp vn pid m a id al ap ty nx nr nf cm rt zid sl'.split(),(4,)*6+(8,)*3+(32,32,32,64,32,32,32,32,32,128,128,64,32,64)):w+=[(k,o+j,min(l,16)) for j in range(0,l,16)];o+=l
        def one(x):
            r=random.Random(x[1]);b=bytearray(a[0]);b[x[1]+r.randrange(x[2])]^=1<<r.randrange(8)
            try:return not f(bytes(b),*a[1:],1)
            except(ArithmeticError,IndexError,struct.error):return False
        y=[x[0] for x in w if one(x)];print('statement words flipped',len(w),'taken',len(y),'in',*sorted(set(y)))
