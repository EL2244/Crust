# checker.py tables stm stub body: Derive, Check and Tie in plain numpy; shares only the tables with libpay; h comes from prim.py
from relation import *
import numpy as np,sys,collections
TAG.update(cl=27,mn=28,dg=29); U=np.uint16; xr=lambda a,ax=0:np.bitwise_xor.reduce(a,axis=ax)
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
def syms(v,rc):
    x=v[1:]; a=x.copy()
    for j in range(3): a[0]^=rc[j]; a=chi(lin(a)) if j<2 else a
    X_=x^M(x[n1]^ONE,chi(x)[n2]); I=lini(X_); q=p4(I); s1,s2=v[0,63],v[0,62]
    return p4(lin(a))+p4(X_)+q+[M(s1,q[0]^q[1]),M(s2,q[0]^pk(I,range(4,12),4)),M(s1,s2)^0*q[0]]+[pk(a,range(*r)) for r in((0,2),(2,4),(4,8),(8,16),(16,17),(17,24),(24,25))]+[pk(M(x[:8],x[8:16]),range(8))]+(shs(v) if SHA else [])
SHA='SHA2' in ALG
def shs(v):      # the 27 symbols of the SHA-256 rows, word by word from the layout
    x=v[1:].reshape(50,32,8); z=0*x[0]; o=z^ONE; R=lambda a,n:np.roll(a,-n,0); sr=lambda a,n:np.concatenate([a[n:],z[:n]]); mj=lambda a,b,c:a^M(a^b,a^c); cs=lambda a,b,c:(a^b^c,np.concatenate([z[:1],mj(a,b,c)[:31]]))
    t3=lambda a,b,c:xr(np.array(cs(a,b,c)))^o; t4=lambda s,a,b,q:t3(*cs(a,b,s^o),q); P=lambda w:pk(np.array(list(w)+[z]*(len(w)&1)).reshape(-1,64,8),range((len(w)+1)//2)); lo=lambda w:[y if i%2==0 else z for i,y in enumerate(w)]
    pr_=[p for p in range(2,312) if all(p%q for q in range(2,p))]; cr=lambda n,r:r if r**3<=n<(r+1)**3 else cr(n,r+(1 if r**3<n else -1)); KK=[cr(p<<96,int(p**(1/3)*2**32))&0xffffffff for p in pr_]
    def add(a,b,t,at,car):      # many words at once: axis 0
        r=[];k=[]
        for i in range(32):
            if i in at: n=car[:,at.index(i)]; k.append(t^n); t=n
            r.append(a[:,i]^b[:,i]^t); t=mj(b[:,i],a[:,i],t)
        return np.stack(r,1),np.stack(k,1)
    w=lambda l,j:x[10*l+2*(j%5)+j//5]; A=[None,x[42],x[41],x[40]]+[w(2,j) for j in range(10)]; E=[x[46],x[45],x[44],x[43]]+[w(3,j) for j in range(9)]
    Tt=[t4(w(1,j),w(0,j),R(E[j+3],6)^R(E[j+3],11)^R(E[j+3],25),E[j+1]^M(E[j+3],E[j+2]^E[j+1])) for j in range(10)]; At=[t4(w(2,j),w(1,j),R(A[j+3],2)^R(A[j+3],13)^R(A[j+3],22),mj(A[j+3],A[j+2],A[j+1])) for j in range(10)]; Et={j:t3(A[j],w(1,j),E[j+4]^o) for j in range(1,9)}
    st=[(48+j//5,j%5) if j%5<3 else ((47,39)[j//5],j%5-3) for j in range(10)]+[(47,2),(39,2)]
    Z,k=add(np.array([w(0,j) for j in range(10)]+[E[4],A[9]]),np.array([E[j]^o for j in range(10)]+[w(1,0)^o,w(1,9)]),np.array([ONE]*11+[0*ONE]),list(range(3,31,3)),np.array([x[a][r:30:3] for a,r in st]))
    C={a:z.copy() for a in(48,49,47,39)}
    for (a,r),y in zip(st,k): C[a][r:30:3]=y
    il=lambda l:[l[j+h] for j in range(5) for h in(0,5)]; L0=il(Tt)+[Et[j] for j in(1,6,2,7,3,8)]; L1=il(At)+[Et[4],Et[5],C[48],C[49],C[47],C[39]]; q=[0,1,2,4,5,6,7,3]; cv=[x[40],x[41],x[42],x[49],x[43],x[44],x[45],x[46]]
    y=[P(L0),P(L1),P(il(Z)),P(list(x[40:47])+[Z[10]]),P([A[13],A[12],A[11],Z[11],E[12],E[11],E[10],A[10]]),P(lo(L0)),P(lo(L1)),P(lo(il(Z))[:8]),P([A[7],A[6],A[5],E[7],E[6],E[5],E[4],A[4]]),P([t3(cv[j],x[2*j+1],x[17+2*j]^o) for j in q]+[Z[10]^x[49]])]
    def t5(t): u,a=cs(R(x[t-2],17)^R(x[t-2],19)^sr(x[t-2],10),x[t-7],R(x[t-15],7)^R(x[t-15],18)^sr(x[t-15],3)); u,b=cs(u,x[t-16],x[t]^o); return t3(u,a,b)
    W=[t5(t+h) for t in range(16,28) for h in(0,12)]; wa=x[:16].copy(); wa[5,:16]=0; wa[6:9]=0; wa[9,16:]=0; h2=lambda a,b:np.concatenate([a[:16],b[16:]]); mx=lambda a,b:a^M(v[0,63],a^b)
    y+=[P(W[:16]),P(W[16:]),P(x[:16]),P(x[24:40]),P(wa),P([mx(x[6],x[10]),mx(x[7],x[11]),mx(x[8],x[12]),mx(h2(x[5],x[9]),h2(x[9],x[13]))])]; f=x.reshape(1600,8)
    for T in(0,1):
        ts=range(34,64) if T else range(34); ix=[[1280+64*t+b for b in(27,28,29,30,31,59,60,61,62)] if t<4 else [1280+64*((t-4)%5)+32*((t-4)%10//5)+(t-4)//10%3+3*m for m in range(9)] for t in ts]
        Z,k=add(np.array([x[t-24*T] for t in ts]),np.array([[ONE*(KK[t]>>i&1) for i in range(32)] for t in ts],U),np.zeros((len(ts),8),U),list(range(4,29,3)),f[np.array(ix)]); c=0*f; c[np.array(ix)]=k
        y+=([] if T else [P([a for t in range(4) for a in(Z[t],z)])])+[P(il(Z[4-4*T+10*r:])) for r in range(3)]+[P(c[1280:].reshape(10,32,8))]
    return y+[P([t3(x[j],x[32+j%4],x[16+j]^o) for j in range(16)]),P([x[36+j%4]^M(x[40,j//4],x[16+j]^x[36+j%4]) for j in range(16)])]
def pvec(p,W):      # weight of each entry I of a row under pattern p, W = weights of the equation's bits
    o=np.zeros((1664,8),U)
    for s,d,n,m in zip(*[iter(p)]*4):
        w=W[d:d+n]
        if m==0: o[s:s+n]^=w
        elif m==1: o[s]^=xr(w)
        else: o[s:s+n-1]^=np.bitwise_xor.accumulate(w[::-1])[::-1][1:]
    return np.roll(o,64,0)
def check(T,stm,stub,body):
    S=ustm(stm); be=13+KS//32; NB=be+1; m3=64 if be<16 else 128; De=93+m3; n3=5*m3-4; bad=[]; t=lambda k,v:v or bad.append(k)
    m=cut(body,0,17536,186368+5056,2496,16*n3,16*(1664+De),28672,24); o=sum(map(len,m)); w=90+128*be+576
    if len(body)!=o+128*w or len(stub)!=312: return ['len']
    d=cut(stub,0,*[52]*6); lk=bytes(32); rho=[]
    for i,b in enumerate((19,18,18,18,18,20)):
        r=Gr('q',stm[176:272]+lk+b''.join(x+bytes(11)+bytes([j+1]) for j,x in enumerate(d[:i+1])),64+(1024 if i else 16384+7*NB*128)); t('g',num(r[:4])%2**b==0); lk=r[32:64]; rho.append(r[64:])
    xq=512*np.arange(128)+(np.frombuffer(rho[5][:256],U)&511); col=[]; top=b''
    for q in range(128):
        c=body[o+q*w:o+q*w+w]; k=c[:90]+bytes(38)+c[90:-576]; col.append(np.frombuffer(k,U)); y=hl('cl',bytes(8).join(cut(k,0,*[128]*NB)),0)
        for j in range(9): z=c[w-576+64*j:][:64]; y=hl('mn',z+y if xq[q]>>j&1 else y+z,j+1)
        top+=y
    for i in range(6): c=hl('dg',c+m[i] if i else m[0]+top,num(m[6][4*i:4*i+4])|i+1<<32); t('d',c[:52]==d[i])
    bad+=tie(S,uport(m[0][32:])); C=K(rho[0][:16384]); al,ga,ph,et,de,ps=C[:64],C[64:128],C[128:192],C[192:224],C[224:480].reshape(8,32,8),C[480:]
    r=[next(x for x in K(rho[i+1]) if xs(x,n+1)[n].any()) for i,n in enumerate((64,32,m3))]; La,Lb,Lc=[lagr(x,n) for x,n in zip(r,(64,32,m3))]; xi=K(rho[4])[0]; te=next(x for x in K(rho[4])[1:] if x[4:].any())
    P=[K(m[1][186368:]),K(m[2]),K(m[3])]; v=K(m[4]); cl=np.array(T['c']); GG=np.concatenate([bm(ga,U(1<<u)) for u in range(8)]); ZE=np.array([ki(1<<b) for b in range(128)]); dk=lambda c,to,pl,sh=0:M(de[c,to],ZE[8*pl+sh])
    lam=lambda e:M(ph[e&63],ps[e>>6]); gd=lambda b:xr(GG*bits(np.frombuffer(b,np.uint8))[:,None]); A0=[xr(M(xr(al[None]*(cl==c)[...,None],1),et[:be])) for c in range(8)]; aL=M(al,La)
    A1=np.array([[xr(M(xr(aL[None]*(cl==c)[...,None],1),et[:be],Lc[s:4*be:4])) for s in range(4)] for c in range(8)]); y0=0*ONE
    for e in T['C']: y0^=M(dk(*e[:3]),gd(u64(*e[3:])),A0[e[0]])
    po=m[0][32:]; y0^=dot(lam(np.array([e[0] for e in T['R']])),K(b''.join(u64(a,b) if k==0 else u64(*T['w'][i]) if k==1 else po[16*i:16*i+16] for _,k,i,a,b in T['R'])))
    t('1',(P[0][63]==y0).all()); t('2',(P[1][31]==dot(P[0],xs(r[0],316))).all() and (P[2][m3-1]==dot(P[1],xs(r[1],156))).all())
    def acc(n,i,x): o=np.zeros((n,8),U); np.bitwise_xor.at(o,i,x); return o
    c,i,s,y,to,pl,sh=np.array(T['T']).T; WE=acc(50 if SHA else 23,y,M(A1[c,s],Lb[i],dk(c,to,pl,sh))); c,i,s,to,pl,p=np.array(T['L']).T; wl=acc(len(T['l']),p,M(A1[c,s],Lb[i],dk(c,to,pl)))
    e,h_,a,i,s,p,bp=np.array(T['E']).T; wx=acc(len(T['x']),p,M(lam(e),La[a],Lb[i],Lc[4*h_+s])*((bp==0)|S['p']).astype(U)[:,None]); AL=np.zeros((1664,8),U)
    for q,W,sc in((T['l'],GG,wl),(T['x'],ZE,wx)):
        for p,x in zip(q,sc): z=pvec(p,W); k=z.any(1); AL[k]^=M(z[k],x)
    h_,a,i,s,to,pl,bt,f=np.array(T['P']).T; AL^=acc(1664,(bt+64)%1664,M(aL[a],et[h_],Lb[i],Lc[4*h_+s],dk(cl[h_,a],to,pl),np.array([gd(X(x,RS)) for x in S['R']])[f])); t('H',not AL[:16].any())
    rc=np.zeros((3,64,8),U)
    for s in range(4):
        for hf in(0,1):
            x=M(xr(Lc[s:52:4]),xr(Lb[hf::2]))^(xr(Lc[52+s:4*be:4]) if hf else 0)
            for j in range(3): rc[j]^=x*bits(np.frombuffer(le(RC[12*hf+3*s+j]),np.uint8))[:,None]
    ps_=[]; pw=[]
    for i,n in enumerate((64,32,m3)):
        x=[ONE]
        for _ in range(5): x.append(M(x[-1],r[i]))
        pw+=x[1:]; z=M(*[L[0] for j,L in enumerate((La,Lb,Lc)) if j!=i])
        for _ in range(n-1): ps_.append(z); z=M(z,x[5])
    t('3',(dot(P[2],xs(r[2],n3))==dot(WE,xr(M(np.array(syms(v[:1664].reshape(26,64,8),rc)),ga),1))^dot(AL,v[:1664])^dot(np.array(ps_),v[1664:])).all())
    z=np.frombuffer(m[5],U); XT=xs(te,1792); t('4',(xr(XT*(z[7::8]&1)[:,None])==dot(v[:1664],XT[:1664])^M(xi,dot(v[1664:],XT[:De]))).all())
    g=np.frombuffer(m[1][:186368],U); g=np.concatenate([g[:53248].reshape(-1,4),g[53248:79872].reshape(-1,2),g[79872:,None]],1); x=WB[xq]; XX=xs(x,14336,bm,np.ones(128,U)); col=np.array(col); aa=np.frombuffer(rho[0][16384:],U).reshape(7,-1).copy()
    aa[:,:16]=0; aa[:,38:64]=0; aa[range(7),range(38,45)]=1; t('5g',all((xr(bm(g[:,p,None],XX[:13312]))==xr(bm(col,aa[p]),1)).all() for p in range(7)))
    ga_=np.zeros((NB,64,8,16,8),U); ga_[1:]=M(M(Lc[:4*be].reshape(be,2,1,2,8),Lb[:,None])[...,None,:],La).reshape(be,64,8,16,8)      # [block][i + 32(s >> 1)][4(s & 1) + (a >> 4)][a & 15]
    wd=M(np.array([Lc[-1],xi]+[M(xi,p) for p in pw])[:,None],ZE).reshape(-1,8); ga_[0,36,7,0]=wd[0]; wd[0]=0; ga_[0,16:36,1:]=np.pad(wd,((0,64),(0,0))).reshape(20,7,16,8)
    ti=binv([num(y.tobytes()) for y in XT[:128]]); TQ=XX[::8]; im=np.array([xr(TQ[:128]*bits(ki(y))[:,None]) for y in ti])      # [zeta_b]_theta at each T_q
    pm=lambda a,b:b and (a*(b&1))^pm(a<<1,b>>1); md=lambda a:a if a<256 else md(a^0x116<<a.bit_length()-9); Xp=[pm(pm((1,2)[p&1],(1,6)[p>>1&1]),(1,18)[p>>2]) for p in range(8)]
    bt=binv([sum((md(pm(a,b))>>7)<<j for j,b in enumerate(Xp)) for a in Xp]); du=binv([sum((bs(1<<a,1<<b)&1)<<b for b in range(16)) for a in range(16)])
    eb=bm(np.array([xr(XX[:8]*np.array([b>>j&1 for j in range(8)],U)[:,None]) for b in bt])[:,None],np.array(du,U)[:,None]).reshape(128,128); ib=bits(im).astype(np.float32); s=np.zeros(128,U)
    for k in range(NB):
        y=np.packbits((bits(ga_[k].reshape(-1,8)).astype(np.float32)@ib).astype(np.uint8)&1,axis=-1,bitorder='little').view(U); R_=xr(bm(y.reshape(64,128,128),eb),1)
        if not k: R_[37]=TQ[128]^xr(im*bits(XT[128])[:,None])
        s^=xr(bm(R_,col[:,64*k:64*k+64].T))
    t('5z',(s==xr(bm(z[:,None],XX))).all()); return bad
def tabs(f):
    T=collections.defaultdict(list)
    for l in open(f): l=l.split(); T[l[0]].append(list(map(int,l[1:])))
    return T
if __name__=='__main__': print(check(tabs(sys.argv[1]),*[open(a,'rb').read() for a in sys.argv[2:5]]))
