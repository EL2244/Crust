# checker.py tables stm stub body: Derive, Check and Tie in plain numpy; shares only the tables with libpay; h comes from prim.py
from relation import *
import numpy as np,sys,collections
# tags have five bits: the ledger's count up from 1, the proof's (column, node, digest) follow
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
    return p4(lin(a))+p4(X_)+q+[M(s1,q[0]^q[1]),M(s2,q[0]^pk(I,range(4,12),4)),M(s1,s2)^0*q[0]]+[pk(a,range(*r)) for r in((0,2),(2,4),(4,8),(8,16),(16,17),(17,24),(24,25))]+[pk(M(x[:8],x[8:16]),range(8))]
def pvec(p,W):      # weight of each entry I of a row under pattern p, W = weights of the equation's bits
    o=np.zeros((1664,8),U)
    for s,d,n,m in zip(*[iter(p)]*4):
        w=W[d:d+n]
        if m==0: o[s:s+n]^=w
        elif m==1: o[s]^=xr(w)
        elif m>3: assert n==64 and s%64==d%64==0 and len(W)==128; o[s:s+n]^=M(w,ki(MU[m-4]))      # own matrix, not the tables'
        else: o[s:s+n-1]^=np.bitwise_xor.accumulate(w[::-1])[::-1][1:]
    return np.roll(o,64,0)
GB=[18]*6+[20]
MM,TQ_,SWD=(int(os.environ.get(k,v)) for k,v in dict(MM=1679,TQ=62,SWD=1024).items()); NG=13313+MM
def check(T,stm,stub,body):
    S=ustm(stm); be=13+KS//32; NB=be+1; m3=64 if be<16 else 128; De=93+m3; n3=5*m3-4; bad=[]; t=lambda k,v:v or bad.append(k)
    m=cut(body,0,32+PL,4*NG,5056,2496,16*n3,16*(1664+De),28672,28); o=sum(map(len,m)); w=80+128*be+640
    if len(body)!=o+TQ_*w or len(stub)!=SB: return ['len']
    d=cut(stub,0,*[WD]*7); lk=bytes(32); rho=[]
    for i,b in enumerate(GB):
        r=Gr('q',stm[176:272]+lk+b''.join(x+bytes(63-WD)+bytes([j+1]) for j,x in enumerate(d[:i+1])),64+max(16384,16*MM+16)); t('g',num(r[:4])%2**b==0); lk=r[32:64]; rho.append(r[64:])
    lo=[y*SWD>>32 for y in struct.unpack_from('<%dI'%TQ_,rho[6])]; xq=SWD*np.arange(TQ_)+lo; col=[]; top=b''
    for q in range(TQ_):
        c=body[o+q*w:o+q*w+w]; k=c[:80]+bytes(48)+c[80:-640]; col.append(np.frombuffer(k,U)); y=hl('cl',bytes(8).join(cut(k,0,*[128]*NB)),0)
        for j in range(10): z=c[w-640+64*j:][:64]; y=hl('mn',z+y if lo[q]>>j&1 else y+z,j+1)
        top+=y
    for i in range(7): c=hl('dg',c+m[i] if i else m[0]+top,num(m[7][4*i:4*i+4])|i+1<<32); t('d',c[:WD]==d[i])
    bad+=tie(S,uport(m[0][32:])); C=K(rho[1][:16384]); al,ga,ph,et,de,ps=C[:64],C[64:128],C[128:192],C[192:224],C[224:480].reshape(8,32,8),C[480:]
    r=[next((x for x in K(rho[i+2])[:4] if xs(x,n+1)[n].any()),None) for i,n in enumerate((64,32,m3))]; te=next((x for x in K(rho[5])[1:5] if x[4:].any()),None)
    if any(x is None for x in r+[te]): return ['draw']
    La,Lb,Lc=[lagr(x,n) for x,n in zip(r,(64,32,m3))]; xi=K(rho[5])[0];
    P=[K(x) for x in m[2:5]]; v=K(m[5]); cl=np.array(T['c']); GG=np.concatenate([bm(ga,U(1<<u)) for u in range(8)]); ZE=np.array([ki(1<<b) for b in range(128)]); dk=lambda c,to,pl,sh=0:M(de[c,to],ZE[8*pl+sh])
    lam=lambda e:M(ph[e&63],ps[e>>6]); gd=lambda b:xr(GG*bits(np.frombuffer(b,np.uint8))[:,None]); A0=[xr(M(xr(al[None]*(cl==c)[...,None],1),et[:be])) for c in range(8)]; aL=M(al,La)
    A1=np.array([[xr(M(xr(aL[None]*(cl==c)[...,None],1),et[:be],Lc[s:4*be:4])) for s in range(4)] for c in range(8)]); y0=0*ONE
    for e in T['C']: y0^=M(dk(*e[:3]),gd(u64(*e[3:])),A0[e[0]])
    po=m[0][32:]; y0^=dot(lam(np.array([e[0] for e in T['R']])),K(b''.join(u64(a,b) if k==0 else u64(*T['w'][i]) if k==1 else po[16*i:16*i+16] for _,k,i,a,b in T['R'])))
    t('1',(P[0][63]==y0).all()); t('2',(P[1][31]==dot(P[0],xs(r[0],316))).all() and (P[2][m3-1]==dot(P[1],xs(r[1],156))).all())
    def acc(n,i,x): o=np.zeros((n,8),U); np.bitwise_xor.at(o,i,x); return o
    c,i,s,y,to,pl,sh=np.array(T['T']).T; WE=acc(23,y,M(A1[c,s],Lb[i],dk(c,to,pl,sh))); c,i,s,to,pl,p=np.array(T['L']).T; wl=acc(len(T['l']),p,M(A1[c,s],Lb[i],dk(c,to,pl)))
    e,h_,a,i,s,p,bp=np.array(T['E']).T; wx=acc(len(T['x']),p,M(lam(e),La[a],Lb[i],Lc[4*h_+s])*((bp==0)|S['p']).astype(U)[:,None]); AL=np.zeros((1664,8),U)
    for q,W,sc in((T['l'],GG,wl),(T['x'],ZE,wx)):
        for p,x in zip(q,sc): z=pvec(p,W); k=z.any(1); AL[k]^=M(z[k],x)
    h_,a,i,s,to,pl,bt,f=np.array(T['P']).T; AL^=acc(1664,(bt+64)%1664,M(aL[a],et[h_],Lb[i],Lc[4*h_+s],dk(cl[h_,a],to,pl),np.array([gd(X(x,RS)) for x in S['R']])[f])); t('H',not AL[:62].any()); t('M',tuple(T['M'][0])==(MU if RT==2 else (0,)*16) and [x[1:] for x in T['O']]==[[k//64,k&31,k>>4&2,k&7] for k in range(112*RT-112+16*KR)])
    for e,h_,i,s,f in T['O']: AL[16]^=M(lam(e),dot(La[:16],ZE[16*f:16*f+16]),Lb[i],Lc[4*h_+s])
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
    z=np.frombuffer(m[6],U); XT=xs(te,1792); t('4',(xr(XT*(z[7::8]&1)[:,None])==dot(v[:1664],XT[:1664])^M(xi,dot(v[1664:],XT[:De]))).all())
    g=np.frombuffer(m[1],U).reshape(-1,2); x=WB[xq]; XX=xs(x,max(NG,14336),bm,np.ones(TQ_,U)); col=np.array(col); u=np.frombuffer(rho[0][:16*MM+16],U).reshape(-1,4,2); pw_=[[0*u[:,0]+np.array([1,0],U)] for _ in range(3)]
    for j in range(3):
        for _ in range(15): pw_[j].append(M(pw_[j][-1],u[:,1+j]))
    fs=[i for i in range(64*NB) if i>63 or 15<i<38]; cf=np.array([M(u[:,0],pw_[0][i&15],pw_[1][i>>4&15],pw_[2][i>>8]) for i in fs])      # coefficients of alpha_i
    t('5g',not g[-1].any() and all((xr(bm(g,XX[:NG,q,None]))==xr(bm(xr(bm(cf,XX[:MM+1,q,None]),1),col[q,fs,None]))^col[q,38:40]).all() for q in range(TQ_))); aw=np.frombuffer(rho[5][128:128+2*len(T['O'])].ljust(128*be,b'\0'),U)
    ga_=np.zeros((NB,64,8,16,8),U); ga_[1:]=M(M(Lc[:4*be].reshape(be,2,1,2,8),Lb[:,None])[...,None,:],La).reshape(be,64,8,16,8)      # [block][i + 32(s >> 1)][4(s & 1) + (a >> 4)][a & 15]
    wd=M(np.array([Lc[-1],xi]+[M(xi,p) for p in pw])[:,None],ZE).reshape(-1,8); ga_[0,36,7,0]=wd[0]; wd[0]=0; ga_[0,16:36,1:]=np.pad(wd,((0,64),(0,0))).reshape(20,7,16,8)
    ti=binv([num(y.tobytes()) for y in XT[:128]]); TQ=XX[::8]; im=np.array([xr(TQ[:128]*bits(ki(y))[:,None]) for y in ti])      # [zeta_b]_theta at each T_q
    pm=lambda a,b:b and (a*(b&1))^pm(a<<1,b>>1); md=lambda a:a if a<256 else md(a^0x116<<a.bit_length()-9); Xp=[pm(pm((1,2)[p&1],(1,6)[p>>1&1]),(1,18)[p>>2]) for p in range(8)]
    bt=binv([sum((md(pm(a,b))>>7)<<j for j,b in enumerate(Xp)) for a in Xp]); du=binv([sum((bs(1<<a,1<<b)&1)<<b for b in range(16)) for a in range(16)])
    eb=bm(np.array([xr(XX[:8]*np.array([b>>j&1 for j in range(8)],U)[:,None]) for b in bt])[:,None],np.array(du,U)[:,None]).reshape(128,TQ_); ib=bits(im).astype(np.float32); s=np.zeros(TQ_,U); mth=TQ[128]^xr(im*bits(XT[128])[:,None])
    for k in range(NB):
        y=np.packbits((bits(ga_[k].reshape(-1,8)).astype(np.float32)@ib).astype(np.uint8)&1,axis=-1,bitorder='little').view(U); R_=xr(bm(y.reshape(64,128,TQ_),eb),1)
        if k: R_^=bm(aw[64*k-64:64*k,None],mth)
        else: R_[37]=mth
        s^=xr(bm(R_,col[:,64*k:64*k+64].T))
    t('5z',(s==xr(bm(z[:,None],XX[:14336]))).all()); return bad
def tabs(f):
    T=collections.defaultdict(list)
    for l in open(f): l=l.split(); T[l[0]].append(list(map(int,l[1:])))
    return T
if __name__=='__main__': print(check(tabs(sys.argv[1]),*[open(a,'rb').read() for a in sys.argv[2:5]]))
