# toy of the lane scheme: l=13, k=4 lanes in GF(16), pieces of length k'=3, planted rows B'=s'A'+e'+lift/2, one prime, one linear prehash
from field import *
import sympy, hashlib
random.seed(3); rng=np.random.default_rng(3)
k=4;kp=3; om=EXP[273]; lanes=[pw(om,j) for j in range(1,k+1)]; be=[1<<i for i in range(12)]
Z=[1]
for a in lanes: Z=pmul(Z,[a,1])
def dv(p,z):
    p=p+[0]*max(0,len(z)-len(p)); q=[0]*(len(p)-len(z)+1)
    for i in range(len(q)-1,-1,-1):
        c=p[i+len(z)-1]; q[i]=c
        for j,y in enumerate(z): p[i+j]^=mul(c,y)
    return q,p[:len(z)-1]
Lag=[]
for a in lanes: q_,_=dv(Z,[a,1]); Lag.append(psc(inv(pev(q_,a)),q_))
itp=lambda v:[__import__('functools').reduce(lambda s,j:s^mul(v[j],Lag[j][i]),range(k),0) for i in range(k)]
XS=[x for x in range(1,NF) if x not in lanes]
def coords(b,t):
    R=[(b[i],1<<i) for i in range(e)]; piv=[]
    for v,m in R:
        for pv,pm_ in piv:
            if v^pv<v: v^=pv;m^=pm_
        piv.append((v,m)); piv.sort(reverse=True)
    m=0
    for pv,pm_ in piv:
        if t^pv<t: t^=pv;m^=pm_
    assert t==0; return m
NG=24;H=2*e+NG; IN=[list(range(e)),list(range(e,2*e))]; OUT=[list(range(H-e,H)),list(range(H-2*e,H-e))]
gates=[(random.sample(range(o),2),random.sample(range(o),2),o) for o in range(2*e,H)]
SEL=[[1,1,1,0],[1,0,1,0]]; sel=[itp(s) for s in SEL]
def trace(bad=None,badglue=False):
    W=[]
    for j in range(k):
        w=[random.getrandbits(1) for _ in range(2*e)]
        for r in(0,1):
            if j and SEL[r][j-1]: w[r*e:(r+1)*e]=[W[-1][s] for s in OUT[r]]
        if badglue and j==1: w[0]^=1
        for t,(A,B,o) in enumerate(gates): w.append(((w[A[0]]^w[A[1]])&(w[B[0]]^w[B[1]]))^(bad==(j,t)))
        W.append(w)
    return W
def cons(w,J2,add,ml,sc,S):
    R=[]
    for t0 in(0,e):
        r=sc(0,w[0])
        for i in range(e): A,B,o=gates[t0+i]; r=add(r,sc(1<<i,add(ml(add(w[A[0]],w[A[1]]),add(w[B[0]],w[B[1]])),w[o])))
        R.append(r)
    def pk(I):
        r=sc(0,w[0])
        for i,s in enumerate(I): r=add(r,sc(1<<i,w[s]))
        return r
    return R+[ml(S[r],add(J2[r],pk(OUT[r]))) for r in(0,1)] if J2 else R,[pk(I) for I in IN]
VQ,VJ=2,2; pos={}
for t in range(4):
    for v in range(VQ): pos['q',t,v]=len(pos)
for r in(0,1):
    for v in range(VJ): pos['j',r,v]=len(pos)
HR=len(pos)+2
def fams(rho,merged):
    F=[{pos['q',t,v]:rho[t] for t in range(4)} for v in range(VQ)]
    return F+([{pos['j',r,v]:rho[2+r] for r in(0,1)} for v in range(VJ)] if merged else [{pos['j',r,v]:rho[2+r]} for r in(0,1) for v in range(VJ)])
def De(W): # packed defects per lane
    o=[]
    for j in range(k):
        R,_=cons(W[j],None,lambda a,b:a^b,mul,mul,None)
        o.append(R+[ (unbits([W[j+1][s] for s in IN[r]])^unbits([W[j][s] for s in OUT[r]])) if SEL[r][j] else 0 for r in(0,1)])
    return o
dot=lambda a,b:__import__('functools').reduce(lambda s,p:s^mul(*p),zip(a,b),0)
def msg(W,Yb):
    w=[padd(itp([W[j][g] for j in range(k)]),pmul(Z,[dot(be,[Yb[i][g] for i in range(12)])])) for g in range(H)]
    _,J=cons(w,None,padd,pmul,psc,None); y2=[random.randrange(NF) for _ in range(HR)]; J2=[]
    for r in(0,1):
        p=[mul(c,pw(om,i)) for i,c in enumerate(J[r])]
        for v in range(VJ): p=padd(p,pmul(Z,[0]*(v*kp)+[mul(y2[pos['j',r,v]],pw(om,v*kp))]))
        J2.append(p)
    R,_=cons(w,J2,padd,pmul,psc,sel); U=[[0]*HR for _ in range(kp+1)]
    for key,P,V in [(('q',t),dv(R[t],Z)[0],VQ) for t in range(4)]+[(('j',r),J[r],VJ) for r in(0,1)]:
        P=P+[0]*(V*kp+1-len(P)); assert not any(P[V*kp+1:]); mu=[random.randrange(NF) for _ in range(V-1)]+[P[V*kp]]
        for v in range(V):
            for i in range(kp): U[i][pos[key+(v,)]]=P[v*kp+i]^(mu[v-1] if i==0 and v else 0)
            U[kp][pos[key+(v,)]]=mu[v]
    return w,U,y2
def alg(x,zw,z1,z2): # algebraic checks on parities
    zx=pev(Z,x); rd=lambda z,key,V,pt:mul(zx,dot([pw(pt,v*kp) for v in range(V)],[z[pos[key+(v,)]] for v in range(V)]))
    R,J=cons(zw,[rd(z2,('j',r),VJ,mul(om,x)) for r in(0,1)],lambda a,b:a^b,mul,mul,[pev(s,x) for s in sel])
    return [R[t]^mul(zx,rd(z1,('q',t),VQ,x)) for t in range(4)]+[J[r]^rd(z1,('j',r),VJ,x) for r in(0,1)]
# ---- lattice layer
Q=int(sympy.nextprime(2**40))
while sympy.n_order(Q,l)!=e: Q=int(sympy.nextprime(Q))
hf=(Q+1)//2; n=m0=6; nr=2; SC=2**18; D=18; Dr=6; O=object
ri=lambda *s:np.array([random.randrange(Q) for _ in range(int(np.prod(s)))],dtype=O).reshape(s)
sm=lambda s,*sh:np.rint(rng.normal(0,s,sh)).astype(np.int64).astype(O)
par=lambda s,p:(2*np.rint((rng.normal(0,s,np.shape(p))-p)/2).astype(np.int64)+p).astype(O)
cz=lambda v:(v+Q//2)%Q-Q//2; rnd=lambda T,d:(T%Q+(1<<d>>1))>>d
def rmv(M,u): return np.array([[sum(c)%Q for c in zip(*[rmul(a,b) for a,b in zip(row,u)])] for row in M],dtype=O)
def keys():
    A=ri(n,m0);S=sm(1,H,n);B=(S@A+sm(SC,H,m0))%Q; rho=[random.randrange(NF) for _ in range(4)]; A1=ri(nr,HR,e); F=fams(rho,False); s1=sm(1,len(F),nr,e); B1=[]
    for v,fm in enumerate(F): B1.append([(rmv([A1[:,c]],s1[v])[0]+sm(1,e)+hf*np.array([b*random.choice((1,-1)) for b in bits(fm.get(c,0))],dtype=O))%Q for c in range(HR)])
    K1=list(A1)+B1; M=(k+e)*(n+H)+(kp+3)*len(K1)*e
    return dict(K=np.vstack([A,B]),S=S,rho=rho,K1=K1,s1=s1,F=F,Bh=ri(8,M))
def coin(d):
    r=random.Random(d); g=np.random.default_rng(r.getrandbits(63)); x=r.choice(XS); b=be; iz=inv(pev(Z,x)); cs=[coords(b,mul(pev(L,x),iz)) for L in Lag]
    C=np.array([[r.choice((1,-1)) if c>>a&1 else r.choice((0,0,2,-2)) for c in cs] for a in range(e)],dtype=O)
    return x,b,C,[rcoin(g,mul(pw(x,i),iz),3.2) for i in range(kp+1)],[bits(mul(pw(mul(om,x),i),iz)) for i in range(kp+1)]
fold=lambda c,U,M:np.array([[int(a)+sum(t) for a,t in zip(M[g],zip(*[rmul(c[i],U[i][g]) for i in range(kp+1)]))] for g in range(len(M))],dtype=O)
dig=lambda key,m:hashlib.sha256(repr(list(key['Bh']@np.concatenate([m[0].ravel(),m[1].ravel()])%Q)).encode()).hexdigest()
def prove(key,W):
    Yb=rng.integers(0,2,(e,H)); w,U,y2=msg(W,Yb.tolist()); r=np.vstack([sm(2,k,m0),sm(12,e,m0)])
    T=r@key['K'].T; T[:,:n]+=sm(SC,k+e,n); T[:,n:]+=hf*par(2*SC,np.vstack([np.array(W),Yb]))
    Ul=[par(3 if i<=kp else 60,np.array([bits(a) for a in col])) for i,col in enumerate(U+[[0]*HR,y2])]
    m=(rnd(T,D),np.array([rnd(rmv(key['K1'],u)+sm(2,len(key['K1']),e),Dr) for u in Ul])); d=dig(key,m); x,b,C,c1,c2=coin(d)
    return m,d,(r[k:]+C@r[:k],fold(c1,Ul,Ul[kp+1]),fold(c2,Ul,Ul[kp+2]))
def check(key,m,d,rs,ranged):
    if dig(key,m)!=d: return False
    if ranged and (max(map(abs,cz(m[0]).ravel()))>Q>>D-1 or max(map(abs,cz(m[1]).ravel()))>Q>>Dr-1): return False
    x,b,C,c1,c2=coin(d); z,z1,z2=rs; T=m[0]<<D; T1=m[1]<<Dr; nu=T[k:]+C@T[:k]-z@key['K'].T; n0=cz(nu[:,:n]); v=cz(2*nu[:,n:])
    if abs(z).max()>99 or abs(n0).max()>40*SC or abs(v).max()>80*SC: return False
    for c,zz,M in((c1,z1,kp+1),(c2,z2,kp+2)):
        if abs(zz).max()>999 or abs(cz(fold(c,T1,T1[M])-rmv(key['K1'],zz))).max()>9999: return False
    zx=pev(Z,x); return not any(alg(x,[mul(zx,dot(b,[int(t)%2 for t in v[:,g]])) for g in range(H)],[unbits(t) for t in z1],[unbits(t) for t in z2]))
ext=lambda key,m:(cz(2*((m[0][:k,n:]<<D)-(m[0][:k,:n]<<D)@key['S'].T))%2).tolist()
ok=ex=vw=fa=0
for t in range(10):
    key=keys(); W=trace(); m,d,rs=prove(key,W); ok+=check(key,m,d,rs,True); ex+=ext(key,m)==W
    x,b,C,c1,c2=coin(d); T1=m[1]<<Dr; L=fold(c1,T1,T1[kp+1])
    vw+=all(unbits(cz(2*(L[nr+v]-rmv([L[:nr]],key['s1'][v])[0])))==dot(fm.values(),[unbits(rs[1][c]) for c in fm]) for v,fm in enumerate(key['F']))
    for bad in(dict(bad=(1,5)),dict(badglue=True)): fa+=check(key,*prove(key,trace(**bad)),True)
print("honest",ok,"extract",ex,"planted reading = rho.z'",vw,"/10; false gate/glue accepted",fa,"/20")
# forger without td: fix the digest, see the coin, simulate, solve Bh m = y0 over F_Q in 8 column cells
def solve(A,y):
    A=[list(r)+[t] for r,t in zip(A,y)]; N=len(A)
    for i in range(N):
        p=next(r for r in range(i,N) if A[r][i]%Q); A[i],A[p]=A[p],A[i]; iv=pow(A[i][i],-1,Q); A[i]=[a*iv%Q for a in A[i]]
        for r in range(N):
            if r!=i: c=A[r][i]; A[r]=[(a-c*b)%Q for a,b in zip(A[r],A[i])]
    return [r[-1] for r in A]
a0=a1=nw=0
for t in range(10):
    key=keys(); y0=ri(8); d=hashlib.sha256(repr(list(y0)).encode()).hexdigest(); x,b,C,c1,c2=coin(d); zx=pev(Z,x)
    p=rng.integers(0,2,(e,H)); zw=[mul(zx,dot(b,p[:,g].tolist())) for g in range(H)]; z1=[0]*HR; z2=[random.randrange(NF) for _ in range(HR)]
    r=alg(x,zw,z1,z2)
    for i in range(4): z1[pos['q',i,0]]=mul(r[i],inv(mul(zx,zx)))
    for i in(0,1): z1[pos['j',i,0]]=mul(r[4+i],inv(zx))
    Z1=par(60,np.array([bits(a) for a in z1])); Z2=par(60,np.array([bits(a) for a in z2])); z=sm(12,e,m0)
    T1=[ri(len(key['K1']),e)>>Dr<<Dr for _ in range(kp+1)]; z0=np.zeros((len(key['K1']),e),dtype=O)
    m1=np.array([a>>Dr for a in T1]+[rnd(rmv(key['K1'],zz)-fold(c,T1,z0),Dr) for c,zz in((c1,Z1),(c2,Z2))])
    iD=pow(2**D,-1,Q); base=z@key['K'].T; base[:,n:]+=hf*p.astype(O)
    mk=lambda Tc:np.vstack([Tc,(base*iD-C@Tc)%Q]); hv=lambda Tc:key['Bh']@np.concatenate([mk(Tc).ravel(),m1.ravel()])%Q
    Tc=ri(k,n+H)>>D; h0=hv(Tc); cols=[]
    for i in range(8): T2=Tc.copy(); T2[0,i]+=1; cols.append((hv(T2)-h0)%Q)
    s=solve(np.array(cols).T,(y0-h0)%Q)
    for i in range(8): Tc[0,i]=(Tc[0,i]+s[i])%Q
    m=(mk(Tc),m1); a0+=check(key,m,d,(z,Z1,Z2),False); a1+=check(key,m,d,(z,Z1,Z2),True); nw+=any(map(any,De(ext(key,m))))
print("no norm on m: forged",a0,"/10 (Ext no witness",nw,"); with norm",a1,"/10")
# unbounded adaptive cheater bound only by the planted readings: F-linear solvability per x
def rank(M):
    M=[r[:] for r in M]; rk=0
    for c in range(len(M[0])):
        p=next((r for r in range(rk,len(M)) if M[r][c]),None)
        if p is None: continue
        M[rk],M[p]=M[p],M[rk]; iv=inv(M[rk][c]); M[rk]=psc(iv,M[rk])
        for r in range(rk+1,len(M)):
            if M[r][c]: M[r]=padd(M[r],psc(M[r][c],M[rk]))
        rk+=1
    return rk
def dens(W,rho,merged,xs,tune=None):
    w,U,y2=msg(W,rng.integers(0,2,(e,H)).tolist()); y1=[0]*HR; F=fams(rho,merged)
    def res(x):
        iz=inv(pev(Z,x)); z1=[y1[g]^dot([mul(pw(x,i),iz) for i in range(kp+1)],[u[g] for u in U]) for g in range(HR)]; z2=[y2[g]^dot([mul(pw(mul(om,x),i),iz) for i in range(kp+1)],[u[g] for u in U]) for g in range(HR)]
        return [pev(p,x) for p in w],z1,z2
    if tune: # best quotient: all columns AND mask parities of row 0
        fr=[(U[i],pos['q',0,v],lambda x,i=i,v=v:mul(pev(Z,x),pw(x,v*kp+i))) for v in range(VQ) for i in range(kp+1) if i<kp or v==VQ-1]+[(y1,pos['q',0,VQ-1],lambda x:mul(pw(pev(Z,x),2),pw(x,(VQ-1)*kp)))]
        pts=tune[:len(fr)]; M=[[mul(rho[0],g(x)) for _,_,g in fr]+[dot(rho,alg(x,*res(x))[:4])] for x in pts]; N=len(M)
        for i in range(N):
            p=next(r for r in range(i,N) if M[r][i]); M[i],M[p]=M[p],M[i]; M[i]=psc(inv(M[i][i]),M[i])
            for r in range(N):
                if r!=i and M[r][i]: M[r]=padd(M[r],psc(M[r][i],M[i]))
        for (arr,ix,_),r in zip(fr,M): arr[ix]^=r[-1]
    c=0
    for x in xs:
        zw,z1,z2=res(x); r0=alg(x,zw,z1,z2); col=[]
        for s in range(2*HR):
            a,b_=z1[:],z2[:]; (a if s<HR else b_)[s%HR]^=1; col.append(padd(alg(x,zw,a,b_),r0)+[fm.get(s,0) for fm in F]+[fm.get(s-HR,0) for fm in F])
        A=[list(r) for r in zip(*col)]; c+=rank(A)==rank([r+[t] for r,t in zip(A,r0+[0]*(2*len(F)))])
    return c
rho=[random.randrange(1,NF) for _ in range(4)]; xs=random.sample(XS,150)
for nm,bad in(("gate",dict(bad=(1,5))),("glue",dict(badglue=True))):
    W=trace(**bad); print("unbounded prover,",nm,"defect detected",any(dot(rho,d_) for d_ in De(W)),"one family per selector: passes",dens(W,rho,False,xs,tune=xs),"of 150 (8 tuned; degree bound",4*k,") ; two selectors in one family:",dens(W,rho,True,xs))
# naming among N leaves with one rho
N=256;TT=4000;h1=h2=0
for _ in range(TT):
    rho=[random.randrange(NF) for _ in range(2)]; Ds=[[1,t] for t in random.sample(range(NF),N)]; hit=[dot(rho,d_)==0 for d_ in Ds]; h1+=hit[0]; h2+=any(hit)
print("rho-blind namer %.1e (1/F %.1e); namer reading False, N=256 distinct defects %.3f (N/F %.3f)"%(h1/TT,1/NF,h2/TT,N/NF))
# control: an F_2-basis does not detect defects in GF(4) cells
w3=EXP[1365]; t=mul(w3,1); d_=[w3^(t&1)]+[t>>i&1 for i in range(1,e)]
print("nonzero GF(4) defect",any(d_),"packed value",dot([1<<i for i in range(e)],d_))
