# Completeness of the wide front and of the history proof, on toy sizes over GF(2^16).
import random
P=0x1100b;EX=[0]*131070;LG=[0]*65536;x=1
for i in range(65535):
    EX[i]=EX[i+65535]=x;LG[x]=i;x<<=1
    if x>>16:x^=P
m=lambda a,b:EX[LG[a]+LG[b]] if a and b else 0
inv=lambda a:EX[65535-LG[a]]
pw=lambda a,k:(EX[LG[a]*k%65535] if a else int(k==0))
def S(it):
    s=0
    for t in it:s^=t
    return s
def M(*a):
    s=1
    for t in a:s=m(s,t)
    return s
def solve(A,b):
    n=len(A);A=[r[:]+[v] for r,v in zip(A,b)]
    for c in range(n):
        p=next(r for r in range(c,n) if A[r][c]);A[c],A[p]=A[p],A[c];q=inv(A[c][c]);A[c]=[m(q,t) for t in A[c]]
        for r in range(n):
            if r!=c and A[r][c]: f=A[r][c];A[r]=[t^m(f,u) for t,u in zip(A[r],A[c])]
    return [r[-1] for r in A]
def coef(f,d,basis=None):
    xs=list(range(2,d+3));h=solve([[basis(k,t) if basis else pw(t,k) for k in range(d+1)] for t in xs],[f(t) for t in xs])
    t=7777;assert S(m(h[k],basis(k,t) if basis else pw(t,k)) for k in range(d+1))==f(t),'degree'
    return h
beta=[1]
for i in range(1,8): beta.append(next(t for t in range(0,65536,2) if m(t,t)^t==beta[-1]))
om=lambda a:S(beta[i] for i in range(8) if a>>i&1)
def sg(j,t):
    for _ in range(j):t=m(t,t)^t
    return t
X=lambda p,t:M(*[sg(j,t) for j in range(8) if p>>j&1])
eq=lambda r,p:M(*[1^r[i]^(p>>i&1) for i in range(len(r))])
fold=lambda T,y:[T[2*i]^m(y,T[2*i]^T[2*i+1]) for i in range(len(T)//2)]
r=random.Random(4);co=lambda:r.randrange(2,65536)
G=[0]+[EX[257*i] for i in range(255)];tr=lambda a:S(pw(a,2**k) for k in range(8))
TR={a:tr(a) for a in G}
while 1:
    ph=r.sample(G,3);ph.append(1^S(ph));ps=[next((y for y in G if all(TR[M(y,ph[i],ph[j])]==int(n==i==j) for i in range(4) for j in range(i,4))),None) for n in range(4)]
    if None not in ps:break
def wide(bad):
    D,E=8,8 # points, (e,g)
    a=[[[r.randrange(2) for _ in range(E)] for n in range(4)] for d in range(D)];b=[[[r.randrange(2) for _ in range(E)] for n in range(4)] for d in range(D)]
    c=[[[a[d][n][e]&b[d][n][e] for e in range(E)] for n in range(4)] for d in range(D)]
    if bad:c[1][2][3]^=1
    pk=lambda t:[[S(m(ph[n],t[d][n][e]) for n in range(4)) for e in range(E)] for d in range(D)]
    A,B,C=pk(a),pk(b),pk(c);Om=[[co() for e in range(E)] for d in range(D)];w=[co() for n in range(4)]
    v=[S(M(pw(Om[d][e],2**j),S(m(ps[n],pw(w[n],2**j)) for n in range(4)),m(A[d][e],B[d][e])^C[d][e]) for d in range(D) for e in range(E)) for j in range(7)]
    v.append(S(pw(v[j],2**(7-j)) for j in range(7)));g=co()
    Og=[[S(M(pw(g,j),pw(Om[d][e],2**j),S(m(ps[n],pw(w[n],2**j)) for n in range(4))) for j in range(8)) for e in range(E)] for d in range(D)]
    L=lambda d,z:m(sg(3,z),inv(z^om(d))) if z!=om(d) else 1
    at=lambda T,z:[S(m(L(d,z),T[d][e]) for d in range(D)) for e in range(E)]
    f=lambda z:S(m(o,m(p,q)^s) for o,p,q,s in zip(at(Og,z),at(A,z),at(B,z),at(C,z)))
    h=coef(f,21,X);h[7]=S(m(pw(g,j),v[j]) for j in range(8));z=co()
    if sg(3,z)==0:return 'barred'
    cc=S(m(h[p],X(p,z)) for p in range(22));T=[at(t,z) for t in(Og,A,B,C)]
    while len(T[0])>1:
        h=coef(lambda y:S(m(o,m(p,q)^s) for o,p,q,s in zip(*[fold(t,y) for t in T])),3);y=co()
        cc=h[0]^m(y,cc^h[2]^h[3])^m(pw(y,2),h[2])^m(pw(y,3),h[3]);T=[fold(t,y) for t in T]
    return m(m(T[1][0],T[2][0])^T[3][0],T[0][0])==cc
def hist(bad):
    N=4;Z=2 # lines; state (x<5,y<3 with last padded zero,z<2); W: 4 words x 8 bits = 32 bits a line
    idx=[(x,y,z) for x in range(5) for y in range(2) for z in range(Z)];Lm={k:r.sample(idx,3) for k in idx};RC={k:r.randrange(2) for k in idx}
    W=[[r.randrange(2) for _ in range(32)] for i in range(N)]
    lin=lambda s:{k:S(s[j] for j in Lm[k]) for k in idx}
    chi=lambda b,x,y,z:b[x,y,z]^m(1^b[(x+1)%5,y,z],b[(x+2)%5,y,z])
    def states(w):
        s=[{k:w[t] for t,k in enumerate(idx)}]
        for l in range(2):b=lin(s[-1]);s.append({k:chi(b,*k)^RC[k] for k in idx})
        return s
    # rows: p0: W20*(S2[k0]+W21)=W22 ; p1: 0=W23+W24' ; p2: sum_i W25 = pub ; p3: W26*W27=W28
    k0=idx[3];St=[states(w) for w in W]
    for i in range(N):
        W[i][22]=W[i][20]&(St[i][2][k0]^W[i][21]);W[i][23]=W[i+1][24] if i+1<N else 0;W[i][28]=W[i][26]&W[i][27]
    pub=S(w[25] for w in W)
    if bad:W[1][23]^=1
    ze=co();rr=[pw(ze,2**b) for b in range(4)];ri=rr[:2];v=m(eq(rr[2:],2),pub)
    T=lambda f:[f(i,p) for p in range(4) for i in range(N)]
    A=T(lambda i,p:[W[i][20],0,0,W[i][26]][p]);B=T(lambda i,p:[St[i][2][k0]^W[i][21],0,0,W[i][27]][p]);C=T(lambda i,p:[W[i][22],W[i][23],0,W[i][28]][p])
    T1=T(lambda i,p:m(eq(ri,i-1),inv(eq(ri,i))) if i else 0);C1=T(lambda i,p:W[i][24]*(p==1));T2=T(lambda i,p:inv(eq(ri,i)));C2=T(lambda i,p:W[i][25]*(p==2))
    tb=[A,B,C,T1,C1,T2,C2]
    def eqr(tb,rs,F,v):
        ys=[]
        for b in range(len(rs)):
            h=coef(lambda y:S(m(eq(rs[b+1:],j),F(*t)) for j,t in enumerate(zip(*[fold(q,y) for q in tb]))),2);y=co();ys.append(y)
            v^=S(m(pw(y,e)^rs[b],h[e]) for e in(1,2));tb=[fold(q,y) for q in tb]
        return [q[0] for q in tb],ys,v
    (a,b,c,t1,c1,t2,c2),ys,v=eqr(tb,rr,lambda a,b,c,t1,c1,t2,c2:m(a,b)^c^m(t1,c1)^m(t2,c2),v)
    g=co();v^=m(a,b)^m(g,a)^M(g,g,b);e=lambda p:eq(ys[2:],p);u=[0]*32;U={k:0 for k in idx}
    for j,wt in((20,m(g,e(0))),(26,m(g,e(3))),(21,M(g,g,e(0))),(27,M(g,g,e(3))),(22,e(0)),(23,e(1)),(28,e(3)),(24,m(t1,e(1))),(25,m(t2,e(2)))):u[j]^=wt
    U[k0]=M(g,g,e(0));pt=ys[:2];Y=beta[5]
    for l in(1,0):
        bs=[lin(St[i][l]) for i in range(N)];tb=[[bs[i][k] for i in range(N)] for k in idx]+[[S(m(u[j],W[i][j]) for j in range(32)) for i in range(N)]]
        def F(*t):
            d=dict(zip(idx,t));return S(m(U[k],chi(d,*k)^RC[k]) for k in idx)^t[-1]
        vals,pt,v=eqr(tb,pt,F,v);bb=dict(zip(idx,vals));g3=lambda d,x,y,z:d.get((x,y,z),0)
        l2=lambda t:[1^t,t];wz=[1^Y,Y];nodes=[0,1,Y]
        l3=lambda t:[M(*[m(t^nodes[q],inv(nodes[p]^nodes[q])) for q in range(3) if q!=p]) for p in range(3)]
        fz=lambda d,t,sc:{(x,y):S(M(l2(t)[z],inv(wz[z]) if sc else 1,g3(d,x,y,z)) for z in range(2)) for x in range(5) for y in range(3)}
        def val(Ud,bd,Rd,ks):return S(m(Ud[(x,)+k],bd[(x,)+k]^m(1^bd[((x+1)%5,)+k],bd[((x+2)%5,)+k])^Rd[(x,)+k]) for x in range(5) for k in ks)
        h=coef(lambda t:val(fz(U,t,1),fz(bb,t,0),fz(RC,t,0),[(y,) for y in range(3)]),3);y1=co();v^=S(m(pw(y1,q)^Y,h[q]) for q in(1,2,3))
        U1,b1,R1=fz(U,y1,1),fz(bb,y1,0),fz(RC,y1,0);fy=lambda d,t:{(x,):S(m(l3(t)[y],d[x,y]) for y in range(3)) for x in range(5)}
        h=coef(lambda t:val(fy(U1,t),fy(b1,t),fy(R1,t),[()]),6);y2=co();v^=S(m(pw(y2,q)^1^pw(Y,q),h[q]) for q in range(1,7))
        bx=fy(b1,y2);g=co();v^=val(fy(U1,y2),bx,fy(R1,y2),[()])^S(m(pw(g,x+1),bx[x,]) for x in range(5))
        U={k:0 for k in idx}
        for (x,y,z) in idx:
            for j in Lm[x,y,z]:U[j]^=M(pw(g,x+1),l3(y2)[y],l2(y1)[z])
    for t,k in enumerate(idx):u[t]^=U[k]
    wb=[S(m(eq(pt,i),W[i][j]) for i in range(N)) for j in range(32)];xs=[]
    while len(u)>1:
        h=coef(lambda y:S(m(p,q) for p,q in zip(fold(u,y),fold(wb,y))),2);y=co();xs.append(y);v=h[0]^m(y,v^h[2])^M(y,y,h[2]);u,wb=fold(u,y),fold(wb,y)
    w=wb[0];ok=v==m(u[0],w);xp=xs[:2];xi=xs[2:]+pt;xb=[m(t,inv(1^t)) for t in xi];mon=lambda ts,J:M(*[ts[b] for b in range(len(ts)) if J>>b&1])
    s=[S(m(mon(xb,J),W[J>>3][c+4*(J&7)]) for J in range(32)) for c in range(4)];ok&=w==m(M(*[1^t for t in xi]),S(m(eq(xp,c),s[c]) for c in range(4)))
    ec=[1,beta[1],beta[2],m(beta[1],beta[2])];sv=co();v=S(m(pw(sv,2**k),S(m(ec[c],pw(s[c],2**k)) for c in range(4))) for k in range(4))
    f=[S(m(ec[c],W[J>>3][c+4*(J&7)]) for c in range(4)) for J in range(32)];wt=[S(m(pw(sv,2**k),pw(mon(xb,J),2**k)) for k in range(4)) for J in range(32)]
    ys=[];pts=[]
    for b in range(5):
        if b==2:
            for j in range(2):
                Pn,lam=om(r.randrange(64)),co();pts.append((lam,Pn));v^=m(lam,S(m(f[I],X(I,Pn)) for I in range(8)));wt=[wt[I]^m(lam,X(I,Pn)) for I in range(8)]
            f2=f[:]
        h0=S(m(wt[2*i+1],f[2*i]) for i in range(len(f)//2));h2=S(m(wt[2*i],f[2*i+1]) for i in range(len(f)//2));y=co();ys.append(y)
        v=h0^m(y,v)^M(y,y,h2);wt=[m(y,wt[2*i])^wt[2*i+1] for i in range(len(f)//2)];f=[f[2*i]^m(y,f[2*i+1]) for i in range(len(f)//2)]
    end=S(m(pw(sv,2**k),M(*[pw(xb[b],2**k)^ys[b] for b in range(5)])) for k in range(4))^S(m(lam,M(*[sg(b,Pn)^ys[2+b] for b in range(3)])) for lam,Pn in pts)
    return ok and v==m(S(m(f2[I],mon(ys[2:],I)) for I in range(8)),end)
import collections
for nm,fn,n in(('wide',wide,60),('history',hist,200)):
    print(nm,'valid',dict(collections.Counter(fn(0) for _ in range(n))),'control (one bit off)',dict(collections.Counter(fn(1) for _ in range(n//4))))
