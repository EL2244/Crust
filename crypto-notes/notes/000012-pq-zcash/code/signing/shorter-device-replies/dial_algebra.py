# dial_algebra.py: the algebra of the 22 kB proof, over the real fields at toy sizes, on S-boxes wired by random byte forms.
# A shape (P,m,s) has P sets of m gates (the page's four quarters of 528) and s points. ph(a,j) is the page's sigma^j(a).
# In Toy, port is the public commitment rk, wit builds the cells, send gives the parts and the tail, and br is the bracket that checks the relation.
import random
def mul(a,b):   # modulus x^128+x^7+x^2+x+1
    t=[0,a,a<<1,a<<1^a]; r=0; i=0
    while b: r^=t[b&3]<<i; b>>=2; i+=2
    for _ in(0,1): h=r>>128; r=r&(1<<128)-1^h^h<<1^h<<2^h<<7
    return r
def pw(a,e):
    r=1
    while e:
        if e&1:r=mul(r,a)
        a=mul(a,a);e>>=1
    return r
inv=lambda a:pw(a,2**128-2)
SQ=[[1<<i for i in range(128)]]
for _ in range(127): SQ.append([mul(x,x) for x in SQ[-1]])
def ph(a,j):
    T=SQ[j%128];r=0;i=0
    while a:
        if a&1:r^=T[i]
        a>>=1;i+=1
    return r
def X(it):
    r=0
    for x in it:r^=x
    return r
random.seed(1)
while 1:
    ga=pw(random.getrandbits(128),(2**128-1)//65535)
    if all(pw(ga,65535//p)!=1 for p in(3,5,17,257)):break
g=next(x for x in(pw(ga,257*i) for i in range(1,255)) if X(pw(x,e) for e in(8,4,3,1,0))==0)
E=[X(pw(g,i) for i in range(8) if b>>i&1) for b in range(256)]
y1=ga
while mul(y1,y1)^mul(E[0x21],y1)!=1:y1=mul(y1,ga)
sym=lambda t:E[t&255]^mul(E[t>>8],y1); c=inv(E[0x21])
LA=[E[x] for x in(5,254,127,90,120,89,219,110)]; Li=lambda v:X(mul(LA[j],ph(v,j)) for j in range(8)); LIN={Li(e):e for e in E}
AL=[mul(ph(c,j),ph(LA[(j+1)%8],7)^mul(y1,ph(LA[(j-1)%8],1))) for j in range(8)]; GA=[mul(ph(c,j),mul(y1,LA[j])) for j in range(8)]
tau=[random.getrandbits(128) for _ in range(16)]; rs=lambda:sym(random.getrandbits(16)); rl=lambda:random.getrandbits(128)
prod=lambda it,r=1:[r:=mul(r,x) for x in it] and r or r
def lag(P,y): return [mul(prod(y^b for b in P if b!=a),inv(prod(a^b for b in P if b!=a))) for a in P]
def rank(v):
    B={}
    for x in v:
        while x:
            h=x.bit_length()
            if h in B:x^=B[h]
            else:B[h]=x;break
    return len(B)
class Toy:
  def __init__(t,P,m,s,k,l,r=None):
    t.P,t.m,t.s,t.k,t.l=P,m,s,k,l;n=t.n=P*m;t.nw=n+4;t.q=m+8*s-1;t.J=[0,8]*P+list(range(16));t.v0=2*P
    fm=lambda u:{**{w:E[random.randrange(1,256)] for w in random.sample([*range(u),*range(n,n+4)],3)},-1:E[random.randrange(256)]}
    t.x=[fm(u) for u in range(n)];t.f=[[fm(n) for _ in range(16)] for _ in(0,1)];t.mu=[1,rl()]
    t.D=[sym(u) for u in range(n)];t.O=[sym(4096+i) for i in range(t.q)];t.pad=lambda p,a:t.nw//2+8*s*(p-(p>t.v0))+a;t.q0=t.nw//2+8*s*(2*P+15);t.nc=t.q0+t.q
    t.r=r or[rl() for _ in range(s)];t.G=[t.D[m*p:m*p+m] for p in range(P)]
    t.dz=[inv(prod(a^b for b in t.G[u//m] if b!=a)) for u,a in enumerate(t.D)];t.K=[[mul(t.dz[u],inv(y^t.D[u])) for u in range(n)] for y in t.r]
    t.Z=[[prod(y^a for a in G) for G in t.G] for y in t.r];t.T=[prod(y^a for a in t.O) for y in t.r];t.LQ=[lag(t.O,y) for y in t.r];t.N=[[pw(y,a) for a in range(8*s)] for y in t.r]
  def lift(t,ce,f,one=1): return X(mul(a,mul(y1,one) if w<0 else ce[w//2] if w&1 else mul(y1^E[0x21],ce[w//2])) for w,a in f.items())
  def wit(t,bad=None):
    v={w:E[random.randrange(256)] for w in range(t.n,t.n+4)};ev=lambda f:X(mul(a,v[w]) if w>=0 else a for w,a in f.items())
    for u in range(t.n):
        if u==1:t.x[u][-1]^=ev(t.x[u])                      # a zero box
        v[u]=LIN[inv(ev(t.x[u]))]^(E[7] if u==bad else 0)
    t.port=[mul(t.mu[i],X(mul(tau[p],ev(t.f[i][p])) for p in range(16))) for i in(0,1)]
    ce=[v[2*i]^mul(y1,v[2*i+1]) for i in range(t.nw//2)]+[rs() for _ in range(t.q0-t.nw//2)];x=[ev(f) for f in t.x];y=[Li(v[u]) for u in range(t.n)]
    H=lambda p,z:X(mul(ph(ce[t.pad(p,a)],t.J[p]),pw(z,a)) for a in range(8*t.s))
    for z in t.O:
        o=X(H(p,z) for p in range(t.v0+1,t.v0+16))
        for p,G in enumerate(t.G):
            U=range(t.m*p,t.m*p+t.m);K={u:mul(t.dz[u],inv(z^t.D[u])) for u in U}
            o^=mul(mul(X(mul(K[u],x[u]) for u in U)^H(2*p,z)^H(2*p+1,z),prod(z^a for a in G)),X(mul(K[u],ph(y[u],7)^mul(y1,ph(y[u],1))) for u in U))^X(mul(K[u],ph(x[u],7)^mul(y1,y[u])) for u in U)
        ce.append(o)
    return ce
  def part(t,ce,s,p,gt,one=1):                               # gt[p][s][j]: the tail
    j=t.J[p];K=t.K[s];o=0 if p==t.v0 else X(mul(t.N[s][a],ph(ce[t.pad(p,a)],j)) for a in range(8*t.s))
    if p<t.v0:return ph(o^X(mul(mul(c,K[u]),ph(t.lift(ce,t.x[u],one),j)) for u in range(t.m*(p//2),t.m*(p//2+1))),-j)
    o^=X(mul(mul(mul(mul(ph(gt[u//t.m][s][j],j),t.Z[s][u//t.m]),AL[j%8])^GA[j%8],K[u]),ph(t.lift(ce,{u:1}),j)) for u in range(t.n))
    if j%8==7:o^=X(mul(mul(ph(c,7),K[u]),ph(t.lift(ce,t.x[u],one),j)) for u in range(t.n))
    if j%8==0:o^=X(mul(mul(mul(mul(t.T[s],t.N[s][i]),t.mu[i]),mul(c,tau[b])),ph(t.lift(ce,t.f[i][b],one),j)) for i in(0,1) for b in range(16))
    if j==0:o^=X(mul(a,b) for a,b in zip(t.LQ[s],ce[t.q0:]))
    return ph(o,-j)
  def send(t,ce):
    e=[[t.part(ce,s,p,0) for p in range(t.v0)] for s in range(t.s)];gt=[[[ph(e[s][2*p]^ph(e[s][2*p+1],8),-j) for j in range(16)] for s in range(t.s)] for p in range(t.P)]
    return [e[s]+[t.part(ce,s,p,gt) for p in range(t.v0,t.v0+16)] for s in range(t.s)],gt
  br=lambda t,pa,s:X(ph(pa[s][t.v0+j],j) for j in range(16))^X(mul(mul(t.T[s],t.N[s][i]),t.port[i]) for i in(0,1))
  def coef(t,gt):                                            # coefficient of each cell in each part, and constants
    z=[0]*t.nc;R=range(len(t.J));c0=[[t.part(z,s,p,gt) for p in R] for s in range(t.s)];o=[]
    for i in range(t.nc):
        z[i]=1;ps=R if i<t.nw//2 else[t.v0] if i>=t.q0 else[(lambda p:p+(p>=t.v0))((i-t.nw//2)//(8*t.s))]
        o.append({(s,p):t.part(z,s,p,gt,0) for s in range(t.s) for p in ps});z[i]=0
    return o,c0
for P,m,s in((3,4,2),(2,5,1),(1,6,1)):
    t=Toy(P,m,s,4,3);ce=t.wit();pa,gt=t.send(ce);th=[rl() for _ in range(s)];ep=[rl() for _ in t.J];de=lambda s,p:mul(ep[p],ph(th[s],-t.J[p]))
    co,c0=t.coef(gt);W=lambda co:[X(mul(de(*k),v) for k,v in d.items()) for d in co];w=W(co);S=lambda pa:X(mul(de(s,p),pa[s][p]^c0[s][p]) for s in range(t.s) for p in range(len(t.J)))
    T3=lambda ce,pa,w:X(mul(a,b) for a,b in zip(w,ce))^S(pa)
    z0=[[[0]*16 for _ in range(s)] for _ in range(P)];co0,c00=t.coef(z0);w0=W(co0);lin=list(w0)
    for p in range(P):
      for a in range(s):
        for j in range(16):
            z0[p][a][j]=1;zc=[0]*t.nc
            for i in range(t.nw//2):zc[i]=1;lin[i]^=mul(gt[p][a][j],mul(de(a,t.v0+j),t.part(zc,a,t.v0+j,z0,0)^co0[i][a,t.v0+j]));zc[i]=0
            z0[p][a][j]=0
    out=['honest: brackets',[t.br(pa,a) for a in range(s)],'sum',T3(ce,pa,w),'symbols',all(ph(x,16)==x for x in ce),'w affine in g',lin==w,'c0 free of g',c0==c00]
    neg=[]
    for u in(0,1,t.n-1):
        cb=t.wit(u);pb,gb=t.send(cb);cq,c0=t.coef(gb);a=all(t.br(pb,x) for x in range(s))
        for x in range(s):pb[x][t.v0]^=t.br(pb,x)            # Unpack fills v_0
        neg.append(a and T3(cb,pb,W(cq))!=0)
    ce=t.wit();pa,gt=t.send(ce);co,c0=t.coef(gt);t.port[1]^=1;neg.append(all(t.br(pa,x) for x in range(s)));t.port[1]^=1   # false claim: flip a bit of rk, test, restore it
    print((P,m,s),*out,'| false gate x3, false claim refused',neg,flush=True)
    fam=lambda t,j:rank(X(mul(ph(t.N[x][a],-j),sym(1<<b))<<128*x for x in range(t.s)) for a in range(8*t.s) for b in range(16))
    print('  pad rank',{fam(t,j) for j in range(16)},'of',128*s,end='')
    if s>1:y=rl();print('; controls: conjugate points',fam(Toy(P,m,s,4,3,[y,ph(y,16)]),3),', a point in GF(2^64)',fam(Toy(P,m,s,4,3,[y,y^ph(y,64)]),3))
    else:                                                    # whole view at fixed wires, e-pads, coins: v_1..15, V less one value, opened rows (M1 too)
        k,l=4,3;A=2*k+l;nr=-(-t.nc//k);cp=[sym(i) for i in range(k)];pt=cp+[sym(900+i) for i in range(A-k)];zc=[sym(40+7*i) for i in range(l)];w=W(co)+[0]*k
        LP=[lag(cp,z) for z in pt];LZ=[lag(cp,z) for z in zc];Wp=[prod(z^a for a in cp) for z in pt];Wz=[prod(z^a for a in cp) for z in zc];wr=[[X(mul(w[k*r+i],L[i]) for i in range(k)) for L in LP] for r in range(nr)]
        oV,oC=15*128,15*128+128*(A-1);ka=[pw(t.r[0],i) for i in range(8)]
        def row(r,vp,vz,wt): return X(mul(wt[i],vp[i])<<oV+128*(i-1) for i in range(1,A))^(X(vz[i]<<oC+128*(l*r+i) for i in range(l)) if r>=0 else 0)
        cell=lambda i,d:row(i//k,[mul(d,L[i%k]) for L in LP],[mul(d,L[i%k]) for L in LZ],wr[i//k])^X(mul(d,v)<<128*(p-t.v0-1) for (x,p),v in co[i].items() if p>t.v0)
        top=lambda r,a,d,wt:row(r,[mul(d,mul(Wp[i],pw(pt[i],a))) for i in range(A)],[mul(d,mul(Wz[i],pw(zc[i],a))) for i in range(l)],wt)
        for drop in(None,'pad family','M1 row'):
            v=[]
            for b in range(16):
                d=sym(1<<b)
                for p in range(t.v0+1+(drop=='pad family'),t.v0+16):v+=[cell(t.pad(p,a),d)^X(cell(t.q0+i,mul(ph(d,t.J[p]),pw(z,a))) for i,z in enumerate(t.O)) for a in range(8)]
                v+=[top(r,a,d,wr[r]) for r in range(nr) for a in range(l)]
                for i in range(8):
                    m1=[mul(ka[i],x) for x in Wp];m0=[ka[i]]*A
                    v+=[top(nr+i,a,d,m1) for a in range(l)]+[top(-1,a,d,m0) for a in range(l)]+[row(-1,[mul(d,L[a]^L[k-1]) for L in LP],0,m0) for a in range(k-1)]
                    if i or drop!='M1 row':v+=[row(nr+i,[mul(d,L[a]) for L in LP],[mul(d,L[a]) for L in LZ],m1) for a in range(k)]
            print('; view rank',rank(v),'of',oC+16*l*(nr+8),'(%s)'%('less one '+drop if drop else 'whole view'),end='',flush=True)
        print()
