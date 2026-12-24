# Ligero instance: perfect WI at every challenge over F_5, for three of the nine witnesses; the affine-space proximity lemma on random spaces; padded challenges exactly.
# The second run is a control: it opens two points with only one mask coefficient, so the views are expected to depend on the witness.
import numpy as np, itertools, random, math
from collections import Counter, defaultdict
q=5; random.seed(3)
def pmul(a,b):
    o=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): o[i+j]=(o[i+j]+x*y)%q
    return o
ev=lambda c,z:sum(x*z**i for i,x in enumerate(c))%q
def views(w,Mx,al,xi,J,t,g):  # m=1, l=1, H={0}, L={1..4}
    k=1+t;k2=2*k-1; a=[w[0]+0*g[0]]+g[:t]; b=[w[1]+0*g[0]]+g[t:2*t]; g0=g[2*t:2*t+k]; g1=[0*g[0]]+g[2*t+k:]
    r=[sum(xi**(i+1)*Mx[i][c] for i in range(len(Mx)))%q for c in range(3)]; ab=pmul(a,b)
    p=[(g0[i]+al[0]*a[i]+al[1]*b[i])%q for i in range(k)]
    Q=[(g1[i]+r[2]*ab[i]+(r[0]*a[i]+r[1]*b[i] if i<k else 0))%q for i in range(k2)]
    code=0
    for v in p+Q+[ev(c,z) for z in J for c in(a,b,g0,g1)]: code=code*q+v
    return np.sort(code)
for t,nq,sample in((1,1,None),(1,2,300)):
    n=2*t+(1+t)+2*t; g=list(np.indices((q,)*n).reshape(n,-1).astype(np.int64)); Mx=[[1,2,1]]; x=3
    ws=[w for w in itertools.product(range(q),repeat=2) if (w[0]+2*w[1]+w[0]*w[1])%q==x]
    ch=list(itertools.product(itertools.product(range(q),repeat=2),range(q),itertools.product(range(1,q),repeat=nq)))
    if sample: ch=random.sample(ch,sample)
    eq=sum(all((views(ws[0],Mx,*c,t,g)==views(w,Mx,*c,t,g)).all() for w in ws[1:3]) for c in ch)
    print("masks",t,"queries",nq,"witnesses",len(ws),"challenge vectors",len(ch),"equal view distributions",eq,"(expected: all)" if nq<=t else "(control with too few masks, expected: not all)")
# Proximity lemma on RS[n=7..10,k=1..2] over F_11, F_13: affine spaces of dimension 1 and 2
def lemma(qq,n,k,dim,trials):
    e=(n-k)//3; C=[tuple(sum(c*z**i for i,c in enumerate(f))%qq for z in range(n)) for f in itertools.product(range(qq),repeat=k)]
    C=np.array(C); worst=0
    for _ in range(trials):
        U=C[np.random.randint(len(C),size=dim+1)].copy(); D=np.random.choice(n,np.random.randint(e+1,2*e+2),replace=False)
        U[:,D]=(U[:,D]+np.random.randint(qq,size=(dim+1,len(D))))%qq
        joint=any(all((( (U[i][None]!=C)[:,[j for j in range(n) if j not in S]]).sum(1)==0).any() for i in range(dim+1)) for S in itertools.combinations(range(n),e))
        if joint: continue
        c=sum(((((U[0]+np.array(a)@U[1:])%qq)[None]!=C).sum(1)<=e).any() for a in itertools.product(range(qq),repeat=dim))
        worst=max(worst,c/qq**dim)
    return e,round(float(worst),4),round((e+1)/(qq-1),4)
np.random.seed(1)
for args in((11,7,1,1,1500),(11,8,2,1,500),(11,7,1,2,200),(13,10,1,2,60)): print("proximity lemma q,n,k,dim",args[:4],"e, worst fraction, bound",lemma(*args))
# Padded challenges: rho_i = c_i + p_i, F_3, two rounds, V'=F_3^e, random h', G; messages arbitrary functions of earlier rho
for e in(2,3):
  for seed in range(3):
    rnd=random.Random(seed); S=2; h=defaultdict(lambda:rnd.randrange(S)); Gf=defaultdict(lambda:rnd.randrange(3)); L=Counter()
    for T in itertools.product(range(3),repeat=e+1):
      for p in itertools.product(range(3),repeat=2):
        for s in itertools.product(range(3),repeat=e):
          d=h[tuple((p[i]+sum(T[i+c]*s[c] for c in range(e)))%3 for i in range(2)),s]
          r1=(Gf[T,d]+p[0])%3; r2=(Gf[T,d,r1]+p[1])%3; L[T,d,r1,r2]+=1
    z=sum(L.values()); Pd=Counter()
    for kk,v in L.items(): Pd[kk[1]]+=v/z
    print("padded challenges e",e,"KL of (T,d,rho) from ideal",round(sum(v/z*math.log(v/z/(Pd[kk[1]]/3**(e+1)/9)) for kk,v in L.items()),4),"bound",round(S/3**e,4))
# Hedge: two-round Feistel, every F1, F2: output uniform
rnd=random.Random(1); ok=0
for _ in range(200):
    F1=[rnd.randrange(4) for _ in range(16)];F2=[rnd.randrange(16) for _ in range(4)]
    ok+=set(Counter((b+F2[(a+F1[b])%4])%16 for a in range(4) for b in range(16)).values())=={4}
print("hedge uniform in",ok,"of 200; one-round z+F(z) uniform in",sum(len({(z+rnd.randrange(16))%16 for z in range(16)})==16 for _ in range(200)),"(control, expected about 0)")
