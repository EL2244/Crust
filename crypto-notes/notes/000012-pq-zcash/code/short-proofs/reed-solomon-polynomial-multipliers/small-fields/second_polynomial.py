# The second polynomial on toy towers: completeness, the count of bad zeta, and the k2-c points that linear algebra passes. Exact linear algebra over B0 = F_p (prime).
# B = F_p[t]/(mB), F = F_p[s]/(mF) are unrelated extensions.
import itertools, random, sys
class GF:
    def __init__(s,p,mod):
        s.p=p; s.d=len(mod)-1; s.mod=mod; s.q=p**s.d
        s.el=list(itertools.product(range(p),repeat=s.d)); s.ix={e:i for i,e in enumerate(s.el)}
        s.zero=s.ix[(0,)*s.d]; s.one=s.ix[(1,)+(0,)*(s.d-1)]
        s.A=[[s.ix[tuple((x+y)%p for x,y in zip(a,b))] for b in s.el] for a in s.el]
        s.Mu=[[s._m(a,b) for b in s.el] for a in s.el]
        s.N=[s.ix[tuple((-x)%p for x in a)] for a in s.el]
        s.I={a:b for a in range(s.q) for b in range(s.q) if s.Mu[a][b]==s.one}
        assert len(s.I)==s.q-1
    def _m(s,a,b):
        c=[0]*(2*s.d)
        for i,x in enumerate(a):
            for j,y in enumerate(b): c[i+j]=(c[i+j]+x*y)%s.p
        for i in range(2*s.d-1,s.d-1,-1):
            f=c[i]
            for j in range(s.d+1): c[i-s.d+j]=(c[i-s.d+j]-f*s.mod[j])%s.p
        return s.ix[tuple(c[:s.d])]
    def c(s,x): return s.ix[(x%s.p,)+(0,)*(s.d-1)]
    def padd(s,a,b):
        n=max(len(a),len(b)); a=a+[s.zero]*(n-len(a)); b=b+[s.zero]*(n-len(b)); return [s.A[x][y] for x,y in zip(a,b)]
    def pmul(s,a,b):
        c=[s.zero]*(len(a)+len(b))
        for i,x in enumerate(a):
            if x!=s.zero:
                for j,y in enumerate(b): c[i+j]=s.A[c[i+j]][s.Mu[x][y]]
        return s.trim(c)
    def trim(s,a):
        a=list(a)
        while a and a[-1]==s.zero: a.pop()
        return a
    def pdm(s,a,b):
        a=s.trim(a); b=s.trim(b); qn=[s.zero]*max(len(a)-len(b)+1,0); iv=s.I[b[-1]]
        while len(a)>=len(b):
            f=s.Mu[a[-1]][iv]; sh=len(a)-len(b); qn[sh]=f
            for j,y in enumerate(b): a[sh+j]=s.A[a[sh+j]][s.N[s.Mu[f][y]]]
            a=s.trim(a)
        return qn,a
    def ev(s,a,x):
        r=s.zero
        for y in reversed(a): r=s.A[s.Mu[r][x]][y]
        return r
def solve(A,b,p):
    A=[r[:]+[y] for r,y in zip(A,b)]; n=len(A[0])-1; r=0; piv=[]
    for c in range(n):
        k=next((i for i in range(r,len(A)) if A[i][c]%p),None)
        if k is None: continue
        A[r],A[k]=A[k],A[r]; iv=pow(A[r][c],-1,p); A[r]=[x*iv%p for x in A[r]]
        for i in range(len(A)):
            if i!=r and A[i][c]: f=A[i][c]; A[i]=[(x-f*y)%p for x,y in zip(A[i],A[r])]
        piv.append(c); r+=1
    if any(A[i][n] for i in range(r,len(A))): return None
    x=[0]*n
    for i,c in enumerate(piv): x[c]=A[i][n]
    return x
def run(p,mB,mF,mu,H,r,w,trials,seed):
    rnd=random.Random(seed); B=GF(p,mB); F=GF(p,mF); be=B.d; c=F.d; k=mu*H; k2=k+c*mu-1
    gens=[z for z in range(F.q) if solve([[F.el[pw][i] for pw in powers(F,z,c)] for i in range(c)],[0]*(c-1)+[1],p) is not None and rank_full(F,z,c,p)]
    worst=0; comp=0; someT=0; allT=0; totT=0; nontriv=0
    for tr in range(trials):
        sg=[rnd.randrange(B.q) for _ in range(mu)]+[B.one]
        tv=[rnd.randrange(p) for _ in range(be)]
        if not any(tv): tv[0]=1
        tau=lambda b: sum(x*y for x,y in zip(tv,B.el[b]))%p
        def lam(f):
            out=[]; f=B.trim(f)
            while f:
                f,rem=B.pdm(f,sg); f=B.trim(f); out.append(tau(rem[mu-1]) if len(rem)==mu else 0)
            return out
        std=[[B.zero]*j+[B.ix[tuple(int(i==a) for i in range(be))]] for j in range(mu) for a in range(be)]
        comb=lambda co,bs: B.trim(sum_polys(B,[B.pmul([B.c(x)],b) for x,b in zip(co,bs)]))
        while True:
            bs=[comb([rnd.randrange(p) for _ in std],std) for _ in std]
            G=[[ (lam(B.pmul(a,b))+[0])[0] for a in std] for b in bs]
            assert all(len(B.trim([B.c(x) for x in lam(B.pmul(a,b))]))<=1 for a in std for b in bs)
            sol=[solve(G,[int(u==v) for v in range(len(bs))],p) for u in range(len(bs))]
            if all(s is not None for s in sol): break
        bst=[comb(s,std) for s in sol]
        def atsg(ph):
            o=[]
            for x in reversed(ph): o=B.padd(B.pmul(o,sg),[B.c(x)])
            return B.trim(o)
        y=[[rnd.randrange(F.q) for _ in bs] for _ in range(w)]
        def lift(v,z): return solve([[F.el[pw][i] for pw in powers(F,z,c)] for i in range(c)],list(F.el[v]),p)
        Ms={z:[sum_polys(B,[B.pmul(bst[u],atsg(lift(y[i][u],z))) for u in range(len(bs))]) for i in range(w)] for z in gens}
        evF=lambda ph,z: F.ev([F.c(x) for x in ph],z)
        # completeness
        fu=[[[rnd.randrange(p) for _ in range(H)] for _ in bs] for _ in range(w)]
        f=[sum_polys(B,[B.pmul(bs[u],atsg(fu[i][u])) for u in range(len(bs))]) for i in range(w)]
        h=sum_polys(F,[F.pmul([y[i][u]],[F.c(x) for x in fu[i][u]]) for i in range(w) for u in range(len(bs))])
        for z in gens:
            g2=B.trim(sum_polys(B,[B.pmul(Ms[z][i],f[i]) for i in range(w)])); assert len(g2)<=k2 and evF(lam(g2),z)==F.ev(h,z); comp+=1
        # soundness: S = all of B, rows P_i/D (free values at roots of D, where P_i vanish). For each zeta, all g2 passing at >= k2+r points.
        d=rnd.randrange(r+1); D=[rnd.randrange(B.q) for _ in range(d)]+[B.one]
        roots=[x for x in range(B.q) if B.ev(D,x)==B.zero]; Zr=[B.one]
        for x in roots: Zr=B.pmul(Zr,[B.N[x],B.one])
        P=[B.pmul(Zr,[rnd.randrange(B.q) for _ in range(k+r-len(roots))]) for _ in range(w)]
        U=[[B.Mu[B.ev(P[i],x)][B.I[B.ev(D,x)]] if x not in roots else rnd.randrange(B.q) for x in range(B.q)] for i in range(w)]
        vals={}
        for z in gens:
            word=[sum_el(B,[B.Mu[B.ev(Ms[z][i],x)][U[i][x]] for i in range(w)]) for x in range(B.q)]
            vs=set()
            for T in itertools.combinations(range(B.q),k2):
                g2=interp(B,T,word)
                if sum(B.ev(g2,x)==word[x] for x in range(B.q))>=k2+r: vs.add(evF(lam(g2),z))
            vals[z]=vs
        # h* = num/Delta, with a multiple Delta(sigma) of D found by brute force
        for dd in range(be*d+1):
            hit=next((De for De in (list(t)+[1] for t in itertools.product(range(p),repeat=dd)) if not B.pdm(atsg(De),D)[1]),None)
            if hit: break
        assert hit is not None
        num=sum_polys(F,[F.pmul([y[i][u]],[F.c(x) for x in lam(B.pmul(bst[u],B.pdm(B.pmul(P[i],atsg(hit)),D)[0]))]) for i in range(w) for u in range(len(bs))])
        for hh in itertools.product(range(F.q),repeat=H):
            if F.trim(F.pmul(list(hh),[F.c(x) for x in hit]))==F.trim(num): continue
            cnt=sum(F.ev(list(hh),z) in vals[z] for z in gens); worst=max(worst,cnt); assert cnt<=H+be*r-1
        nontriv+=sum(len(v)>0 for v in vals.values())
        # which sets T of size k2-c let g2 - honest vanish on T with any prescribed value of lam at zeta
        z=rnd.choice(gens); R=rnd.sample(range(B.q),k2); ok=0; tot=0
        for T in itertools.combinations(R,k2-c):
            Z=[B.one]
            for x in T: Z=B.pmul(Z,[B.N[x],B.one])
            cols=[F.el[evF(lam(B.pmul(Z,[B.zero]*j+[B.ix[tuple(int(i==a) for i in range(be))]])),z)] for j in range(c) for a in range(be)]
            Amat=[[col[i] for col in cols] for i in range(c)]
            good=all(solve(Amat,[int(i==j) for i in range(c)],p) is not None for j in range(c)); ok+=good; tot+=1
        assert ok>0; someT+=1; allT+=ok; totT+=tot
    print(f"p={p} |B|={B.q} |F|={F.q} mu={mu} H={H} r={r} w={w} k2={k2} gens={len(gens)}: completeness {comp} ok; max bad zeta {worst} <= {H+be*r-1} (zeta with a long g2: {nontriv}); k2-c points: some T {someT}/{trials}, all T {allT}/{totT}",flush=True)
def powers(F,z,c):
    o=[F.one]
    for _ in range(c-1): o.append(F.Mu[o[-1]][z])
    return o
def rank_full(F,z,c,p): return all(solve([[F.el[pw][i] for pw in powers(F,z,c)] for i in range(c)],[int(i==j) for i in range(c)],p) is not None for j in range(c))
def sum_polys(K,l):
    o=[]
    for a in l: o=K.padd(o,a)
    return K.trim(o)
def sum_el(K,l):
    o=K.zero
    for a in l: o=K.A[o][a]
    return o
def interp(K,T,word):
    o=[]; Z=[K.one]
    for x in T:
        f=K.Mu[K.A[word[x]][K.N[K.ev(o,x)]]][K.I[K.ev(Z,x)]]; o=K.padd(o,K.pmul([f],Z)); Z=K.pmul(Z,[K.N[x],K.one])
    return K.trim(o)
if __name__=="__main__":
    run(2,[1,1,0,1],[1,1,0,0,1],1,2,1,2,150,1)      # B=F8, F=F16
    run(2,[1,1,0,1],[1,0,1,0,0,1],1,1,2,2,100,2)    # B=F8, F=F32
    run(3,[1,0,1],[1,0,1],2,1,1,2,100,3)            # B=F9, F=F9, mu=2
    run(3,[1,0,1],[1,2,0,1],2,1,2,2,60,4)           # B=F9, F=F27, mu=2
    run(7,[0,1],[0,1],2,2,1,2,300,5)                # B=F=F7, mu=2, c=1
    run(7,[0,1],[1,0,1],2,1,2,3,100,6)              # B=F7, F=F49
    run(7,[0,1],[0,1],1,2,2,2,400,7)
    run(11,[0,1],[0,1],3,1,2,2,60,8)
