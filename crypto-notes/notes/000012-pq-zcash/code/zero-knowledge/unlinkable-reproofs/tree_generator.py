# Tree generator: exact KL on a toy. Labels and salts in V=F_q, binary tree, t=1, N=2^H*2 leaves, adaptive position J(root).
import numpy as np, itertools
def kl(q,H,S,seed,mode):
    rng=np.random.default_rng(seed); N=2**(H+1)
    lh=rng.integers(0,S,(N,q));
    if mode=='lin': lh=np.array([[ (x*(j+1))%q%S for x in range(q)] for j in range(N)])
    nh={(i,j):rng.integers(0,S,(S,S)) for i in range(1,H+2) for j in range(N>>i)}
    J=rng.integers(0,N,S)
    def shown(s):  # s: list of N arrays
        D=[[lh[j][s[j]] for j in range(N)]]
        for i in range(1,H+2): D.append([nh[i,j][D[-1][2*j],D[-1][2*j+1]] for j in range(N>>i)])
        root=D[-1][0]; pos=J[root]; code=np.choose(pos,s)
        for i in range(H+1): code=code*S+np.choose((pos>>i)^1,D[i])
        return code*N+pos
    def law(ncoins,mk):
        tot=np.zeros(q*S**(H+1)*N); inner=min(ncoins,7)
        g=np.indices((q,)*inner).reshape(inner,-1)
        for out in itertools.product(range(q),repeat=ncoins-inner):
            c=list(g)+[np.full(g.shape[1],o) for o in out]
            tot+=np.bincount(shown(mk(c)),minlength=len(tot))
        return tot/tot.sum()
    def gen(c,pools=True):
        c=list(c); lab=[c.pop(),c.pop()]
        for i in range(H-1,-1,-1):
            a,b,r0,r1=c.pop(),c.pop(),c.pop(),c.pop(); new=[]
            for j,x in enumerate(lab):
                new.append((x+(r0+r1*(2*j))*pools)%q); new.append((a*x+b+(r0+r1*(2*j+1))*pools)%q)
            lab=new
        return lab
    Q=law(N,lambda c:c); out=[]
    for pools in (1,0):
        R=law(2+4*H,lambda c:gen(c,pools)); m=R>0
        out.append(float((R[m]*np.log(R[m]/Q[m])).sum()))
    return out, S*N*S/q
print("q H |Sigma| mode: KL(generator||independent), KL without pools, bound N |Sigma|^2/|V|")
for q,H,S in [(5,1,2),(7,1,2),(11,1,3),(13,1,2)]:
    for seed in range(3):
        for mode in('rand','lin'): print(q,H,S,mode,kl(q,H,S,seed,mode))

# keys shown: mean over keys of KL(digest law || independent law) for a height-2 subtree, bound 3 |Sigma|/q
def subtree(q,S,seed,mode):
    rng=np.random.default_rng(seed); lh=rng.integers(0,S,(4,q)); n1=rng.integers(0,S,(2,S,S)); n2=rng.integers(0,S,(S,S)); off=rng.integers(0,q,6)
    if mode=='xor': n1=np.array([[[(a+b)%S for b in range(S)] for a in range(S)]]*2); n2=n1[0]
    pl=[np.bincount(lh[j],minlength=S)/q for j in range(4)]
    def up(n,p,r):
        o=np.zeros(S); np.add.at(o,n.reshape(-1),np.outer(p,r).reshape(-1)); return o
    Q=up(n2,up(n1[0],pl[0],pl[1]),up(n1[1],pl[2],pl[3])); x=np.arange(q); a2,b2=[z.reshape(-1,1) for z in np.indices((q,q))]; tot=0
    for a1 in range(q):
        for b1 in range(q):
            F=[n1[c][lh[2*c][(x+off[2*c])%q],lh[2*c+1][(a1*x+b1+off[2*c+1])%q]] for c in(0,1)]
            d=n2[F[0][(x+off[4])%q][None],F[1][(a2*x+b2+off[5])%q]]
            for z in range(S):
                p=(d==z).mean(1); m=p>0; tot+=(p[m]*np.log(p[m]/Q[z])).sum()
    return round(float(tot)/q**4,4),round(3*S/q,4)
for q,S in((23,2),(31,2),(31,3)):
    for mode in('rand','xor'): print("subtree",q,S,mode,subtree(q,S,1,mode),subtree(q,S,2,mode))
