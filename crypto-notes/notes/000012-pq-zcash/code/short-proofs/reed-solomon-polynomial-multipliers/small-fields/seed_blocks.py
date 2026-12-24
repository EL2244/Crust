# The seed bound for field blocks, projected blocks, shared G, a free block, two overlapping blocks; exact distributions, K = F_p.
import itertools, random
from second_polynomial import GF
def rank(A,p):
    A=[r[:] for r in A]; r=0
    for c in range(len(A[0]) if A else 0):
        k=next((i for i in range(r,len(A)) if A[i][c]%p),None)
        if k is None: continue
        A[r],A[k]=A[k],A[r]; iv=pow(A[r][c],-1,p); A[r]=[x*iv%p for x in A[r]]
        for i in range(r+1,len(A)):
            f=A[i][c]; A[i]=[(x-f*y)%p for x,y in zip(A[i],A[r])]
        r+=1
    return r
def fieldblock(F,w,d):   # xi*alpha^(i-1) in F, first d coordinates
    out=[]
    for x in range(F.q):
        for a in range(F.q):
            v=[]; t=x
            for i in range(w): v+=list(F.el[t][:d]); t=F.Mu[t][a]
            out.append(tuple(v))
    return out,(lambda nu: F.p**-nu+(w-1)/F.q)
def shared(p,w,s): return [tuple(x*pow(a,i,p)%p for x in xs for i in range(w)) for a in range(p) for xs in itertools.product(range(p),repeat=s)],(lambda nu: p**-nu+(w-1)/p)
def free(p,w): return [tuple(pow(a,i+1,p) for i in range(w)) for a in range(p)],(lambda nu: w/p)
def test(name,p,blocks,nus,same,trials,seed):
    rnd=random.Random(seed); R=sum(nus); worst=0; cnt=0
    for _ in range(trials):
        sp=rnd.choice([1,2,3]); mk=lambda n:[[rnd.randrange(p) if rnd.randrange(sp)==0 else 0 for _ in range(R)] for _ in range(n)]
        Ls=[mk(len(b[0][0])) for b in blocks]
        if same: Ls=[Ls[0]]*len(blocks)
        if not any(rank([L[i] for L,S in zip(Ls,ch) for i in S],p)==R for ch in itertools.product(*[itertools.combinations(range(len(L)),n) for L,n in zip(Ls,nus)])): continue
        d={(0,)*R:1.0}
        for L,(vs,_) in zip(Ls,blocks):
            h={}
            for v in vs:
                t=tuple(sum(x*c[j] for x,c in zip(v,L))%p for j in range(R)); h[t]=h.get(t,0)+1/len(vs)
            nd={}
            for a,x in d.items():
                for b,y in h.items():
                    t=tuple((i+j)%p for i,j in zip(a,b)); nd[t]=nd.get(t,0)+x*y
            d=nd
        bd=1
        for (_,eta),n in zip(blocks,nus): bd*=eta(n)
        worst=max(worst,max(d.values())/bd); cnt+=1
    print(f"{name}: {cnt} maps, max Pr/bound = {worst:.4f}",flush=True)
F9=GF(3,[1,0,1]); F8=GF(2,[1,1,0,1]); F3=GF(3,[0,1]); F16=GF(2,[1,1,0,0,1]); F7=GF(7,[0,1])
test("one block F9/F3, w=2",3,[fieldblock(F9,2,2)],[2],False,1500,1)
test("one block F8/F2, w=3",2,[fieldblock(F8,3,3)],[3],False,1500,2)
test("blocks F9, F3",3,[fieldblock(F9,2,2),fieldblock(F3,2,1)],[2,1],False,600,3)
test("projected F16 -> F2^2, two blocks",2,[fieldblock(F16,3,2)]*2,[2,2],False,400,4)
test("two overlapping F8 blocks, 3+2",2,[fieldblock(F8,2,3)]*2,[3,2],True,600,5)
test("two overlapping F9 blocks, 2+1",3,[fieldblock(F9,2,2)]*2,[2,1],True,600,6)
test("shared G, p=5, s=2",5,[shared(5,2,2)],[2],False,1500,7)
test("free block + scaled block, p=7",7,[free(7,2),fieldblock(F7,2,1)],[1,1],False,3000,8)
test("two free blocks (control), p=7",7,[free(7,2),free(7,2)],[1,1],True,3000,9)
