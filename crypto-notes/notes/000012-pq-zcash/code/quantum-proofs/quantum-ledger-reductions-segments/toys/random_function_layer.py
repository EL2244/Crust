# one layer of w parallel queries; checks rho, rho_2 and the collision step of the random-function bound (power iteration)
import numpy as np, itertools
rng=np.random.default_rng(2)
def cell(L,e):
    N=2**L;nu=np.zeros(N+1);nu[N]=1;nu[:N]=-N**-.5;C=np.eye(N+1)-np.outer(nu,nu)
    return C@np.diag([(-1.)**bin(e&y).count('1') for y in range(N)]+[0.])@C
def app(Os,v):
    for j,o in enumerate(Os): v=np.moveaxis(np.tensordot(o,v,(1,j)),0,j)
    return v
def norm(f,sh,g=None):
    v=rng.normal(size=sh)
    for _ in range(40): v=(g or f)(f(v));n=np.linalg.norm(v);v=v/max(n,1e-300)
    return n**.5
for L,s,w,k,m in((7,7,2,1,1),(7,7,2,1,0),(7,7,2,2,2),(7,7,2,2,1),(7,6,2,1,1),(6,6,3,1,1),(6,6,3,2,2),(6,6,3,2,1),(6,6,3,3,3),(8,8,2,3,2),(4,4,4,1,1)):
    N=2**L;p=2.**-s;cl=np.array([(y%2**s) if (y%2**s)<k else -1 for y in range(N)]+[-1]);G=np.meshgrid(*[cl]*w,indexing='ij')
    I=np.ones(G[0].shape,bool)
    for i in range(k): I&=sum(g==i for g in G)==(1 if i<m else 0)
    cu=np.array([y%2**s for y in range(N)]+[-1]);H=np.meshgrid(*[cu]*w,indexing='ij');Co=np.zeros_like(I)
    for a in range(w):
        Co|=(H[a]>=0)&(H[a]<k)
        for b in range(a): Co|=(H[a]==H[b])&(H[a]>=0)
    r=[0,0,0]
    for _ in range(4):
        es=rng.integers(1,N,w) if _ else [1]*w;Os=[cell(L,e) for e in es];O0=[o*(cl[:,None]==cl[None,:]) for o in Os]
        r[0]=max(r[0],norm(lambda v:~I*app(Os,I*v),I.shape,lambda v:I*app(Os,~I*v))**2)
        r[1]=max(r[1],norm(lambda v:I*(app(Os,I*v)-app(O0,I*v)),I.shape))
        r[2]=max(r[2],norm(lambda v:Co*app(Os,~Co*v),I.shape,lambda v:~Co*app(Os,Co*v))**2)
    print(L,s,w,k,m,'rho^2/wkp %.2f (bound 9.1)  rho2/bound %.2f  coll/bound %.2f'%(r[0]/(w*k*p),r[1]/max((1+3*w*p)**m-1,1e-9),r[2]/(3*w*p*(k+2*w))))
