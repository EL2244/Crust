# power sums at small p: exact bias of the twisted subspace, best late guess found
import numpy as np, itertools as it
def lam2(p,al,J,rs):
    a=len(al); V=np.array([[pow(x,e,p) for x in al] for e in range(J)]); Z=np.array(list(it.product(range(p),repeat=a))[1:]); c=np.zeros(len(Z))
    for r in rs: c+=~(((Z*np.array(r))@V.T)%p).any(1)
    return c.max()/len(rs)
for p,a,J in ((5,3,1),(5,3,2),(5,4,2),(5,4,3),(7,3,1),(7,3,2),(7,4,2)):
    al=list(range(1,a+1)); nz=list(it.product(range(1,p),repeat=a)); al2=[1]+al[:-1]
    print((p,a,J),'lam2 (p-1)^J: nonzero %.2f | zeros allowed lam2 p %.2f | equal al lam2 (p-1) %.2f'%(lam2(p,al,J,nz)*(p-1)**J,lam2(p,al,J,list(it.product(range(p),repeat=a)))*p,lam2(p,al2,J,nz)*(p-1)))
rng=np.random.default_rng(0)
for p,a,J in ((5,3,1),(5,3,2)):
    al=range(1,a+1); R=np.array(list(it.product(range(p),repeat=a))); nz=list(it.product(range(1,p),repeat=a)); N=len(R); w=p**np.arange(a-1,-1,-1)
    K=np.full((N,len(nz)*N),-1/(len(nz)*N))
    for k,r in enumerate(nz):
        for mu in it.product(range(p),repeat=J):
            s=np.array([sum(m*x**e for e,m in enumerate(mu))*y for x,y in zip(al,r)]); K[np.arange(N),k*N+((-R-s)%p)@w]+=1/(len(nz)*p**J)
    lam=lam2(p,list(al),J,nz)**.5; res=[]
    for C in (2,4,8,25):
        best=0
        for t in range(6):
            g=rng.integers(0,C,N)
            for i in range(25):
                S=np.array([K[g==c].sum(0) for c in range(C)]); gm=abs(S).argmax(0); d=np.sign(S[gm,np.arange(S.shape[1])]); val=abs(S).max(0).sum()/N
                g=np.array([(K[:,gm==c]*d[gm==c]).sum(1) for c in range(C)]).argmax(0)
            best=max(best,val)
        res.append(round(best/lam,2))
    print('late guess / lam',(p,a,J),[float(x) for x in res])
