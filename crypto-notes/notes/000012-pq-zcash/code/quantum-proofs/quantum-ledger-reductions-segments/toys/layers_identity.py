# layers of two coin and two name queries, no flags; identity, sum g <= Lam^2, m
import numpy as np, sys
from scipy.stats import unitary_group
N,C,nz,nx,d=2,4,2,2,2
sh=[nz,nz,C,C,nx,nx,N,N]+[C]*nz+[N+1]*nx; ix=np.indices(sh,sparse=True); c0=8; d0=8+nz; w=int(np.prod(sh[:8]))
nu=np.zeros(N+1); nu[N]=1; nu[:N]=-N**-.5; K=np.eye(N+1)-np.outer(nu,nu)
ap=lambda M,a,v: np.moveaxis(np.tensordot(M,v,(1,a)),0,a); n2=lambda v: float(np.vdot(v,v).real)
def Oc(v):
    for s in (0,1): v=sum(np.take(v,np.arange(C)^g,axis=2+s)*((ix[s]==z)&(ix[c0+z]==g)) for z in range(nz) for g in range(C))
    return v
def On(v):
    for s in (0,1):
        o=0
        for x in range(nx):
            u=ap(K,d0+x,v*(ix[4+s]==x)); o=o+ap(K,d0+x,u*(ix[d0+x]==N)+sum(np.take(u,np.arange(N)^y,axis=6+s)*(ix[d0+x]==y) for y in range(N)))
        v=o
    return v
for seed in range(3):
    rng=np.random.default_rng(seed); U=[unitary_group.rvs(w,random_state=rng) for _ in range(d+1)]
    Uo=lambda M,v:(M@v.reshape(w,-1)).reshape(sh)
    def fwd(t,v):
        for k in range(t+1,2*d+1): v=Oc(v) if k%2 else Uo(U[k//2],On(v))
        return v
    def back(t,v):
        for k in range(2*d,t,-1): v=Oc(v) if k%2 else On(Uo(U[k//2].conj().T,v))
        return v
    fr=lambda t,X,v: fwd(t,X(back(t,v)))
    v=np.zeros(sh,complex); v[tuple([0]*8+[slice(None)]*nz+[N]*nx)]=C**(-nz/2); phi=fwd(0,Uo(U[0],v))
    q=2*d; Lam=2*(d*q)**.5+1; G=err=0; m=[0]*d
    for z in range(nz):
        Zr=ix[c0+z]%2==0; P=lambda v: np.broadcast_to(v.mean(c0+z,keepdims=True),v.shape).copy()
        I=[fr(2*j,lambda v:v*((ix[0]==z)|(ix[1]==z)),phi) for j in range(d)]; X=[(phi-fr(2*j+1,P,phi))*Zr for j in range(d)]
        for j in range(d): m[j]+=n2(X[j])
        lab=(ix[d0]==z)*(1+(ix[d0+1]==1))   # parent names digest 1 at the child's place
        Pi=(ix[0]==z)&Zr&(rng.random([1,nz,C,C,1,1,1,1]+sh[8:])<.7)
        for Z in range(3):
            M=lab==Z; Mf=lambda v:v*M; PM=lambda v:P(v*M)
            S=PM(phi*(ix[0]==z))+sum(fr(2*j,PM,I[j])-fr(2*j+1,PM,I[j]) for j in range(d))
            r=sum(fr(2*j+2,Mf,X[j])-fr(2*j+1,Mf,X[j]) for j in range(d))
            err=max(err,n2((phi*M-S-r)*Pi)**.5); G+=Lam*(n2(phi*(M&(ix[0]==z)))+sum(2*n2(fr(2*j,Mf,I[j])) for j in range(d))*(d/q)**.5)
    print(seed,'err %.1e g %.2f Lam2 %.2f (sequential %.0f) m'%(err,G,Lam**2,(2*q+1)**2),[round(x,3) for x in m],'bound',round(2**.5*q,2),flush=True)
