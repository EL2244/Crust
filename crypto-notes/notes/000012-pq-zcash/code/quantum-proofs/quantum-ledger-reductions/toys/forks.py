# forks on small provers: identity, sums, exact filters. usage: forks.py seed A|B [plain]
import numpy as np, sys
from scipy.sparse.linalg import cg, LinearOperator
from scipy.stats import unitary_group
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 0)
PLAIN=len(sys.argv)>3  # plain filter: Pi without M_Z
class Toy:
    # axes: W=(z,x,y,c) work; flags (f,a) per coin query; coin cells; name cells
    def __init__(s,N,C,b,nz,nx,qb,rd,acc):
        s.N,s.C,s.b,s.nz,s.nx,s.qb=N,C,b,nz,nx,qb
        s.sh=[nz,nx,N,C]+[2,nz]*qb+[C]*nz+[N+1]*nx
        s.c0=4+2*qb; s.d0=s.c0+nz; s.dim=int(np.prod(s.sh))
        s.ix=np.indices(s.sh,sparse=True); s.w=nz*nx*N*C
        nu=np.zeros(N+1); nu[N]=1; nu[:N]=-N**-.5; s.Cm=np.eye(N+1)-np.outer(nu,nu)
        s.rd=rd
        # U[j] acts before coin query j+1 on work and flags j.. (not yet used), controlled by used flags
        s.U=[]
        for j in range(qb+1):
            k=s.w*(2*nz if j<qb else 1)
            s.U.append([unitary_group.rvs(k,random_state=rng) for ctl in range((2*nz)**min(j,1))])
        s.acc=acc
    def ap(s,M,ax,v): return np.moveaxis(np.tensordot(M,v,(1,ax)),0,ax)
    def Uop(s,j,v,inv=False):
        out=np.zeros_like(v); axs=[0,1,2,3]+([4+2*j,5+2*j] if j<s.qb else [])
        for ctl,M in enumerate(s.U[j]):
            sl=[slice(None)]*v.ndim
            if j>0: sl[4+2*(j-1)]=slice(ctl//s.nz,ctl//s.nz+1); sl[5+2*(j-1)]=slice(ctl%s.nz,ctl%s.nz+1)
            u=np.moveaxis(v[tuple(sl)],axs,range(len(axs))); shp=u.shape
            u=((M.conj().T if inv else M)@u.reshape(M.shape[0],-1)).reshape(shp)
            out[tuple(sl)]=np.moveaxis(u,range(len(axs)),axs)
        return out
    def addr(s,j,z): # query j uses address z
        f,a=s.ix[4+2*j],s.ix[5+2*j]; return ((f==1)&(a==z))|((f==0)&(s.ix[0]==z))
    def Oc(s,j,v):
        out=np.zeros_like(v)
        for z in range(s.nz):
            m=s.addr(j,z)
            for g in range(s.C): out+=np.take(v,np.arange(s.C)^g,axis=3)*(m&(s.ix[s.c0+z]==g))
        return out
    def On(s,v):
        out=np.zeros_like(v)
        for x in range(s.nx):
            u=s.ap(s.Cm,s.d0+x,v*(s.ix[1]==x)); r=u*(s.ix[s.d0+x]==s.N)
            for y in range(s.N): r=r+np.take(u,np.arange(s.N)^y,axis=2)*(s.ix[s.d0+x]==y)
            out+=s.ap(s.Cm,s.d0+x,r)
        return out
    def step(s,t,v,inv=False): # query t=1..2qb (odd coin, even name then U)
        j=(t-1)//2
        if t%2: return s.Oc(j,v)
        return s.On(s.Uop(j+1,v,True)) if inv else s.Uop(j+1,s.On(v))
    def fwd(s,t,v):
        for k in range(t+1,2*s.qb+1): v=s.step(k,v)
        return v
    def back(s,t,v):
        for k in range(2*s.qb,t,-1): v=s.step(k,v,True)
        return v
    def fr(s,t,X,v): return s.fwd(t,X(s.back(t,v)))
    def phi(s):
        v=np.zeros(s.sh,complex); sl=[0]*s.c0+[slice(None)]*s.nz+[s.N]*s.nx; v[tuple(sl)]=s.C**(-s.nz/2)
        return s.fwd(0,s.Uop(0,v))
    def run(s,tau0,q,qc,exact=True):
        qb=s.qb; phi=s.phi(); n2=lambda v: float(np.vdot(v,v).real)
        Lam=2*q+np.sqrt(qc+1); tau=2**s.b*tau0; G=R=Fs=XS=err=wt=0; slack=9
        for z in range(s.nz):
            cz=s.c0+z; Zr=(s.ix[cz]%(2**s.b)==0)
            P=lambda v: np.broadcast_to(v.mean(cz,keepdims=True),v.shape).copy()
            Pb=lambda v: P(v*Zr)*Zr*2**s.b
            one=np.ones([1]*phi.ndim,bool); No=[one]
            for j in range(qb): No.append(No[-1]&~((s.ix[4+2*j]==1)&(s.ix[5+2*j]==z)))
            Fi=[No[j]&~No[j+1] for j in range(qb)]
            cnt=0; Qu={}
            for j in range(qb):
                cnt=cnt+(s.ix[4+2*j]==0)
                for k in range(1,q+1): Qu[k,j]=(s.ix[4+2*j]==0)&(cnt==k)
            def frame(f,X,v):
                if f=='*': return sum(s.fr(2*j,X,v*Fi[j]) for j in range(qb))+X(v*No[qb])
                k,d=f; rest=one
                for j in range(qb): rest=rest&~Qu[k,j]
                return sum(s.fr(2*j+d,X,v*Qu[k,j]) for j in range(qb))+X(v*rest)
            fs=['*']+[(k,d) for k in range(1,q+1) for d in (0,1)]
            w={f:(np.sqrt(qc+1) if f=='*' else 1)/Lam for f in fs}
            Sh=(s.ix[0]==z); J={'*':phi*(~No[qb]|Sh)}
            for k in range(1,q+1):
                K=sum(s.fr(2*j,lambda v:v*s.addr(j,z),phi)*(Qu[k,j]&No[j+1]) for j in range(qb)); J[k,0]=K; J[k,1]=-K
            X=[phi-s.fr(2*j+1,P,phi*No[j+1]) for j in range(qb)]; XS+=sum(map(n2,X))
            lab=s.rd(s,z)
            for Z in np.unique(lab):
                M=(lab==Z); Pi=Sh&(M|PLAIN)&Zr&s.acc(s,z,0 if PLAIN else Z); chi=phi*(Pi&M); wt+=n2(chi)
                Mf=lambda v:v*M
                g=sum(n2(frame(f,Mf,J[f]))/w[f] for f in fs); G+=g
                Sx=sum(frame(f,lambda v:Pb(P(v*M)*Zr),J[f]) for f in fs)*Pi
                rho=sum(s.fr(2*j+2,Mf,X[j])-s.fr(2*j+1,Mf,X[j]) for j in range(qb))*Pi
                err=max(err,n2(chi-Sx-rho)**.5); R+=n2(rho)
                if exact and n2(chi)>1e-12:
                    op=LinearOperator((s.dim,s.dim),dtype=complex,matvec=lambda v:(sum(w[f]*frame(f,Pb,v.reshape(s.sh)*Pi) for f in fs)*Pi).ravel()+tau*v)
                    sol,_=cg(op,chi.ravel(),rtol=1e-7,maxiter=80); F=tau*np.vdot(chi.ravel(),sol).real; Fs+=F
                    slack=min(slack,tau0*g+n2(rho)-F)
        return dict(weight=wt,sumF=Fs,tauL2=tau0*Lam**2,g=G,L2=Lam**2,rho=R,rho_bound=16/s.N*qb*XS,XS=XS,iderr=err,minslack=slack)
def lk(s,xs,y): # least x in xs with D_x=y else -1
    r=-1
    for x in reversed(xs): r=np.where(s.ix[s.d0+x]==y,x,r)
    return r
def rd2(s,root): # two levels: cells 0,1 place root (cell j names digest j at place child = cell 2); also reads another coin cell
    a=lk(s,[0,1],root); c=np.where(a>=0,lk(s,[2],a),-1); return (a+1)*4+(c+1)
def rd2c(s,root):
    o=s.ix[s.c0+(root+1)%s.nz]%2; return rd2(s,root)*2+o*(lk(s,[0,1],root)>=0)
def rd1(s,root): return lk(s,list(range(s.nx)),root)+1
def racc(s,z,Z):
    r=np.random.default_rng(7+z+10*int(Z)); sh=[1]*len(s.sh)
    for a in [1,2,3]+list(range(s.c0,len(s.sh))): sh[a]=s.sh[a]
    return r.random(sh)<.6
pr=lambda n,d: print(n,{k:round(float(v),5) if k!='iderr' else float('%.1e'%v) for k,v in d.items()},flush=True)
mode=sys.argv[2]
if mode=='A':
    pr('A N2 C4 b1 qb2 identity only',Toy(2,4,1,2,3,2,rd2c,acc=racc).run(.1,2,2,exact=False))
    pr('A N2 C4 b1 qb1',Toy(2,4,1,2,3,1,rd2c,acc=racc).run(.1,1,1))
if mode=='B':
    pr('B N4 C2 qb1',Toy(4,2,0,4,2,1,rd1,acc=racc).run(.1,1,1))
    pr('B N4 C2 nz2 qb2',Toy(4,2,0,2,2,2,rd1,acc=racc).run(.1,2,2))
