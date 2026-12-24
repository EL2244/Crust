#!/usr/bin/env python3
# key search, decider and entry, on explicit vectors. Keys of lam bits; random state, random positive block energies.
import numpy as np
rng=np.random.default_rng(1)
def rot(psi,Y,j):
    v=psi.copy()
    for _ in range(j): v=np.where(Y,-v,v);v=2*psi*np.vdot(psi,v)-v
    return v
def seek(mark):   # exact search tuned to one key: amplitudes on (key, qubit)
    K=len(mark);th=np.arcsin(K**-.5);j=int(np.ceil((np.pi/2/th-1)/2-1e-12));r=np.sin(np.pi/2/(2*j+1))/np.sin(th)
    psi=np.kron(np.ones(K)/K**.5,[np.sqrt(1-r*r),r]);return rot(psi,np.kron(mark,[0,1])>0,j),2*j+1
def seek2(mark):   # Seek': chance to find one of several keys
    K=len(mark);m=int(np.ceil((K/2)**.5));psi=np.ones(K)/K**.5;return np.mean([np.sum(rot(psi,mark>0,j)[mark>0]**2) for j in range(m)])
w=1;bad=0
for lam in range(2,11):
    K=2**lam;e=np.zeros(K);e[3]=1;v,c=seek(e);bad=max(bad,1-v[7]**2);assert c<=np.pi/2*K**.5+2
    for k in sorted({1,2,3,K//4,K//2,3*K//4,K-1,K}): e=np.zeros(K);e[:k]=1;w=min(w,seek2(e))
print("Seek: worst miss on one key %.1e; Seek': least chance %.3f"%(bad,w))
lo=9;hi=0;prop=0;cases=0;over=0;mut=0
for it in range(1500):
    n=int(rng.choice([4,8,20,24,48,90,200]));ms=[m for m in range(1,9) if (4*m*m-1)/3/n<=.25];m=int(rng.choice(ms));a=(4*m*m-1)/3/n;a1=a*(1-1.1*a)
    O=5;NL=2*n;K=8;pf=rng.choice([.5/n,2/n,.1,.5,1.]);kind=np.where(rng.random(NL)<pf,rng.integers(0,3,NL),3+(rng.random(NL)<rng.choice([0,.05])))   # 0 no key, 1 one invalid, 2 two invalid, 3 one valid, 4 valid+invalid
    G=[]
    for k in range(5):
        mk=np.zeros(K);mk[:[0,1,2,1,2][k]]=1;v,_=seek(mk);val=np.zeros(K);val[0]=k>=3;G.append((v,np.kron(val,[1,1])==0))
    phi=rng.normal(size=O)+1j*rng.normal(size=O);phi/=np.linalg.norm(phi);acc=rng.random(O)<.8
    sh=np.zeros((O,NL),bool)
    for o in range(O):
        if acc[o]: sh[o,rng.choice(NL,rng.integers(1,n+1),replace=False)]=1
    psi=np.zeros((NL+1,O,2*K),complex);Y=np.zeros(psi.shape,bool);H=[];Gam=0
    for u in range(NL):
        psi[u]=np.outer(phi*sh[:,u],G[kind[u]][0])/n**.5;Y[u]=G[kind[u]][1][None,:]&sh[:,u][:,None]
        X=(rng.normal(size=(O,O))+1j*rng.normal(size=(O,O)))*sh[:,u][None,:];H.append(X.conj().T@X*rng.random()**4);Gam+=np.vdot(phi,H[u]@phi).real
    psi[NL,:,0]=phi*np.sqrt(1-sh.sum(1)/n);pT=sum(abs(phi[o])**2 for o in range(O) if (sh[o]&(kind<3)).any())
    f=psi.ravel();y=Y.ravel();sg=np.sum(abs(f[y])**2);s=en=0
    for j in range(m):
        v=np.where(y,rot(f,y,j),0);s+=np.vdot(v,v).real/m;V=v.reshape(psi.shape);en+=sum(np.vdot(V[u],H[u]@V[u]).real for u in range(NL))/m
        if sg>1e-12: prop=max(prop,abs(abs(np.vdot(v,np.where(y,f,0)))**2-np.vdot(v,v).real*sg))
    if pT>1e-9: lo=min(lo,s/(a1*pT));cases+=1;over+=n*sg>1;v=np.where(y,rot(f,y,m-1),0);mut+=np.vdot(v,v).real<a1*pT
    hi=max(hi,en/(a*Gam))
print('entry: %d cases (%d with n sigma > 1): least s/(a1 p) %.3f, largest energy/(a Gamma) %.3f, direction error %.1e; mutant (fixed j = m-1) fails %d times'%(cases,over,lo,hi,prop,mut))
