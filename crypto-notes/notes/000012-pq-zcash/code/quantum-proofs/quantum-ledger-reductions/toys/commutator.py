# names move little: exact norm of the commutator sum on one compressed cell; control: Gamma lookups priced as one, flagged above the bound 16/N for one lookup
import numpy as np
rng=np.random.default_rng(1)
def Oprime(N,eta):
    ph=np.array([(-1)**bin(y&eta).count('1') for y in range(N)]+[1.0])
    nu=np.zeros(N+1); nu[N]=1; nu[:N]=-N**-.5
    C=np.eye(N+1)-np.outer(nu,nu)
    return C@np.diag(ph)@C, np.diag(ph)
worst=0; worstSE=0
for N in (4,16,64,256):
  for G in sorted({1,2,3,8,N//2,N}):
    if G>N: continue
    w=0; wse=0
    for tr in range(12):
        eta=int(rng.integers(1,N)); Op,O=Oprime(N,eta)
        if tr<4:   # aligned with the minus signs
            neg=[y for y in range(N) if O[y,y]<0]; pos=[y for y in range(N) if O[y,y]>0]; S=(neg+pos)[:G]
        else: S=list(rng.choice(N,G,replace=False))
        k=[G,1,2][tr%3]
        lab=np.zeros(N+1,int)
        for j,y in enumerate(S): lab[y]=1+j%k
        K=np.zeros((N+1,N+1))
        for Z in set(lab):
            m=(lab==Z).astype(float); Cm=m[:,None]*Op-Op*m[None,:]; K+=Cm.T@Cm
        w=max(w,np.linalg.eigvalsh(K)[-1])
        s=(lab>0).astype(float); wse=max(wse,np.linalg.norm(s[:,None]*(Op-O),2)**2)
    print(N,G,'sum/p %.2f'%(w*N/G),'SE/p %.2f'%(wse*N/G),'control sum*N %.1f'%(w*N), 'VIOLATES 16/N' if w*N>16 else '')
    worst=max(worst,w*N/G); worstSE=max(worstSE,wse*N/G)
print('worst',worst,worstSE)
