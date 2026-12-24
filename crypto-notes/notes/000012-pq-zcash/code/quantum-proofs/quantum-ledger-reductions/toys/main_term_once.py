# N F' N <= Pm F Pm on im Pm; control: both bits at one label exceed F
import numpy as np
from numpy.linalg import eigvalsh,inv
rng=np.random.default_rng(1);w=9;c=9;bad=0
for it in range(3000):
  n=int(rng.integers(3,12));k=int(rng.integers(1,n+1));S=rng.normal(size=(n,k))+1j*rng.normal(size=(n,k));S/=np.linalg.norm(S,2);tau=10**rng.uniform(-4,0)
  F=tau*inv(S@S.conj().T+tau*np.eye(n));m=np.where(rng.random(n)<.8)[0]
  if len(m)<2:continue
  N=rng.random(len(m))<.5
  def Fp(sel):
    R=np.zeros((len(m),)*2,complex);i=np.where(sel)[0]
    if len(i):s=S[m[i]];R[np.ix_(i,i)]=tau*inv(s@s.conj().T+tau*np.eye(len(i)))
    return R
  A=F[np.ix_(m,m)];w=min(w,eigvalsh(A-Fp(N))[0]);x=eigvalsh(A-Fp(N)-Fp(~N))[0];c=min(c,x);bad+=x<-1e-9
print("least eigenvalue %.2e (>=0); control both bits: least %.3f, fails %d"%(w,c,bad))
