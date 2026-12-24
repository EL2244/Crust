# One cell of the compressed oracle: largest ratio of each squared norm to its bound (2e, 3e, 2e+4e^2, e) on random value sets.
import numpy as np
rng=np.random.default_rng(1);w=[0]*4
for it in range(3000):
  b=rng.integers(2,6);N=2**b;ph=np.r_[np.ones(N)/N**.5,0];bo=np.r_[np.zeros(N),1];al=ph-bo;S=np.eye(N+1)-np.outer(al,al);c=rng.integers(1,N)
  O=np.diag([(-1)**bin(c&x).count('1') for x in range(N)]+[1]);U=S@O@S;j=rng.random(N)<rng.random()
  if not j.any():continue
  e=j.mean();Jm=np.diag(np.r_[j,0]*1.);I=np.eye(N+1);R=I-np.outer(ph,ph);nr=lambda A:np.linalg.norm(A,2)**2
  for i,v in enumerate([nr(Jm@S@(I-Jm))/(2*e),nr(Jm@(U-np.outer(ph,ph))@(I-Jm))/(3*e),nr(Jm@U@(I-Jm)@R)/(2*e+4*e*e),nr((Jm@S-Jm)@R)/e]):w[i]=max(w[i],v)
print('largest ratios',' '.join('%.4f'%x for x in w))
