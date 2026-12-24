# operator norms on one cell, the look-up step, and the coupling of slice world and ideal cipher, on exact small cases
import numpy as np, itertools
from fractions import Fraction as Fr
from scipy.stats import unitary_group as UG
rng=np.random.default_rng(1); nm=lambda A:np.linalg.norm(A,2)
# one-block norms: cell dim N+1 (last = bot), work dim 2
def cell(N):
    phi=np.ones(N+1)/np.sqrt(N); phi[N]=0; b=np.zeros(N+1); b[N]=1; a=phi-b
    return phi,b,np.eye(N+1)-np.outer(a,a)
worst=np.zeros(7)
for N in (2,4,8,32):
  phi,b,S=cell(N); W=2; I=np.eye((N+1)*W); Sx=np.kron(S,np.eye(W)); R=I-np.kron(np.outer(phi,phi),np.eye(W))
  for k in range(1,N+1) if N<=8 else (1,2,3,N//2):
    d=k/N; L=np.kron(np.diag([1]*k+[0]*(N+1-k)),np.eye(W))
    for t in range(34):
      if t<20: Os=[np.diag(rng.choice([1,-1],W)) for _ in range(N)]
      elif t<24: Os=[(-1)**(t&1)*np.eye(W)]*k+[(-1)**(t>>1&1)*np.eye(W)]*(N-k)
      else: Os=[UG.rvs(W,random_state=rng) for _ in range(N)]
      O=np.zeros(((N+1)*W,)*2,complex)
      for y,o in enumerate(Os+[np.eye(W)]): O[y*W:y*W+W,y*W:y*W+W]=o
      U=Sx@O@Sx
      r=[nm(L@(U-O))/np.sqrt(8*d),nm((I-L)@U@L)/np.sqrt(8*d),nm(L@(Sx-I))/np.sqrt(2*d),nm((I-L)@Sx@L)/np.sqrt(2*d),nm(L@(U-O)@R)/(2*np.sqrt(d)),nm(L@(Sx-I)@R)/np.sqrt(d),nm(U-L@O-(I-L)@U@(I-L))/(4*np.sqrt(d))]
      worst=np.maximum(worst,r)
print("ratio to bound: L(U-O), (1-L)UL, L(S-1), (1-L)SL, L(U-O)R, L(S-1)R, pinch:",worst.round(3))
# look-up step: T and commutator, m points a key
for N,m in ((3,2),(3,3),(4,3),(5,3),(8,2),(16,2)):
  phi,b,S=cell(N); SS=S
  for _ in range(m-1): SS=np.kron(SS,S)
  idx=list(itertools.product(range(N+1),repeat=m)); j=np.array([next((u for u in range(m) if z[u]==0),m) for z in idx])
  T=SS*(j[:,None]<j[None,:]); off=SS*(j[:,None]!=j[None,:]); nu=m/N
  best=0
  for sg in itertools.product([1,-1],repeat=m+1):
    Im=np.diag(np.array(sg)[j]); best=max(best,nm(SS@Im@SS-Im))
  print(N,m,"T",round(nm(T)/np.sqrt(2*nu),3),"T+T* ok",np.allclose(off,T+T.T),"step",round(best/np.sqrt(32*nu),3))
# coupling, exact
from collections import defaultdict
for N,m in ((3,2),(4,2),(4,3),(5,2),(5,3)):
  pf=defaultdict(Fr); pE=defaultdict(Fr); pD=defaultdict(Fr)
  perms=list(itertools.permutations(range(N))); injs=list(itertools.permutations(range(N),m))
  for E0 in perms:
    inv0={y:x for x,y in enumerate(E0)}
    for pi in injs:
      E=list(pi)
      for x in range(m,N):
        y=E0[x]
        while y in pi: y=E0[pi.index(y)]
        E.append(y)
      E=tuple(E); assert len(set(E))==N
      for ch in itertools.product(*[range(jj+1) for jj in range(m)]):
        w=Fr(1,len(perms)*len(injs))
        for jj,cc in enumerate(ch): w*=Fr(N-jj,N) if cc==jj else Fr(1,N)
        f=tuple(pi[cc] for cc in ch); pf[(E0,f)]+=w; pE[E]+=w
        for x in range(N):
          if (f[x] if x<m else E0[x])!=E[x]: pD[(E,0,x)]+=w
        for y in range(N):
          if (f.index(y) if y in f else inv0[y])!=E.index(y): pD[(E,1,y)]+=w
  print("coupling",N,m,"f,E0 uniform",len(set(pf.values()))==1 and len(pf)==len(perms)*N**m,"E uniform",len(set(pE.values()))==1 and len(pE)==len(perms),"max Pr[pt in Delta|E]",max(v/pE[k[0]] for k,v in pD.items()),"nu",Fr(m,N))
