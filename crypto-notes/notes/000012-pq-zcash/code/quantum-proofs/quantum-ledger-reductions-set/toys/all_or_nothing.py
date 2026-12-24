# all-or-nothing spine: sup of sum_{Z != bot} |[M_Z,O']v|^2 / (k p) on compressed cells (bot, two targets, rest+, rest-, inert); bound 33
# controls: (a) a missing answer is part of the label and the reading goes on (k places, one target each); (b) a place asked twice; (c) least answer, doubling not refused
import numpy as np, itertools
from scipy.sparse.linalg import eigsh
rng=np.random.default_rng(4);p=2.**-20
def cell(d):
  s=rng.choice([1,-1],2);pl=np.zeros(d);pl[1:3]=p**.5;pl[3]=(.5-p*(s>0).sum())**.5;pl[4]=(.5-p*(s<0).sum())**.5;ps=-pl;ps[0]=1;K=np.eye(d)-np.outer(ps,ps)
  return K@np.diag([1,*s,1,-1,1][:d])@K
def run(k,mode):
  d=6 if k<5 else 5;O=np.eye(1)
  for _ in range(k):O=np.kron(O,cell(d))
  P=k if mode in'ae' else 1 if mode=='o' else int(rng.integers(1,k+1));pl=np.arange(k) if mode in'ae' else rng.integers(P,size=k);out=rng.choice([0,1,2],(P+2,3),p=[.6,.35,.05]);out=out*(mode not in'oe')+(mode=='e')*rng.integers(2,size=out.shape);dep=P+(mode=='b');nx={}
  def node(pre):
    if pre not in nx:
      used=[x[0] for x in pre];fr=[q for q in range(P) if q not in used or mode=='b'];nx[pre]=(int(rng.choice(fr)),int(rng.integers(1,3)),rng.random(k+1)<.9)
    return nx[pre]
  def lab(b):
    if mode=='a':return tuple(x==1 for x in b)
    pre=()
    while len(pre)<dep:
      q,y,wf=node(pre);h=[i for i in range(k) if pl[i]==q and b[i]==y]+[k]*out[q,y]
      if not h or len(h)>1 and mode!='c' or not wf[h[0]]:return None
      pre+=((q,y,h[0]),)
    return pre
  L=[lab(b) for b in itertools.product(range(d),repeat=k)];ix={z:i for i,z in enumerate(set(L))};a=np.array([ix[z] for z in L]);g=np.array([z is not None for z in L])
  if not g.any():return 0
  X=O*((a[:,None]!=a[None,:])&g[:,None]);G=X.T@X+(X@X.T)*(a[:,None]==a[None,:])
  return eigsh(G/p,1,which='LA',return_eigenvectors=False)[0]/k if G.max()>p*1e-9 else 0
for k,n in((1,30),(2,150),(3,150),(4,30),(5,5)): print("k",k,"spine %.2f (one place %.2f, k places %.2f)"%(max(run(k,'s') for _ in range(n)),max(run(k,'o') for _ in range(4)),max(run(k,'e') for _ in range(6))),"controls a %.2f b %.2f c %.2f"%(max(run(k,'a') for _ in range(12)),max(run(k,'b') for _ in range(n)),max(run(k,'c') for _ in range(n))),flush=True)
