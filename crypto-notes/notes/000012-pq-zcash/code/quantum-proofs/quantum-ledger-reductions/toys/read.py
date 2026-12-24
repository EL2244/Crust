# read in round 1 (nested and on one energy), start, pinching control. Dense random and near-honest provers, GF(16) or GF(32). usage: read.py seed e cases
import numpy as np, math, sys
from numpy.linalg import eigvalsh, eigh, qr, inv
rng=np.random.default_rng(int(sys.argv[1])); e=int(sys.argv[2]); K=1<<e; kap=K-1; PO={3:11,4:19,5:37}[e]
def mul(a,b):
  r=0
  while b:
    if b&1:r^=a
    b>>=1;a<<=1
    if a>>e:a^=PO
  return r
MU=np.array([[mul(a,b) for b in range(K)] for a in range(K)])
def tr(a):
  t=0
  for _ in range(e): t^=a;a=MU[a,a]
  return t&1
PH=np.array([(-1.)**tr(a) for a in range(K)])
def haar(n,s):
  z=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)); w,v=eigh((z+z.conj().T)/2/math.sqrt(n)); return (v*np.exp(1j*s*w))@v.conj().T
def fn(X,f): w,v=eigh((X+X.conj().T)/2); return (v*f(np.clip(w,0,1)))@v.conj().T
def test(tau):
  mu=math.exp(-2*math.asinh(math.sqrt(tau))); n=math.ceil(5/-math.log(mu))
  def f(s): g=np.exp(2j*np.arcsin(np.sqrt(s))); return abs((1-mu)/(1-mu*g))**2*abs((1-mu**n*g**n)/(1-mu**n))**2
  return f
def case(noise,off,lie):
  # cell=(a,rest), A=y; prover adds a*Om+y0 (false on a share 'lie' of a); off: 'rest' legal, 'a' illegal offset
  Om=int(rng.integers(1,K)); y0=rng.integers(K,size=(K,2))
  if off=='rest': y0[:]=y0[0]
  q=int(rng.integers(1,3)); cells=[(a,r) for a in range(K) for r in range(2)]; Us=[haar(K,noise) for _ in range(q)]; At=[]
  bad=rng.random(K)<lie
  for a,r in cells:
    Pm=np.eye(K)[:,np.arange(K)^(MU[a,Om]^y0[a,r]^(1 if bad[a] else 0))]; L=[np.eye(K,dtype=complex)]
    for t in range(q-1,-1,-1): L.append(L[-1]@Us[t]@(Pm if t==0 else np.eye(K))@haar(K,noise))
    At.append(L)
  tru=np.array([[MU[a,Om]^y0[a,r]==y for y in range(K)] for a,r in cells]); near=np.array([[MU[a,Om]^y0[a,r]^1==y for y in range(K)] for a,r in cells])
  keep=np.argwhere(tru|near|(rng.random(tru.shape)<.15)); c,y=keep[:,0],keep[:,1]; a=c//2; r=c%2; n=len(c)
  w=rng.dirichlet(np.ones(q+1)*.3); w=w[np.argsort(w)]
  G=sum(w[t]*(lambda M:M@M.conj().T)(np.array([At[i][t][j] for i,j in keep])) for t in range(q+1))
  B=G/(2*K); Ba=G*(r[:,None]==r[None,:])/K; T=tru[c,y]*1.; I=np.eye(n)
  val={Om,int(rng.integers(K))}; ph=lambda g,o:PH[MU[g,y^MU[a,o]]]
  X=sum(np.outer(ph(g,o),ph(g,o))*Ba for g in range(1,K) for o in val)/kap
  X1=sum((lambda m:np.outer(m,m)*Ba)(sum(ph(g,o) for g in range(1,K))/kap) for o in val)
  Dset=np.zeros(2*K,bool);Dset[rng.choice(2*K,1)]=True;eps=1/(2*K);D=Dset[c]*1.
  out={}
  for nu in (4.,9.,25.):
    lam=.5;al=1+math.sqrt(nu*eps/(1+lam));e0=math.sqrt(nu)/K
    def m(X,g): return eigvalsh(nu*X+al/nu*inv(B/g+(I-B)/(nu+g))+e0*I-np.diag(np.maximum(D,T)))[0]
    g=nu*eps/(al-1)+1/al+e0
    for k,v in (('energy',m(X,g)),('rank1',m(X1,g)),('noread',m(0*X,g)),('noG',m(X,e0+1e-3))): out[k]=min(out.get(k,9),v)
  for tau in (.1,.01,.001):
    F=tau*inv(B+tau*I);E=I-fn(X,test(tau));out['nested']=min(out.get('nested',9),eigvalsh(E+F+(.03+2/(kap-1))*I-np.diag(T))[0]);out['nested_sharp']=min(out.get('nested_sharp',9),eigvalsh(E+F+.0274*I+2/(kap-1)*(I-np.diag(T))-np.diag(T))[0]);out['peek']=min(out.get('peek',9),eigvalsh(X/tau-E)[0])
    # pinching: bad set chosen by the message y
    Fp=F*(y[:,None]==y[None,:]); ep=max((tru[:,j].mean() for j in range(K)))
    out['pinched']=min(out.get('pinched',9),eigvalsh((1+ep/tau)*Fp-np.diag(T))[0]);out['unpinched']=min(out.get('unpinched',9),eigvalsh((1+ep/tau)*F-np.diag(T))[0])
  # start on the full space E=(chi,v), one round, no valid word; Jordan form: v=c*iota chi+k
  s,U=eigh(B);s=np.clip(s,0,1);chi=np.array([At[i][q][j,0] for i,j in keep])/math.sqrt(2*K);cw=abs(U.conj().T@chi)**2;b=cw.sum()
  for nu,lam,ee in ((50.,.5,.6),(400.,.25,.5),(4000.,1.,.7)):
    al=1+math.sqrt(nu*eps/(1+lam));Gi=1+nu*eps/(al-1);tau=(Gi+lam)/nu;c2=al/nu;low=0
    for si,wi in zip(s,cw):
      j=np.array([1,math.sqrt(c2),0])/math.sqrt(1+c2);k=np.array([0,0,1.]);Pv=np.array([0,math.sqrt(si),math.sqrt(1-si)]);Hb=np.diag([0,1,1.])*(nu+Gi)-nu*np.outer(Pv,Pv);Bs=np.array([j,k]);ev,V=eigh(Bs@Hb@Bs.T);low+=wi*(V[0]**2)[ev<=ee].sum()
    Gam=(1+math.sqrt(tau)+tau)*al*(cw*tau/(tau+s)).sum();out['start']=min(out.get('start',9),low-(b-Gam/ee)/(1+ee/lam));out['start_nontrivial']=max(out.get('start_nontrivial',-9),(b-Gam/ee)/(1+ee/lam))
  return out
for off in ('rest','a'):
  R=[case(rng.choice([0,.05,.3,1.]),off,rng.choice([0,.1,.4])) for _ in range(int(sys.argv[3]))]
  print("offset reads",off,{k:(round(float(min(x[k] for x in R) if k!='start_nontrivial' else max(x[k] for x in R)),4),sum(x[k]<-1e-9 for x in R)) for k in R[0]},flush=True)
