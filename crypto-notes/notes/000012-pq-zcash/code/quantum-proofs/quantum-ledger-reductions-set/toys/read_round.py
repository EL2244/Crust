# read at a later round: Omega*, y0 chosen by ANOTHER cell; nested bound, flat bound with e0 = 4/|F| at large nu; controls
import numpy as np, math, sys
sys.argv=['x','7','4','0']; exec(open('../../quantum-ledger-reductions/toys/read.py').read().split("def case(")[0])
def case(noise,lie,own):
  Om=rng.integers(1,K,size=2);y0=rng.integers(K,size=2);val={int(Om[0])}|({int(Om[1])} if rng.random()<.6 else set());q=int(rng.integers(1,3));Us=[haar(K,noise) for _ in range(q)]
  cells=[(a,c) for a in range(K) for c in range(2)];sel=lambda a,c:(a*7>>1)&1 if own else c;bad=rng.random(K)<lie;At=[]
  for a,c in cells:
    s=sel(a,c);Pm=np.eye(K)[:,np.arange(K)^(MU[a,Om[s]]^y0[s]^int(bad[a]))];L=[np.eye(K,dtype=complex)]
    for t in range(q-1,-1,-1): L.append(L[-1]@Us[t]@(Pm if t==0 else np.eye(K))@haar(K,noise))
    At.append(L)
  tv=np.array([MU[a,Om[sel(a,c)]]^y0[sel(a,c)] for a,c in cells]);ok=np.array([int(Om[sel(a,c)]) in val for a,c in cells]);Y=np.arange(K)
  keep=np.argwhere((tv[:,None]==Y)|((tv^1)[:,None]==Y)|(rng.random((2*K,K))<.1));i,y=keep[:,0],keep[:,1];a=i//2;c=i%2;n=len(i);w=np.sort(rng.dirichlet(np.ones(q+1)*.3))
  B=sum(w[t]*(lambda M:M@M.conj().T)(np.array([At[u][t][v] for u,v in keep])) for t in range(q+1))*(c[:,None]==c[None,:])/K
  T=((tv[i]==y)&ok[i])*1.;I=np.eye(n);ph=lambda g,o:PH[MU[g,y^MU[a,o]]];X=sum(np.outer(ph(g,o),ph(g,o))*B for g in range(1,K) for o in val)/kap
  D=(a==rng.integers(K,size=2)[c])*1.;eps=1/K;out={}
  for tau in(.1,.01,.001): out['nested']=min(out.get('nested',9),eigvalsh(I-fn(X,test(tau))+tau*inv(B+tau*I)+(.03+2/(kap-1))*I-np.diag(T))[0])
  s,V=eigh(B);s=np.clip(s,0,1)
  for nu in(25.,400.,1e4,1e6):
    lam=.5;al=1+math.sqrt(nu*eps/(1+lam));G=1+nu*eps/(al-1)+1/al;c2=al/nu;r=1+c2
    for k,Xx,e0 in(('flat',X,4/K),('flat e0=0',X,0),('flat noread',0*X,4/K)):
      H=np.zeros((2*n,2*n),complex);H[:n,:n]=V.conj().T@(nu*Xx+np.diag(1-np.maximum(D,T)))@V/r+np.diag(c2/r*(nu*(1-s)+G));H[n:,n:]=np.diag(nu*s+G);o=np.diag(-nu*math.sqrt(c2/r)*np.sqrt(s*(1-s)));H[:n,n:]=o;H[n:,:n]=o
      out[k]=min(out.get(k,9),eigvalsh(H)[0]+e0-1)
  return out
for own in(0,1):
  R=[case(rng.choice([0,.05,.3,1.]),rng.choice([0,.1,.4]),own) for _ in range(40)]
  print("word chosen by",["another cell","a itself (control)"][own],{k:(round(float(min(x[k] for x in R)),4),int(sum(x[k]<-1e-7 for x in R))) for k in R[0]},flush=True)
