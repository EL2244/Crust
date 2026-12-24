# entry, one round, exact: n-1 true forms and one false form; energy on E=(chi,v), Cut shares, Amp. Controls: no read; no Cut
import numpy as np, math, sys
sys.argv=['x','5','4','0']
src=open('read.py').read().split("def case(")[0]; exec(src)
def cheb(N,x): return np.where(abs(x)<=1,np.cos(N*np.arccos(np.clip(x,-1,1))),np.cosh(N*np.arccosh(np.maximum(abs(x),1))))
def form(noise,valid,nu,lam,eps):
  Om=int(rng.integers(1,K));y0=int(rng.integers(K));W=2*K;U=haar(W,noise);At=[]
  for a in range(K): Pm=np.kron(np.eye(K)[:,np.arange(K)^(MU[a,Om]^y0)],np.eye(2));At.append([np.eye(W),U@Pm@haar(W,noise)])
  keep=[(a,2*(MU[a,Om]^y0)+b) for a in range(K) for b in range(2)];a=np.array([x[0] for x in keep]);y=np.array([x[1]//2 for x in keep]);w=[.2,.8]
  B=sum(w[t]*(lambda M:M@M.conj().T)(np.array([At[i][t][j] for i,j in keep])) for t in range(2))/K
  X=sum(np.outer(PH[MU[g,y^MU[a,Om]]],PH[MU[g,y^MU[a,Om]]])*B for g in range(1,K))/kap*valid
  chi=np.array([At[i][1][j,0] for i,j in keep])/math.sqrt(K);al=1+math.sqrt(nu*eps/(1+lam));G=1+nu*eps/(al-1)+1/al;c2=al/nu
  s,V=eigh(B);s=np.clip(s,0,1);n=len(s);r=1+c2;H=np.zeros((2*n,2*n),complex)
  H[:n,:n]=nu*V.conj().T@X@V/r+np.diag(c2/r*(nu*(1-s)+G));H[n:,n:]=np.diag(nu*s+G);o=np.diag(-nu*math.sqrt(c2/r)*np.sqrt(s*(1-s)));H[:n,n:]=o;H[n:,:n]=o
  ev,Z=eigh(H);wt=abs(Z[:n].conj().T@(V.conj().T@chi))**2;tau=(G+lam)/nu;Gam=(1+math.sqrt(tau)+tau)*al*(abs(V.conj().T@chi)**2*tau/(tau+s)).sum()
  return ev,wt,Gam,nu+G+3
nu,lam,eps,ee,e2,n,c0=60.,.5,1e-3,.55,.75,10**6,.1
for noise in (0,.1,.3):
 for ctl in ('','noread','nocut'):
  et,wt,_,nb=form(noise,ctl!='noread',nu,lam,eps);ef,wf,Gam,_=form(noise,False,nu,lam,eps);b=wf.sum();om=b-Gam/ee;s0=om/n/(1+ee/lam);m=math.ceil(.75/math.sqrt(s0));de=c0*.25*om/4/m/m
  t1,t2=math.asin(math.sqrt(ee/nb)),math.asin(math.sqrt(e2/nb));N=16*math.ceil(math.log(36/de)/(t2-t1)/16);D=(t2-t1)/2;N1=N//8+1;Np=1<<math.ceil(math.log2(9*N1));x=np.pi*np.arange(Np)/Np;fl=np.minimum(x,np.pi-x)<=t1+D
  def sh(l):
    if ctl=='nocut':return 1.
    u=math.asin(math.sqrt(max(l,0)/nb))-x;p=(cheb(N,np.cos(u)/math.cos(D))*np.sin(N1*u)/np.sin(u+1e-300))**2;return p[fl].sum()/p.sum()
  ev=np.r_[et,ef];w=np.r_[wt*(n-1),wf]/n*np.array([sh(l) for l in ev]);sg=w.sum();th=math.asin(math.sqrt(sg));Wt=np.mean(np.sin((2*np.arange(m)+1)*th)**2)
  print("noise",noise,ctl or 'full',"b %.3f Gam %.3f least true eigenvalue %.3f, low weight %.3f >= %.3f, N %d m %d, W %.3f, share false %.6f, mean min(H,1) %.3f (<= e2 %.2f)"%(b,Gam,et[0],wf[ef<=ee].sum(),om/(1+ee/lam),N,m,Wt,w[len(et):].sum()/sg,(w@np.minimum(ev,1))/sg,e2))
