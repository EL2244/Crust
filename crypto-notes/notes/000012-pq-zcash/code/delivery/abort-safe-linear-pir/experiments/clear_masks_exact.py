# small p, exact laws.  usage: clear_masks_exact.py a (bias) | b (best advantage found by a short local search); clear masks, mu secret. v = (r', dl)
import os; os.environ['OPENBLAS_NUM_THREADS']='1'
import numpy as np, itertools, sys
from math import sqrt, log
rng=np.random.default_rng(3); al=lambda p,n:np.array(list(itertools.product(range(p),repeat=n)),dtype=np.int64).reshape(-1,n)
def primes(p,r): return [c for c in al(p,r) if all((pow(x,r)+sum(int(c[i])*x**i for i in range(r)))%p for x in range(p))]
def red(p,c,n):
    r=len(c); M=np.zeros((n,r),dtype=np.int64); v=np.eye(r,dtype=np.int64)[0]
    for e in range(n): M[e]=v; t=v[-1]; v=(np.r_[0,v[:-1]]-t*c)%p
    return M
def bias(p,n,spans):   # spans: list of generator matrices of S in F^n; max over z != 0 of Pr[z kills S]
    Z=al(p,n)[1:]; return max(np.mean([~((Z@S.T)%p).any(1) for S in spans],axis=0))
if sys.argv[1]=='a':
  print('row queries (p, a, Q, J, -log_p lam^2):',[(p,a,Q,J,round(-log(bias(p,a*Q,[np.kron(np.eye(Q,dtype=np.int64),x.reshape(J,a)) for x in al(p,a*J)]),p),2)) for p,a,Q,J in((3,2,1,1),(3,2,2,1),(3,2,2,2),(2,3,2,3),(5,2,1,2))],flush=True)
  o=[]
  for p,r,q,J,d in((3,2,1,1,2),(3,2,2,1,2),(2,3,1,1,3),(2,3,2,1,3),(3,3,1,1,3),(2,3,1,2,3),(3,2,1,2,2),(2,3,1,1,2),(2,3,1,1,1)):
    dm=q*r; M=np.hstack([red(p,c,d+dm) for c in primes(p,r)[:q]]); sp=[np.array([np.concatenate([x[j,a]@M[e:e+d]%p for a in range(2)]) for j in range(J) for e in range(dm)]) for x in al(p,J*2*d).reshape(-1,J,2,d)]
    o.append((p,r,q,J,d,round(-log(bias(p,2*q*r,sp),p),2)))
  print('polynomials (p, rho, q, J, deg bound, -log_p lam^2):',o,flush=True)
else:
  p,r,k=3,2,2; c=primes(p,r)[0]; V=np.r_[c,1]; lam=p**(-r/2)
  for T in (2,3,4):
    n=k*T; N=p**n; sh=[p]*n; G=al(p,n).reshape(N,k,T); pw=p**np.arange(n)[::-1]; ev=[G@(x**np.arange(T))%p for x in(0,1)]; f0=np.zeros((k,T),dtype=np.int64); f0[0,0]=1
    fr=np.array([[np.convolve(V,g[a]) if T>r else np.zeros(T,dtype=np.int64) for a in range(k)] for g in (al(p,k*(T-r)).reshape(-1,k,T-r) if T>r else [[0,0]])]); K=[]
    for x in al(p,k*r).reshape(-1,k,r):
        if T>r: ms=np.array([[np.convolve(m,x[a]) for a in range(k)] for m in al(p,T-r+1)])
        else: ms=np.array([[np.convolve(m,x[a])@red(p,c,3) for a in range(k)] for m in al(p,2)])   # no slack: product reduced mod V
        law=np.bincount((((f0+fr[:,None]-ms[None])%p).reshape(-1,n)@pw),minlength=N); law=law*N/law.sum()-1; e=[]
        for j,xi in enumerate((0,1)):
            u=x@(xi**np.arange(r))%p; d=np.array([u[1],-u[0]]) if u.any() else np.array([1,0]); e.append(ev[j]@d%p==0)
        K.append([np.fft.fftn((law*m).reshape(sh)) for m in(1,e[0],e[1],e[0]&e[1])])
    for w in(1,.125):
      res=[]
      for modes,nc in(((0,),4),((0,1,2),1),((0,1,2,3),1),((0,1,2),4),((0,1,2,3),4)):
        wt=[1,w,w,w*w]; b=0
        for st in range(1 if nc==1 or T==4 else 3):
            g=rng.integers(nc,size=N)
            for it in range(1 if nc==1 else 6):
                Fg=[np.conj(np.fft.fftn((g==j).reshape(sh))) for j in range(nc)]; acc=np.zeros((nc,)+tuple(sh),dtype=complex); adv=0
                for Kx in K:
                    A=np.array([[wt[m]*np.fft.ifftn(Fg[j]*Kx[m]).real.ravel()/N for m in modes] for j in range(nc)]).reshape(-1,N); t=np.abs(A).argmax(0); v=A[t,np.arange(N)]; adv+=np.abs(v).mean()/len(K)
                    if nc>1:
                        for j in range(nc):
                            for mi,m in enumerate(modes):
                                s=(t==j*len(modes)+mi)*np.sign(v)
                                if s.any(): acc[j]+=wt[m]*np.conj(np.fft.fftn(s.reshape(sh)))*Kx[m]
                b=max(b,adv)
                if nc>1: g=np.array([np.fft.ifftn(a).real.ravel() for a in acc]).argmax(0)
        res.append(round(float(b/lam),3))
      print('slack',T-r,'cell weight',w,'adv/lam: guess only; true reply + 1, 2 false pi; guess + 1, 2 false',res,'bound %.2f %.2f'%(1+sqrt(2*w/p),1+sqrt(2*w/p)+w/p),flush=True)
