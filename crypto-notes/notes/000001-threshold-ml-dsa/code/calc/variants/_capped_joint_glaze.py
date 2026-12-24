"""Glaze's cost model, for capped_joint.py: the fit of hints, the cap of the key check, the clipped mass of a summed score with cheaters,
the bytes of a secret exponential on each engine, and the variance of a signer's rest. glaze_hint_rates.py sets the curve of hints beside
the measured rules of Rime and Glaze, steered_hints.py computes the grid for a centred row on a model, and key_check_cap.py the fits of the cap.
capped_joint.py tests the model against printed rows."""
import importlib
import math
import sys
from math import comb
from pathlib import Path

import numpy as np
from scipy.integrate import quad
from scipy.interpolate import RegularGridInterpolator
from scipy.optimize import minimize
from scipy.special import gammaln, ndtr, ndtri
from scipy.stats import chi

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "moulin"))
M = importlib.import_module("_majority_model")
vp, vq, per, folds, TAG, HASH, NONCE, E, seal, coin = (getattr(M, x) for x in "vp vq per folds TAG HASH NONCE E seal coin".split())
LN2=math.log(2); TAU=49
# ---- the chance that hints fit: a curve through eleven nodes, which are constants of the model, and a grid by the widths of five rows and of a centred row
H=np.array([21000,21500,22000,22500,23000,23500,24000,24500,25000,25500,26000.]); RATE=np.array([.9695,.9541,.9372,.9157,.8880,.8506,.8114,.7688,.7169,.6604,.6053])
co=np.polyfit(H,ndtri(RATE),2)
def p_hint(h,g=1.0): return float(ndtr(np.polyval(co,h/g)))
h5=[23000, 25000, 27000, 29000, 31000, 33000, 35000, 37000]; h0=[30000, 40000, 50000, 60000, 70000, 80000]
cen=RegularGridInterpolator((np.array(h5,float),np.array(h0,float)),ndtri(np.array([
    [.9952, .9930, .9893, .9840, .9750, .9585],
    [.9761, .9686, .9562, .9407, .9190, .8826],
    [.9191, .9007, .8741, .8433, .8024, .7428],
    [.8014, .7675, .7288, .6828, .6270, .5524],
    [.6209, .5800, .5346, .4835, .4253, .3557],
    [.4185, .3790, .3351, .2937, .2477, .1973],
    [.2416, .2117, .1817, .1526, .1237, .0935],
    [.1182, .1005, .0835, .0677, .0525, .0379]])))
FIT={0:(0.00088877,0.0376128,1.2740586),1:(0.00064219,0.0392611,1.2777170)}      # the cap of a rest against the normal quantile, up to 0.015 low at the shapes of Glaze's rows
cap=lambda n,st=0: float(np.polyval(FIT[st],-ndtri(0.02/n)))
# ---- the clipped mass of the summed score
DIM=257; SLACK=1+5/4096; CAPTAIL=2.0**-78
def corrupt_pmf(cells,step,lo,hi):
    # law of xi R / B for a cheater: xi = first coordinate of a uniform unit vector, R pushed to the better end of its cell
    # cells = (m, levels): m equal cells, the top one split again into m, levels times
    m,lev=cells if isinstance(cells,tuple) else (cells,1); tail=[1-k/m for k in range(m)]; pr=[1/m]*m
    for l in range(1,lev):
        pr.pop(); base=m**-l; tail+= [base*(1-k/m) for k in range(1,m)]; pr+=[base/m]*m
    edges=np.append(chi.isf(np.array(tail),DIM),chi.isf(CAPTAIL,DIM)); edges[0]=chi.ppf(CAPTAIL,DIM); cells=len(pr)
    x=np.arange(lo,hi,step); lp=np.full(x.shape,-np.inf)
    c=gammaln(DIM/2)-gammaln((DIM-1)/2)-0.5*math.log(math.pi)
    for j in range(cells):
        R=np.where(x>0,edges[j+1],edges[j])*SLACK; u=x/R
        l=np.where(np.abs(u)<1,c+(DIM-3)/2*np.log(np.maximum(1-u*u,1e-300))-np.log(R),-np.inf)+math.log(pr[j])
        lp=np.logaddexp(lp,l)
    return x,lp+math.log(step)
_c={}
def lmgf_table(cells):
    if cells not in _c: _c[cells]=corrupt_pmf(cells,0.004,-26,26)
    return _c[cells]
def clip_mass(T,B,L,cells,tol,nc):
    # E (exp(x - L) - 1)_+ for x = honest N(-B^2/2, B^2) terms plus nc cheaters' scores, by a tilted convolution
    x,lp=lmgf_table(cells); lam=(L+T*B*B/2)/(T*B)       # tilt in units of 1/B
    st=x[1]-x[0]; w=lp+lam*x; m=w.max(); p=np.exp(w-m); Z=p.sum(); p/=Z; lZ=m+math.log(Z)
    n=1<<int(math.ceil(math.log2(len(x)*4))); mu=(p*x).sum(); i0=int(round((mu-x[0])/st))
    a=np.zeros(n); a[:len(p)]=p; a=np.roll(a,-i0); f=np.fft.rfft(a)**nc
    h=T-nc; k=np.fft.rfftfreq(n,st)*2*math.pi; f*=np.exp(-h*k*k/2)
    d=np.maximum(np.fft.irfft(f,n),0); idx=np.arange(n); idx=np.where(idx>n//2,idx-n,idx)
    y=nc*x[i0]+h*lam+idx*st                                   # sum in units of B
    s=B*y-T*B*B/2+nc*tol-L; ok=s>0
    val=(d[ok]*np.exp(-lam*(y[ok]-y[ok].min()))*np.expm1(s[ok])).sum()
    return math.log(max(val,1e-300))-lam*y[ok].min()+nc*lZ+h*lam*lam/2
# ---- the secret exponential: its length, and kB sent and received on ring-LWE, with helpers, and in a pool on majority Moulin's Shamir engine
W=3.5; TOL=0.004; ETA=1.005; OM=1200.; POOL=10000
RANGE=0.157      # the largest B that Glaze's proof covers: past it an honest proof may fail with a chance over 2^-165 (vole_relation.py)
def levels(sd,L,lq,bud):
    low=lambda E: quad(lambda a: math.exp(-L-a)*ndtr(-(E-L-a+sd*sd/2)/sd),0,W)[0]
    return next(m for m in range(1,99) if low(m*LN2)*2**lq<=bud)
LINK=[158*5+49*20,158*5]
def settled(gap,i): return abs(gap)<.02 or (i>3 and gap<0)   # gap: log2 of the attempts of a row over those that its level covers; the count is taken again until this holds
def gate(m,eng):
    if eng=='ring': u=(163*(m+7)+49*7+207*(m+10)+LINK[0])/8e3; d=(158*(m+7)+158*(m+10)+LINK[1])/8e3; return u+2200/POOL,d+3200/POOL      # kB once for a pool; received, the mean of the engine's rows at 8 and 12 signers
    u=88*((m+7)+1+(m+14)+4)/8e3; return u+100/POOL,u+100/POOL
def run(f,m,src,wmask,kept,opened,products,rounds):
    # one dealer of a run with these counts modulo P: (sent, received) up to and with the commit point
    k1,k2=folds(products); tags=TAG*(m-1); w=f+1; d=2*f+1; work=src+wmask+2*E*(2+k1+k2)
    up=NONCE+HASH*(m-1)+tags+(f-1)*(vp(per(work,w))+vq(per(2*E,w)))+(m-f-2)*(vp(per(kept+E,w))+vq(per(2*E,w)))+sum(vp(x) for x in opened)
    up+=coin(E)+vp(E*(2*k1-2))+vp(E)+vp(2*E*k2)+vp(E)+tags+vp(5*E)+vq(2*E)+tags+seal(m,rounds)
    dn=NONCE*m+3*tags+sum(vp(x) for x in opened)+(f-1)*(vp(per(work,w))+vq(per(2*E,w)))+(f-1)*(vp(per(kept+E,w))+vq(per(2*E,w)))
    dn+=d*(3*vp(E)+vq(2*E))+vp(E*(2*k1-2))+vp(2*E*k2)+d*(vp(5*E)+vq(2*E))+(m-d)*coin(E)+(rounds+2)*64*m+rounds*48
    return up,dn
def pool(f,m,n,K):
    # K exponentials with a chain of n bits: n + 7 signs; 15 products for the monomials of 3 and 4 signs; n - 2 links of the chain, one round each;
    # one last relation (outer link plus the table's bilinear form) under an output mask; four masks mu; then roots, toss and OpenLong of 4K link values
    opened=[(n+7)*K]+[K]*(n-2)+[15*K]+[K]; rounds=3+(n-1)+6+1
    up,dn=run(f,m,(n+7)*K,(n+13)*K,5*K,opened,(2*n+28)*K,rounds)
    tags=TAG*(m-1); up+=vp(4*K)+vp(per(4*K,f+1))+2*tags+seal(m,7)+5*(64+tags); dn+=(2*m-1)*vp(per(4*K,f+1))+2*tags+7*64*m+5*(64*m+tags)
    return up,dn,rounds+7
# ---- the variance of a signer's rest, in units of a hard key, among Tp >= T signers, for pieces that T - 1 parties lack and group estimates.
# p splits the precision between the prior and each type of estimate. Only the weights are chosen for each set.
def feats_for(T,N,Tp,types):
    f=T-1; A=[a for a in range(0,Tp) if 0<=f-a<=N-Tp and a<=f]
    cnt=np.array([comb(Tp-1,a)*comb(N-Tp,f-a) for a in A],float); M=np.array([1/(Tp-a) for a in A])
    feats=[]
    for ti,(g,j) in enumerate(types):
        for gs in range(0,g):
            go=g-1-gs
            for js in range(0,j+1):
                jo=j-js
                size=comb(Tp-1,gs)*comb(Tp-1-gs,js)*comb(N-Tp,go)*comb(N-Tp-go,jo) if gs+js<=Tp-1 and go+jo<=N-Tp else 0
                if size==0: continue
                n=np.array([comb(Tp-1-a,gs)*comb(a,js)*comb(N-Tp-(f-a),go)*comb(f-a,jo) for a in A],float)
                feats.append((ti,n,size))
    return A,cnt,M,feats
def rest(T,N,Tp,types,p):
    m=N-T+1; cost=np.array([comb(m,g)*comb(T-1,j) for g,j in types],float)
    A,cnt,M,feats=feats_for(T,N,Tp,types); gam=1/p[0]; v=cost/np.maximum(p[1:],1e-12)
    if not feats: return gam*(cnt*M*M).sum()
    F=np.array([n for _,n,_ in feats]); R=np.diag([s*v[t] for t,_,s in feats])
    sq=np.sqrt(gam*cnt); Am=np.vstack([(F*sq).T,np.sqrt(R)]); y=np.concatenate([M*sq,np.zeros(len(feats))]); sc=np.linalg.norm(Am,axis=0)
    w=np.linalg.lstsq(Am/sc,y,rcond=None)[0]; return ((Am/sc@w-y)**2).sum()
def opt(T,N,types,obj,seeds=6):
    # obj(p) -> value to minimise; p on the simplex (1/alpha, cost_t/v_t)
    best=None
    for s in range(seeds):
        f=lambda x: obj(np.exp(x-x.max())/np.exp(x-x.max()).sum())
        r=minimize(f,np.random.default_rng(s).normal(size=len(types)+1),method='Nelder-Mead',options=dict(xatol=1e-7,fatol=1e-10,maxiter=40000))
        if best is None or r.fun<best.fun: best=r
    p=np.exp(best.x-best.x.max()); p/=p.sum(); return best.fun,p
