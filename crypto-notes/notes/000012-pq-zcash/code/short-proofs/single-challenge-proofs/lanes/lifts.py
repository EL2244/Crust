# parity of z'(1) under power-basis and even-weight lifts; two challenges on one first message; operator norm of the challenge matrix
import numpy as np
rng=np.random.default_rng(1); l=163; kp=16; V=13
def cyc(a,b): return np.rint(np.fft.irfft(np.fft.rfft(a.astype(float))*np.fft.rfft(b.astype(float)),l)).astype(np.int64)
can=lambda x:(x-x[...,-1:])%2
mul=lambda a,b: can(cyc(a,b))
def pw(a,n):
    r=np.zeros(l,dtype=np.int64); r[0]=1
    while n:
        if n&1: r=mul(r,a)
        a=mul(a,a); n>>=1
    return r
dg=lambda s,par:2*np.rint((rng.normal(0,s,par.shape)-par)/2).astype(np.int64)+par
rnd=lambda *s: can(rng.integers(0,2,s+(l,)))
ev=lambda x: (x+ (x.sum(-1,keepdims=True)%2))%2
for mode,rep in (("power-basis lifts",lambda x:x),("even-weight lifts",ev)):
  hit=[0,0];n=0
  for tr in range(6):
    x=rnd(); xp=[pw(x,i) for i in range(kp+1)]; xi=pw(xp[kp],2**(l-1)-2)
    P0=rnd(V,kp); P1=rnd(V,kp); top=rnd()
    val=lambda P: can(sum(mul(pw(x,v*kp+i),P[v,i]) for v in range(V) for i in range(kp)))
    P1[0,0]=(P1[0,0]+val(P0)+val(P1))%2   # same value at x: both witnesses fit the simulated view
    c=dg(10.1,np.array(xp)); mu=list(rnd(V-1))+[top]
    def cols(P,mu,v):
        u=np.concatenate([P[v],mu[v][None]]);
        if v: u[0]=(u[0]+mu[v-1])%2
        return u
    z=[dg(13000,np.zeros(l,dtype=np.int64))+sum(cyc(c[i],u) for i,u in enumerate(dg(14.7,rep(cols(P0,mu,v))))) for v in range(V)]
    for b,P in enumerate((P0,P1)):
        m=[]
        for v in range(V):
            r=can(z[v]+sum(mul(xp[i],P[v,i]) for i in range(kp))+(m[-1] if v else 0)); m.append(mul(r,xi))
        assert (m[-1]==top).all()
        hit[b]+=sum(int(z[v].sum()%2==(c.sum(1)*rep(cols(P,m,v)).sum(1)).sum()%2) for v in range(V))
    n+=V
  print(mode,": bit z'(1) mod 2 predicted from true/other witness",hit,"of",n)
# two challenges on one first message; from here on the challenge matrix is e x k = 162 x 74, as for 74 lanes
k,e,m0=74,162,64; ok=0
for tr in range(20):
    r=np.rint(rng.normal(0,8.2,(k,m0))); y=np.rint(rng.normal(0,137,(e,m0)))
    co=lambda: rng.choice([-1,1],(e,k))+rng.choice([0,1],(e,k))*rng.choice([-1,1],(e,k))
    C1,C2=co(),co(); ok+=(np.rint(np.linalg.lstsq(C1-C2,(y+C1@r)-(y+C2@r),rcond=None)[0])==r).all()
print("two challenges, one m: r recovered",ok,"/20")
# operator norm over its model value sqrt(3/2)(sqrt k + sqrt e), and the mass above 1.04
s=np.array([np.linalg.norm(rng.choice([-1,1],(e,k))+rng.choice([0,1],(e,k))*rng.choice([-1,1],(e,k)),2) for _ in range(3000)]); b=1.225*(k**.5+e**.5)
print("s1(C)/model q50,q99.5,max",np.quantile(s/b,[.5,.995,1]),"Pr>1.04",(s/b>1.04).mean())
