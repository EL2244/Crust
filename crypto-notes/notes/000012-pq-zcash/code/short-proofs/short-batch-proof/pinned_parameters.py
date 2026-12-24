# Parameters that give the outer commitment the fewest bytes. Each line: target bits, committed bytes, grinding bits, bytes per tree node,
# then the three best (bytes, log k, sigma, mu', r + 1, A*, Theta, strata, bits of the last round), in the notation of Section D.
from math import lgamma,log,log2
def lC(n,k): return (lgamma(n+1)-lgamma(k+1)-lgamma(n-k+1))/log(2) if 0<=k<=n else -1e18
n=65536
def paths(t):
    # t strata: sizes powers of two; a=floor(log2 t); x big strata of n/2^a, y small of n/2^(a+1): x+y/2=2^a, x+y=t
    a=t.bit_length()-1; y=2*(t-2**a); x=t-y
    return x*(16-a)+y*(15-a), x, y, a
def qbits(A,t):
    p,x,y,a=paths(t); S1=n>>a; S2=n>>(a+1)
    # maximise prod a_i/S_i with sum a_i<=A : equal a_i=A/t (capped)
    e=A/t
    if y and e>S2: e1=(A-y*S2)/x; return -x*log2(min(1,e1/S1))
    return -(x*log2(e/S1)+y*log2(e/S2))
def best(data,LAM,g,nb,g1=0):
    out=[]
    for LK in (9,10,11,12):
      k=1<<LK; col=data/k
      for s in (1,2,3,4):
        for mu in (8,16,32,64,128):
          bb=None
          for rho in range(8,k*2,max(1,k//256)):
            r=rho-1;A=k+2*r+1
            if A>n: break
            need=lC(n,A)-16*s*rho+LAM-g1
            # smallest A* >= A with lC(A*-rho,k+r)>=need
            lo=A;hi=n
            if lC(hi-rho,k+r)<need: continue
            while lo<hi:
              m=(lo+hi)//2
              if lC(m-rho,k+r)>=need: hi=m
              else: lo=m+1
            As=lo; a=max(As,k+r+7*mu)-1
            t=8
            while qbits(a,t)+g<LAM and t<200: t+=1
            if t>=200: continue
            B=t*col+paths(t)[0]*nb+nb+2*s*(k+r)+2*(k+7*mu)+16*(k//mu-1)-16-2*t*(s+1)+16*(15+2*10+2*(mu.bit_length()-1))+4
            if bb is None or B<bb[0]: bb=(round(B),LK,s,mu,rho,As,a,t,round(qbits(a,t)+g,2))
          if bb: out.append(bb)
    out.sort(); return out[:3]
for LAM in (113,120,128):
  for data in (0.6e6,0.8e6,1.0e6,1.2e6,1.4e6):
    for g,nb in ((22,28 if LAM<115 else 32),(20,32),(24,28 if LAM<115 else 32)):
      print(LAM,data,g,nb,best(data,LAM,g,nb))
