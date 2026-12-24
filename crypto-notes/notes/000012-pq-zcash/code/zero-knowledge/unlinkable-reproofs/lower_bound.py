# Lower bound: exact advantage of the preimage-count test, averaged over random leaf hashes.
# The test (Theorem 5) tries every salt, so all figures here are for an adversary with unlimited computation.
import numpy as np, math
def binom(n,p):
    k=np.arange(n+1); from math import lgamma
    lg=np.array([lgamma(n+1)-lgamma(i+1)-lgamma(n-i+1) for i in k])
    return np.exp(lg+k*math.log(p)+(n-k)*math.log(1-p))
def adv(n,v,S):  # n shown leaves, |V|=v, |Sigma|=S
    p=1/S; B=binom(n*(v-1),p); D=np.convolve(B,B[::-1]); c=len(B)-1
    cum=np.concatenate([[0],np.cumsum(D)])
    M=binom(n,1-p); a=0
    for m,pm in enumerate(M):
        lo=max(c-m+1,0); hi=min(c+m,len(D)-1)
        if m>0: a+=pm*(cum[hi+1]-cum[lo])
    return a
print("n |V| |Sigma| n*delta exact_adv lower(1/4 sqrt) upper(sqrt 2) ratio exact/sqrt(n delta)")
bad=0
for S in (16,32,256):
  for v in (S,2*S,16*S,64*S):
    for n in (1,2,4,16,64):
      d=S/v
      if n*d>1 or n*v>40000: continue
      a=adv(n,v,S); lo=.25*math.sqrt(n*d); bad+=a<lo
      print(n,v,S,round(n*d,4),round(a,4),round(lo,4),round(math.sqrt(2*n*d),4),round(a/math.sqrt(n*d),4))
print("violations",bad,"; limit 1/sqrt(pi) =",round(1/math.sqrt(math.pi),4))
# constant of the proof: (2/(3 sqrt 3)) (1-p) / sqrt(2 (1-p) + delta/(12 n)) at p=1/16, delta<=1, n>=1
p=1/16; print("proof constant",2/(3*math.sqrt(3))*(1-p)/math.sqrt(2*(1-p)+1/12))
print("salt as long as the digest, n shown leaves: 1-(1-1/e)^n:",[(n,round(1-(1-math.exp(-1))**n,6)) for n in (1,10,50)])
