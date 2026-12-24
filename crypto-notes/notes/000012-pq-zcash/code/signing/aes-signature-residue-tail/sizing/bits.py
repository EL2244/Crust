# log2 of the query count at which the oracle terms reach 1, 1/2, 2^-20; U = 2^30 keys, q = 2^94 signing calls; q rows: quantum queries, constant 6 or 10; the terms for short digests (x) are conjectured
from math import sqrt
U,q=2**30,2**94
def root(f,t,lo,hi):
  for _ in range(90):
    x=(lo+hi)/2
    if f(2**x)>t:hi=x
    else:lo=x
  return round(lo,2)
cl=lambda c,x=0,fl=0:lambda Q:c*Q/2**128+Q*Q/2**257+((Q+U)*U+2**15*(Q+q)*q)/2**256+x*Q**3/6/2**384+fl
qu=lambda c,k=6,x=0:lambda T:(sqrt(2**11*q*q/2**256+(sqrt(k*T*T*(c/2**128+q/2**256))+7*sqrt(T**3/2**256)+x*sqrt(T**3/2**192)+2*sqrt(2**11*q*T/2**256))**2)+2*T/2**128*(2**15+4+2**55))**2
for n,f in(('P, K walked',cl(1)),('short digests',cl(1,1)),('K plain',cl(7)),('P hidden',cl(2,0,q/2**128)),('K hidden',cl(9,0,q/2**128)),('K hidden walked',cl(1,0,q/2**128))):print(n,[root(f,t,60,130) for t in(1,.5,2**-20)])
for n,f in(('q P',qu(1)),('q P c10',qu(1,10)),('q K',qu(7)),('q K c10',qu(7,10)),('q short digests',qu(1,6,5))):print(n,[root(f,t,30,70) for t in(1,.5,2**-20)])
