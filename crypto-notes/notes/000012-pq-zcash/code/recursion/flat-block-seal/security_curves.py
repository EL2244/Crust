# Numbers of random-oracle queries at which the seal's extraction bound (Theorem 2) reaches 1/2, in log2.
# Before constants, round error 2^-128 (P1) allows about 2^64 quantum queries, and 2^-256 (P2) about 2^128.
# Honest queries: C = 2^62.3 is 50 years at the high budget; h is honest work and extraction over 50 years at the three budgets.
from math import log2,sqrt
print('F0 round',log2(256*11/2**192))
def root(f):
    lo,hi=0,200
    for _ in range(100):
        m=(lo+hi)/2
        if f(2**m)>.5:hi=m
        else:lo=m
    return round(lo,2)
def qb(T,C,e,p,pl):
    t=T+C;return 8/9*(1+t*p)**2*t**3*p+(T*sqrt(max(2*e+4*e*e+3*pl*t,3*p*t))+sqrt(e*C)+C*sqrt(2*p*t))**2
for nm,e,p,pl in(('P1',2.**-128,2.**-256,2.**-256),('P2 512-bit links',2.**-256,2.**-384,2.**-512),('P2',2.**-256,2.**-384,2.**-384)):
    print(nm,'classical',root(lambda C:C*e+C*C*p/2),'quantum',[root(lambda T:qb(T,C,e,p,pl)) for C in(1,2**62.3)],'honest calls alone',log2(qb(0,2**62.3,e,p,pl)))
e=2.**-128
print('end to end: classical',root(lambda C:2*C*e+C*C*e*e),'quantum steps',[(c,h,root(lambda T:(c*(T+2**h)**2+2*T*T)*e),c*4**h*e) for c in(8,10) for h in(0,57.3,60.3,63.3)],'two budgets',root(lambda T:4*T*T*e))
print('log blocks in 50 years',log2(50*365.25*86400/75))
print('years of honest work at the high budget until the total passes 1/2',50*sqrt(.5/(10*4**63.3*e)))
print('without quantum RAM, log T at which the scans cost 2^62 calls: empty database',(62+16-9)/2,'; 2^59.3 entries',62+16-9-59.3)
print('320 t^2 eps reaches 1/2 at log t',root(lambda t:320*t*t*e))
