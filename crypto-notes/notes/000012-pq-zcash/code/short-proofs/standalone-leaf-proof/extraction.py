# log2 of the query count at which the extraction bounds reach 1, from the round error e and the digest density p.
from mpmath import mp,mpf,sqrt as S,log as LG
mp.prec=200
def solve(f):
    lo,hi=mpf(0),mpf(300)
    for i in range(80):
        m=(lo+hi)/2
        if f(mpf(2)**m)>1:hi=m
        else:lo=m
    return float(lo)
def Q(T,C,e,p,c=1,eta=0):  # T quantum and C classical calls; c=2 and eta>0 beside simulated proofs
    Tb=T+C;col=((1+c*Tb*p)*2/3*S(2*c*p)*Tb**1.5+S(eta*Tb))**2
    return col+(T*S(2*e+4*e*e)+S(e*C)+2*S(p/3)*Tb**1.5+S(eta)*Tb)**2
p=mpf(2)**-256;C=mpf(2)**61;eta=12*2**40*p  # 2^40 simulated proofs
for lam in (128,132):
    e=mpf(15)/16*mpf(2)**-lam
    print('lambda',lam,'classical %.2f quantum %.2f; with 2^61 honest calls: quantum %.2f floor %.2f'%(solve(lambda T:T*e+T*T*p/2),solve(lambda T:Q(T,0,e,p)),solve(lambda T:Q(T,C,e,p)),LG(Q(0,C,e,p),2)))
    print('  beside 2^40 simulated proofs: classical %.2f quantum %.2f floor %.2f'%(solve(lambda T:T*e+T*T*p+eta*T),solve(lambda T:Q(T,C,e,p,2,eta)),LG(Q(0,C,e,p,2,eta),2)))
print('e=2^-258.1, 2^128 quantum calls: bound %.2f at 392-bit digests, %.2f at 384'%tuple(Q(mpf(2)**128,0,mpf(2)**-258.1,mpf(2)**-b) for b in (392,384)))
print('e=2^-256, 384-bit digests: quantum %.2f'%solve(lambda T:Q(T,0,mpf(2)**-256,mpf(2)**-384)))
# A tape whose entropy falls short by a fraction gamma, on the main set: 64 bytes and the randomness of an attempt (tests.out)
L=8*(64+3160064);n=49152;c=S(8*L*LG(2))
print('tape of %d bits: log2 of the added advantage %.2f + log2(gamma N_P)/2; one proof at gamma=2^-32 %.2f; Theorem 5 %.2f, equal at gamma=2^%.2f'%(L,LG(c,2),LG(c,2)-16,LG(S(8*n*p),2),LG(8*n*p/c**2,2)))
