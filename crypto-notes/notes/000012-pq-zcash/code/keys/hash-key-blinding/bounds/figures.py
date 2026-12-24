# The bounds of Sections 3 to 5 and 7 at the values that the page quotes. Bits: log2 of the budget at which a bound reaches 1.
from math import log2 as lg, sqrt, floor, comb
E=lambda x:2.0**x; p=E(-256); e=E(-132); nu=E(-264); beta=E(-121)
def bits(f):
    lo,hi=0,200
    for _ in range(60):
        m=(lo+hi)/2; lo,hi=((m,hi) if f(E(m))<=1 else (lo,m))
    return '%.1f'%(floor(lo*10)/10)
D=lambda c:c*(e+nu)+c*c*p/2; N=E(30)
T1=lambda c,m=E(64):D(c)+c*c*p+2*N*c*p+N*m*(beta+c*E(-382))+N*p   # generic collisions of two hashes
print('Theorem 1: bits',bits(T1),'| log2 N m beta',lg(N*E(64)*beta),'| log2 N p',lg(N*p),'| with 200 bits leaked',lg(N*p*E(200)))
print('a 32-byte secret, N tau/2^128: bits',bits(lambda c:N*c*E(-128)))
for L in(30,9): print('Corollary 1, 2^%d signers of a message: bits'%L,bits(lambda c:T1(c)+E(L)*c*e))
print('signers of a group, one range:',16+2*comb(16,2))
T2=lambda c,prf,n=E(40):2*c*nu+n*prf+n*(beta+3*c*p)
print('Theorem 2, twice the bound at c = 2^128, generic: log2 %.1f'%lg(2*T2(E(128),E(128)*p)),'| bits at tau/2^128',bits(lambda c:2*T2(c,c*E(-128))))
import level_terms as LT
q,c,n=E(64),E(64),E(40); d0=2*sqrt(32*nu)*min(q+c,q+sqrt((q+1)*c)); d3=6*(q+c)*(E(-115)+E(-700))
tau=(q+c)*(LT.S('K',65,230)+E(LT.g0['K']))/E(LT.g0['H'])   # a table step and a Keccak call for each step, in BLAKE3 calls
print('Corollary 2: log2 d0 %.1f'%lg(2*d0+2*d3+2*n*sqrt(q*p)+E(8)*n*sqrt(q*E(-384))+4*q*sqrt(n*p)),'| log2 tau %.1f'%lg(tau),'| log2 h0 %.1f'%lg(n*2*tau*E(-128)+n*(beta+4*c*p)))
m=E(64); z=sqrt(m*beta+m*E(107.5-382))+E(8)*m*sqrt(q*E(-384))+4*q*sqrt(m*E(-510)); c=E(107.5)
print('Theorem 3 at m = q = 2^64: log2 N z^2 %.1f'%lg(N*z*z),'| log2 of the collision part of Phi %.1f'%lg(4.3*sqrt((q+1)*c*(q+c)*p)))
U=E(40); print('Theorem 5, 2^40 groups: bits at tau/2^128',bits(lambda c:c*nu+c*e+c*c*p+2*c*E(-128)+2*U*(beta+3*c*p)+U*(5*c*E(-128)+E(12)*p)))
# Loads and budgets at which the bounds on hiding reach 1. sim: the simulator's calls for one key proof (instance.out).
sim=340+36+1+1648+34; n=E(40)
print('Corollary 1, one key: bits',bits(lambda c:D(c)+c*c*p+2*c*p+E(64)*(beta+c*E(-382))+p+c*e))
print('Theorem 2 at tau/2^128: simulator calls 2^%.1f'%lg(sim),'| idle, twice the bound: log2 %.1f'%lg(2*T2(n*sim,n*sim*E(-128))),'| vacuous from log2 N1 = N2 =',bits(lambda n:2*T2(n*sim,n*sim*E(-128),n)),'| one target: bits',bits(lambda c:2*(2*c*nu+c*E(-128)+n*(beta+3*c*p))))
def step(k): mu=-floor(-lg(k)); return (LT.S('K',mu,2*mu+100)+E(LT.g0['K']))/E(LT.g0['H'])   # tables for k steps, with delta_3 as above
h0=lambda q,c,n,P=0:(n+3*P)*2*(q+c)*step(q+c)*E(-128)+n*(beta+4*c*p)+(n*n*p if P else 0)   # P plans
print('Corollary 2: log2 of the cap on qubits',65+30,'| h0 = 1 at log2 q =',bits(lambda q:h0(min(q,E(100)),E(64),n)),'| idle, at log2 N1 = N2 =',bits(lambda n:h0(0,min(n,E(80))*sim,n)),'| log2 h0 with 2^40 plans %.1f'%lg(h0(E(64),E(64),n,n)))
L2=16+2*comb(16,2)**2; print('Lemma 6, two ranges: signers',L2,'bits',bits(lambda c:T1(c)+L2*c*e),'| 2^40 plans at tau/2^128: bits',bits(lambda c:T1(c)+E(9)*c*e+3*n*c*E(-128)))
print('Proposition 3, twice the bound at tau/2^128: bits',bits(lambda c:2*(2*c*nu+n*(beta+3*c*p)+4*n*c*E(-128)+n*(beta+3*c*p)+n*n*p)))
