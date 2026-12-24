# Bounds on theft (Section 6): bits for bare wallet proofs, and sums over three levels that only the random-oracle heuristic joins.
# A quantum entry reads: bits (log2 of the idle bound, at a budget of 2^30 calls). Nr: log2 of the number of key proofs.
from level_terms import *
N=E(30)   # keys and seeds
e=E(-132); beta=E(-121)
tri=lambda f:' / '.join(f2(sol(f,b)) for b in(1,.5,E(-20)))
# classical: L levels, slowdown 1.1 a level; two fixed hashes can collide
D=lambda c:c*(e+E(-264))+c*c*p/2
up=lambda c,L:(c*(e+E(-252)+p)+c*c*p/2)*(L>1)+(c*e+c*c*p/2)*(L>2)   # batch, block proof
rest=lambda c,L:2*N*1.1**L*c*p+E(11)*N*p                                # KMAC at tau/2^256, guesses
print('== classical, log2 calls at bound 1 / 1/2 / 2^-20')
for L,nm in((1,'bare wallet proofs'),(3,'three levels')):
    print(nm,'| generic collisions',tri(lambda c:D(c)+up(c,L)+c*c*p+rest(c,L)),'| collisions as tau/2^128',tri(lambda c:D(c)+up(c,L)+2*1.1**L*c*E(-128)+rest(c,L)))
print('bare wallet proofs, constants of the Lean theorem stepT, generic collisions',tri(lambda c:2*c*e+5/6*c*c*p+c*c*p+N*c*p))
from math import exp
print('birthday search on the message, two calls a try: log2 calls at 1/2',f2(sol(lambda c:1-exp(-c*c*p/8),.5)))
C=E(94+13.5); print('idle bound over three levels, 2^94 key proofs, generic: log2 %.1f'%lg(D(C)+up(C,3)+C*C*p+rest(C,3)+E(94)*beta))
# quantum: Theorem 3 for three formats read apart, under the reductions of the upper levels
def chain(t,st,sc,Nr):
    L=[]
    for d in st:
        o=O[d['o']]; g=E(g0[d['o']])/E(sc[d['o']!='K']); q=t/g; C=d['C']; R=q+C
        L.append((Db(o,q,C,132),dl0(o,q,C),(6 if d['two'] else 3)*R*E(-d['lp']/2)))
        t=(g+d['s'])/g*t+d['s']*C+d['h']+(min(d['x'],d['chi']*t) if d['chi'] else d['x'])   # the time of this level's reduction
    k=min(t/E(17.22-sc[0]),1e100); m=E(Nr)/N; Ph,d0,d3=L[-1]
    z=sqrt(m*beta+m*C*E(-382))+E(8)*m*sqrt(q*E(-384))+4*q*sqrt(m*E(-510))
    P=(d0+d3+sqrt(3*(Ph*Ph+E(-128))+col(t/E(15.85-sc[1]))+col(k)+4*N*k*E(-128)+N*(z+d3+sqrt(E(11)*p))**2))**2
    for Ph,d0,d3 in L[-2::-1]: P=(d0+d3+sqrt(P+Ph*Ph))**2
    return P
def bound(up,sc,Nr): st=levels(up,Nr); return lambda k:chain(k*u/E(sc[0]),st,sc,Nr)
def bits(sc,Nr): f=bound(0,sc,Nr); return fm(sol(f))+' (%.1f)'%lg(f(E(30)))
PR={'g0':(0,0),'g0/2':(1,1),'g0/4':(2,2)}   # assumed gate costs of a call: the textbook count g0, a half and a quarter of it
print('== quantum, bare wallet proofs, by load:',', '.join(PR))
for Nr in(39,60,64,65,66,67): print('2^%d'%Nr,[bits(PR[n],Nr) for n in PR], 'qubits of the tables at most 2^%d'%(max(72,ceil(lg(levels(0,Nr)[-1]['C']))+1)+30))
print('== quantum, three levels, 2^60 key proofs, log2 of the idle bound',['%.1f'%lg(bound(1,PR[n],60)(E(30))) for n in PR])
