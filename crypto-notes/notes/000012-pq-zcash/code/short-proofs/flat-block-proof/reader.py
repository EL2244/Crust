# Estimates, as log2, the reader's products in B and its lookups.
# Protocol J: two transforms per row, folding and a locator polynomial, on domains rounded up to powers of two, as in quantum-ledger-reductions-set/honest-work.
# Protocol R: the test on all columns, transforms and a locator on one aligned block, key equations by doubling, and correction.
# "with good" adds the test that a reading is good (Section 3 of the page, History).
from math import log2 as lg,ceil
import rounds as C
from levels import shapes,bud
Jr=lambda lv,s=8:lg(sum((2**R*(s if i else 1))*D*lg(D)+2**R*N*s*(s if i else 1)+s*D*lg(D)/2+D*lg(D)**2 for i,(R,N) in enumerate(lv) for D in [2**ceil(lg(N))]))
print('J',[round(Jr(x),2) for x in ([(7,114<<17),(3,432<<14),(3,1600<<11),(3,8080<<8),(3,23056<<5)],[(7,284<<14),(3,1136<<11),(3,9088<<8),(3,36352<<5)],[(7,39<<13),(3,112<<10),(3,448<<7)])])
M=lambda n:3*n*lg(2*n)
def count(V):   # levels (w, k, n, A, J, p); p = 0 below the last level
    T=G=L=0
    for w,k,n,A,J,p in V:
        t=n*w*(2*lg(p)+32) if p else n*(16*w+70+lg(k)/2);b=1
        while -(-n//b)*(k+2*J-1)>=A: b*=2
        T+=t+4*w*(b*lg(b)+lg(J)*M(2*J)+M(k))+b*lg(b)**2+16*lg(J)*M(2*J);G+=2*w*n*lg(k);L+=n*(1+-(-16*w//88))
    return lg(T),lg(T+G),lg(L)
def level(s):
    x=C.inner(134,*s) if len(s)>6 else C.last(134,*s);return (s[0],x['k'],s[3],x['A'])+((x['j1']+4*x['j'],0) if len(s)>6 else (13,x['p']))
X=[('1024 x%s'%a,[tuple(map(int,s.split(','))) for s in b.split()]) for a,b in (('1.5',"16,15,71,49020928,51,24,17,9,14 16,10,38,10551296,28,23,17,8,16 25,4,27,1079296,11,22"),('3',"16,15,71,98041856,41,25,17,9,15 16,10,38,24772608,24,24,18,8,17 27,4,25,2019840,10,23"))]
for nm,S in [(r[2],r[5]) for r in shapes() if r[:2]==(134,72411) and r[3]==bud(r[2])]+X: print(nm,'reader %.2f with good %.2f lookups %.1f'%count(map(level,S)),flush=True)
# A step, one call of the permutation, is worth 156 products in words and 41 in gates (honest_work.out). Lookups count as steps.
for K,g,x in ((256,1,1),(1022,1.49,1),(1022,1.49,3)):   # the type with K = 1,022 has 1.49 times as many lanes
    a,b,c=count([(16,*(int(v*g) for v in (18612224,255852544*x,70971535*x**.5,1404870)),0),(16,*(int(v*g) for v in (311296,61341696*x,4612223*x**.5,193972)),0),(int(62*g),1408,1107968*x,2679,13,230)])
    print('8192 slots, levels scaled by 8, K = %d, codes x%d: steps in words %.1f, in gates %.1f; with good %.1f, %.1f; lookups %.1f'%(K,x,*(lg(2**v/p+2**c) for v in (a,b) for p in (156,41)),c))
