# levels.py: log2 of the work at which each bound reaches 1, 1/2 and 2^-20, for 2^30 keys, with every game at its value for a random function.
# prf = 165 is a hypothesis of the calculation for the recursive design's sets: their PRF terms are multiplied by 2^30.
# The hypothesis covers at most 2^69 inputs per secret, where a generic search costs at least 187 bits. The row 'PRF 128' shows the narrow set at 128.
# From the ledger's set W (quantum-ledger-reductions-set): 63,488 columns, 18 ground bits in the first round, 120.2 and 106.4 classical bits, 63.3 quantum.
from math import *; import numpy as np
from frontier_flat import cover,R,lf
N=2.0**30
def X2(H,a,k):
    t=2.0**a; lam=2.0**(64-H); e1=-np.expm1(R*log1p(-1/t)); e2=1-2*np.exp(R*log1p(-1/t))+np.exp(R*log1p(-2/t)); e=-lam+R*log(lam)-lf+k*np.log(e1/t+(1-1/t)*np.maximum(e2,1e-300)); m=e.max(); return -(m+log(np.exp(e-m).sum()))/log(2)
def solve(f,p):
    a,b=0,300
    for _ in range(80):
        c=(a+b)/2; a,b=(c,b) if f(2.0**c)<p else (a,c)
    return floor(a*10)/10
def row(nm,n,s,n1,w,H,a,k,z,cr,prf=165,SE=0,v=68):   # cr = 1: recursive design, with a collision term and 6 (one-key games) or 5 PRF terms of prf bits
    X=2**-cover(H,a,k); x2=2**-X2(H,a,k); base=max(2.0**-n+2.0**-s,2.0**-n1)
    e2=min(th+N*2.0**-H*x2/(4*(th*2**z-X))*2.0**-z for th in [base*2**(i/50) for i in range(0,400)] if th*2**z>X*1.0001); e1=2.0**-176 if cr else N*2.0**-256
    c=lambda t:cr*t*t/2.0**257
    tcr=max(2.0**-n,2.0**-n1); per=(5*2.0**-prf if cr else 2*2.0**-256)+X*2.0**-z+((w-2)+2)*(v if SE else 1)*2.0**-s+3*2.0**-s
    A=lambda t:c(t)+N*t*(tcr+per+cr*2.0**-prf); M=lambda t:c(t)+t*(tcr+N*per+N*2.0**-256); M2=lambda t:c(t)+t*(2*tcr+N*per)
    B=lambda t:t*(e1+e2); Bq=lambda q:(2*q*(sqrt(e1)+sqrt(e2)))**2
    print('%-8s X %.1f X2 %.1f e2 %.3f |'%(nm,-log2(X)+z,-log2(x2),-log2(e2)),'A',*[solve(A,p) for p in(1,.5,2**-20)],'| M',*[solve(M,p) for p in(1,.5,2**-20)],'(const 2:',solve(M2,1),') | B',*[solve(B,p) for p in(1,.5,2**-20)],'| Bq',*[solve(Bq,p) for p in(1,.5,2**-10,2**-20)])
    return A(1),M(1)
print('set: cover X, X2, eps_2 | A one-key games | M games on N parameters | B random function | Bq quantum; at 1, 1/2, (2^-10,) 2^-20')
unit={}   # the bounds A and M at one unit of work
for r in(('All 20',160,160,160,4,65,8,28,0,0),('P0',128,168,128,4,65,8,28,0,0),('S0, R13',128,128,128,4,65,8,22,0,0),('S18, A18',144,144,144,4,65,8,25,0,0),('S18x11',144,144,144,4,66,8,23,0,0),('F21',128,128,128,4,63,7,34,0,0),('All 21',168,168,168,4,65,8,30,0,0),('wide',192,192,152,4,64,8,26,11,1),('narrow',128,192,128,4,64,8,28,8,1)): unit[r[0]]=row(*r)
row('PRF 128',128,192,128,4,64,8,28,8,1,128)
row('SE',256,256,128,4,65,8,28,0,0,SE=1)
for T in(120.2,106.4):
    E=2*T+log2(63489)-18; print('T',T,'mean time of the extractor %.1f'%E,'late terms: Z %.1f'%(E-256),'SE at L = 255, 253.6:',*['%.1f'%(.5+log2(2**E+2**224)-L) for L in(255,253.6)])
for nm,e in(('16 B',126.99),('18 B',142.99),('21 B',166.91)): print(nm,'quantum, 8q queries:',*[floor(10*((e-2-s)/2-3))/10 for s in(1,10,20)],'floor at 8 x 2^64: %.1f'%(136-e))
x=60
while .5*2**(2*(x-63.3))+4*(8*(2**x+2**64))**2*2**-142.99<.5: x+=.001
print('18 B joined to 63.3 at T = 8(q+2^64): %.2f'%x)
import sys; sys.path.insert(0,'../../../systems/flat-parameter-set'); import chained_cells as cc
cc.table('six events, signer S0',cc.six_events,[('W',cc.W),('A',cc.A)],[('ideal oracles',1,1),('chained, 4T',4,4)])
print('8 test bits: passing share %.4f, mean randomizers %.3f, log2 of the Chernoff exponent at 0.631 and 1.59: %.2f'%(1-(1-2**-8)**256,1/(1-(1-2**-8)**256),log2((1.59*.631-1)**2/(2*1.59*.631)*2**64/log(2))))
for L in(255,253.6): print('wide TCR at L = 2^%s: parameters 2^%.1f, random function %.3f, with the sponge term %.3f'%(L,30+log2(2**(L-224)+2),2**(L-256),2**(L-256)+2**(2*L-509)))
for nm,b,c in(('S0',94.99,104500),('A18',110.98,117500),('P0 on N parameters',127.91,110500)): print(nm,'void past 2^%.1f signatures; at 2^94: %.1f'%(b-log2(c),94+log2(c)-b))
for tr in(1586,1067,787,376): print('refusal of some key at',tr,'tries: 2^%.0f'%(2**24*log1p(-1/tr)/log(2)+96.1))
for nm,H,h,a,k,v in(('S0',65,5,8,22,68),('P0, SE',65,5,8,28,68),('All 21',65,5,8,30,88)):   # a key's table: FORS leaves and nodes, then chains, leaves and nodes of every layer
    t=log2(2**H*(k*(2**(a+1)-1)+1)+sum(2**(H-h*l)*(3*v+2) for l in range(H//h))); print('%s, %d FORS trees: table 2^%.1f entries, for 2^30 keys 2^%.1f, for 2^61 keys 2^%.1f'%(nm,k,t,t+30,t+61))
print('honest calls at 2^94 signatures: 2^%.1f'%(94+log2(117500)))

# The ledger's bound on theft for set W, with the value of Theorem 1 in place of S0's 126.9 bits.
for nm, e in (
    ('P0, N parameters', unit['P0'][1]),
    ('All 20, one-key games', unit['All 20'][0]),
    ('S0, one-key games', unit['S0, R13'][0]),
):
    bound = lambda T, p, s, u: cc.six_events(T, p, s, u) + s * T * (e - 2**-126.9)
    cc.table('%s, %.2f' % (nm, -log2(e)), bound, [('W', cc.W)], [('ideal oracles', 1, 1)])

# Bytes that a first stage on F stores: every entry of one key's table and every secret, at the inner width.
for nm, k, v, s in (('S0', 22, 68, 16), ('S18', 25, 76, 18), ('All 20', 28, 84, 20), ('P0', 28, 68, 21)):
    keys = sum(2 ** (65 - 5 * l) for l in range(13))
    print('%s: stored table 2^%.1f bytes' % (nm, log2(s * (2**65 * (k * (3 * 2**8 - 1) + 1) + keys * (4 * v + 2)))))

# Theorem 1 with the generic quantum values: UD is 12 q / 2^(s/2), and Lemma 2(b) gives 4 q^2 / 2^n.
ud = lambda q, s: 2 * N * 12 * q * 2.0 ** (-4 * s)
print('quantum UD term reaches 1 at', *['%d B %.1f' % (s, solve(lambda q: ud(q, s), 1)) for s in (16, 18, 20, 21)])
print('P0: that is 2^%.1f signatures' % (-log2(ud(1, 21)) - log2(110500)))
q = 2.0**67
print('at 2^67 queries, log2 of UD:', *['%d B %.1f' % (s, log2(ud(q, s))) for s in (18, 21, 25, 26)])
print('  of eta:', *['%d B %.1f' % (n, log2(4 * q * q) - 8 * n) for n in (17, 18)])
