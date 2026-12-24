#!/usr/bin/env python3
"""A prime p one bit longer than the suites' with no special form (l prime, g = 512 C, C prime), and a short t in the ideal above p
in Z[Y]/(Y^d + 1), found by BKZ; t need not generate the ideal. Checks that t has the root y and that lifts evaluate correctly.
usage: short_t.py 64 56 > t64.json; short_t.py 256 50 > t256.json   (d, block size; needs fpylll, gmpy2 and cypari2)"""
import json, math, os, random, sys
import numpy as np, gmpy2 as G, cypari2
from fpylll import IntegerMatrix, LLL, BKZ, GSO, Enumeration, Pruning
from fpylll.algorithms.bkz2 import BKZReduction
from fpylll.fplll.bkz_param import Strategy
pari = cypari2.Pari(); pari.allocatemem(2**31, silent=True)
d, beta = map(int, sys.argv[1:])
F = json.load(open(os.path.dirname(os.path.abspath(__file__)) + "/../../suites.json"))["field"]
lb, pb = int(F["l"]).bit_length(), int(F["p"]).bit_length(); l = int(G.next_prime(2**lb)); C = 2**(pb-lb-9)+1
while not (G.is_prime(C) and G.is_prime(512*l*C+1)): C += 2
p = 512*l*C+1; y = next(y for y in (pow(a, (p-1)//(2*d), p) for a in range(2, 99)) if pow(y, d, p) == p-1)
def mul(u, v):
    r = [0]*d
    for i, x in enumerate(u):
        for j, z in enumerate(v): r[(i+j) % d] += x*z if i+j < d else -x*z
    return r
ev = lambda u: sum(x*pow(y, i, p) for i, x in enumerate(u)) % p
B, n = [[p]], 1
while n < d:  # from the ideal in Z[Z]/(Z^n + 1) to the one in Z[Y]/(Y^2n + 1), Z = Y^2
    r = pow(y, d//(2*n), p); Bm = pari.matrix(n, n, [x for b in B for x in b]); v = pari.matrix(1, n, [-r]+[0]*(n-1))
    v = [int(c[0]) for c in (v-pari.round(v*Bm**-1)*Bm)]  # -r modulo the smaller ideal
    rows = [[x for c in b for x in (c, 0)] for b in B]; w = [x for c in v for x in (c, 0)]; w[1] = 1
    for i in range(n): rows.append(w); w = [-w[-2], -w[-1]]+w[:-2]  # Y^(2i) (Y - r)
    n *= 2; A = IntegerMatrix.from_matrix(rows); LLL.reduction(A); B = [list(A[i]) for i in range(n)]
tw = np.exp(1j*np.pi*np.arange(d)/d); cand = {}
def add(rows):
    for u in rows: cand[tuple(map(int, u))] = (abs(np.fft.ifft(np.array(u, float)*tw)*d).max(), math.sqrt(sum(int(x)**2 for x in u)))
def strategy(b):  # pruning for a GSA profile
    if b < 30: return Strategy(b, [], [])
    r = [1.0105**(-4*i) for i in range(b)]; gh = math.exp((2*math.lgamma(b/2+1)+sum(map(math.log, r)))/b)/math.pi; pp = []
    for f in (1.0, 1.1, 1.2):
        q = Pruning.run(f*gh, 2.0**(.2*b+8), r, .5, flags=Pruning.GRADIENT | Pruning.HALF); pp.append(Pruning.PruningParams(f, q.coefficients, q.expectation))
    return Strategy(b, [b-24] if b >= 44 else [], pp)
ST = [strategy(b) for b in range(beta+1)]
A = IntegerMatrix.from_matrix(B); M = GSO.Mat(A, float_type="d" if d <= 128 else "long double"); bk = BKZReduction(M)
basis = lambda: np.array([list(A[i]) for i in range(d)], dtype=np.int64); least = lambda: min(v[1] for v in cand.values())
for b in [*range(10, beta, 10), beta]:
    bk(BKZ.Param(b, strategies=ST, max_loops=4 if b > 45 else 8, flags=BKZ.AUTO_ABORT | BKZ.MAX_LOOPS | BKZ.GH_BND)); add(basis()[:d//2])
# Sums and differences of rotations of the shortest vectors may have flatter embeddings.
best = sorted(cand, key=lambda u: cand[u][1])[:40]; lim = (1.25*least())**2
P = np.array([np.concatenate((-np.array(u[d-k:], dtype=np.int64), u[:d-k])) for u in best for k in range(d)], dtype=np.int64)
for u in best:
    for s in (1, -1): S = np.array(u)+s*P; add(S[((S*S).sum(1) <= lim) & S.any(1)])
if d <= 64:
    M.update_gso(); rad = (1.16*least())**2; pr = Pruning.run(rad, 2**20, M.r(), 0.3, flags=Pruning.GRADIENT)
    add([np.rint(c).astype(np.int64)@basis() for _, c in Enumeration(M, nr_solutions=20000).enumerate(0, d, rad, 0, pruning=pr.coefficients)])
t = list(min(cand, key=lambda u: cand[u][0]*cand[u][1]**.5)); assert ev(t) == 0
v = [pow(y, -c, p) for c in range(d)]; x = mul(t, v); assert all(c % p == 0 for c in x)
a = pow(ev([c//p for c in x]), -1, p); mu = random.randrange(p); z = mul(t, [(mu*a*c+p//2) % p-p//2 for c in v])
assert all(c % p == 0 for c in z) and ev([c//p for c in z]) == mu
print(json.dumps(dict(d=d, beta=beta, p=str(p), l=str(l), y=str(y), t=t)))
