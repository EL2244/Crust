"""table_check.py: the fixed-point tables of certificate.cpp (same recurrences, long double) against exact integers, on 24 random entries a layer: 2^(lower) <= C(a,b), C(n,j) <= 2^(upper), tested as integer inequalities at 2^-10 bit."""
import numpy as np, random
from math import comb
S = 2**30; up = lambda x: int(np.ceil(x * S)) + 2; dn = lambda x: int(np.floor(x * S)) - 2; lg = lambda v: np.log2(np.longdouble(v)); bad = cnt = 0; random.seed(1)
def ilg(x):   # floor(1024 log2 x) by integers: top 80 bits, ten squarings
    s = max(0, x.bit_length() - 80); lo, hi = (x >> s)**1024, ((x >> s) + 1)**1024
    return lo.bit_length() - 1 + 1024 * s, hi.bit_length() + 1024 * s
for l in open('layers.txt'):
    _, n, k, L, A = map(int, l.split()[:5]); fu, fd, nu = [0], [0], [0]
    for i in range(1, A + 1): fu.append(fu[-1] + up(lg(i))); fd.append(fd[-1] + dn(lg(i))); nu.append(nu[-1] + up(lg(n - i + 1)))
    for _ in range(12):
        j = random.randrange(1, A + 1); a = random.randrange(1, A + 1); b = random.randrange(a + 1); lo, hi = ilg(comb(n, j)); l2, h2 = ilg(comb(a, b)); cnt += 2
        u = nu[j] - fd[j]; v = max(0, fd[a] - fu[b] - fu[a - b]); bad += (u >> 20) < lo or (u >> 20) > hi; bad += (v >> 20) > h2 or (v >> 20) < l2 - 1
print('entries', cnt, 'outside 2^-10 bit of the exact value', bad)
assert cnt > 0 and bad == 0
