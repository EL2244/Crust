# Hash calls of the multiplicity trees: Theorem 4, with the list bound of Theorem 1 at N = n, W = 0 and s <= m.
# For each lambda' and choice of weights, prints the best row found at each blow-up b. Floating point.
from math import *

M, kap = 573440, 747
WEIGHTS = {'m-j': lambda m, s: [m - j for j in range(s)], 'Lemma 1': lambda m, s: [m + s - 1 - 2 * j for j in range(s)]}


# two heights: full strata at the lower one, the remaining leaves shared equally at the upper one
def filled(nmax):
    for t in range(4, 40):
        for h in range(1, 13):
            if t * 3**h <= nmax:
                yield [3**h] * t, t * h
            for r in range(1, t + 1):
                x = min(3 ** (h + 1), (nmax - (t - r) * 3**h) // r)
                if x > 3**h:
                    yield [3**h] * (t - r) + [x] * r, t * h + r


def tree(lam, b, w):
    best = (1e9,)
    for p, bits in ((65521, 16), (131071, 17), (524287, 19)):
        m = 768 // bits
        k = ceil(M / log2(p))
        l = min(p - 1, p * p // 2 // (k - 1))
        pts = 4 if bits == 16 else 2
        e = 512 // pts // bits  # evaluation points per pin call; limbs per point
        pin = pts * (e * bits - log2(ceil(k / e) - 1))
        U = [(s, sum(map(log2, w(m, s))), sum(w(m, s))) for s in range(1, m + 1)]
        for ns, H in filled(min(p, b * kap)):
            t = len(ns)
            n = sum(ns)
            base = t + H + ceil(t / 2)
            A = floor(t * 2 ** ((sum(map(log2, ns)) - lam) / t))
            if base >= best[0] or A * m < k:
                continue
            mu = l * (k - 1) // A + 1
            for s, lp, su in U:
                if log2(k - 1) + (s + 1) * log2(l) + lp > log2(n) + (s + 1) * log2(mu + su):
                    o = ceil((2 * (log2(l * (l + 1)) + 2 * (s - 1) * log2(p)) + 127) / pin)
                    best = min(best, (base + o, p, t, H, n, A, s, o))
                    break
    return best


for lam in (84, 104):
    for name, w in WEIGHTS.items():
        for b in (16, 24, 32, 48, 64, 128, 256, 1024):
            print(lam, name, 'b', b, 'calls %d p %d t %d heights %d n %d A %d s %d o %d' % tree(lam, b, w))
