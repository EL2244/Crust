# Hash calls of the folded Reed-Solomon trees: Theorem 4, with published list bounds. Floating point.
# A word has k coefficients and a leaf has m field elements; s is the number of interpolation variables.
from math import *
from functools import cache

M, kap = 573440, 747
PIN = 4 * (128 - log2(4480))


# two heights: full strata at the lower one, the remaining leaves shared equally at the upper one
def filled(nmax):
    for t in range(4, 60):
        for h in range(1, 13):
            if t * 3**h <= nmax:
                yield [3**h] * t, t * h
            for r in range(1, t + 1):
                x = min(3 ** (h + 1), (nmax - (t - r) * 3**h) // r)
                if x > 3**h:
                    yield [3**h] * (t - r) + [x] * r, t * h + r


@cache
def shapes(nmax):
    return [(len(ns), sum(ns), sum(map(log2, ns)), H) for ns, H in filled(nmax)]


def tree(lam, b, kind):
    best = (1e9,)
    for w in (1, 2, 3, 4):
        bw = 256 + 512 * w
        for t, n, sl, H in shapes(b * kap * 768 // bw):
            base = t * w + H + ceil(t / 2)
            A = floor(t * 2 ** ((sl - lam) / t))
            if base >= best[0] or A * bw < M:
                continue
            # long list: GF(2^32); constant list: the smallest binary field with more than n*m elements
            bits = 32 if kind == 'long' else next(e for e in range(8, 33) if 2**e > n * (bw // e))
            m = bw // bits
            k = ceil(M / bits)
            for s in range(1, m + 1):
                # Guruswami and Rudra
                if kind == 'long':
                    ok = A ** (s + 1) * (m - s + 1) ** s > n * k**s
                    o = ceil((64 * s + 127) / PIN)
                else:
                    ok = A > (n + s * k / (m - s + 1)) / (s + 1)
                    o = 1  # the radius of Guruswami and Wang
                if ok:
                    best = min(best, (base + o, bits, w, t, H, n, A, s, o))
                    break
    return best


for lam in (84, 104):
    for kind in ('constant', 'long'):
        for b in (16, 24, 32, 48, 64, 128, 256, 1024):
            print(
                lam,
                kind,
                'b',
                b,
                'calls %d field bits %d w %d t %d heights %d n %d A %d s %d o %d' % tree(lam, b, kind),
            )
