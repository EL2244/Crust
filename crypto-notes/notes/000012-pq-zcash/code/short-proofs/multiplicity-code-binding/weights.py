# Least threshold A, and loss, that the count of Theorem 1 gives at N = 2^128 with s <= m and W = 0,
# for three choices of vanishing weights. Exact integer arithmetic.
from math import prod

m, k, l, M, N = 48, 35841, 59888, 573440, 2**128
WEIGHTS = {
    'all m-s+1': lambda s: [m - s + 1] * s,
    'm-j': lambda s: [m - j for j in range(s)],
    'Lemma 1': lambda s: [m + s - 1 - 2 * j for j in range(s)],
}


def holds(u, A):
    s = len(u)
    mu = l * (k - 1) // A + 1
    return (k - 1) * l ** (s + 1) * prod(u) > N * (mu + sum(u)) ** (s + 1)


def least(u):
    lo, hi = 0, 65521
    if not holds(u, hi):
        return None
    while hi - lo > 1:
        md = (lo + hi) // 2
        if holds(u, md):
            hi = md
        else:
            lo = md
    return hi


for name, w in WEIGHTS.items():
    A, s = min((least(w(s)), s) for s in range(1, m + 1) if least(w(s)))
    print('%-10s s %d A %d loss %.2f' % (name, s, A, A * 768 / M))
