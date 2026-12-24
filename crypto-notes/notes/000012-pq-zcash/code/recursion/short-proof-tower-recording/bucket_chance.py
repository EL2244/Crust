# chance of a full bucket or a repeated sort key: Pr[Lambda] <= rho on structured point sets (product sets defeat 4-wise
# independence of tabulation)
import numpy as np, itertools
from math import factorial

rng = np.random.default_rng(1)


def test(pts, mu, l0, th, thp, A, K, B, n=60000, ch=4, lam=16):
    pts = np.array(pts)
    m = len(pts)
    assert m <= 2**mu

    def tabu(v, bits, w):  # v: (n,m) values of 'bits' bits -> w-bit tabulation, fresh tables per trial
        o = np.zeros(v.shape, dtype=np.int64)
        for c in range(0, bits, ch):
            t = rng.integers(0, 2**w, size=(n, 2**ch))
            o ^= np.take_along_axis(t, (v >> c) & (2**ch - 1), 1)
        return o

    X = np.broadcast_to(pts, (n, m))
    u = (X & (2**l0 - 1)) ^ tabu(X >> l0, lam - l0, l0)
    b = np.zeros((n, m), dtype=np.int64)
    for j in range(A):
        h = tabu(u, l0, mu + thp)
        w = rng.integers(0, 2 ** (mu + th), size=(n, 2 ** (mu + thp)), dtype=np.int16)
        b ^= np.take_along_axis(w, h, 1)
    k = tabu(u, l0, K)
    same = b[:, 1:] == b[:, :1]
    lamb = (same.sum(1) >= B) | ((same & (k[:, 1:] == k[:, :1])).any(1))
    z = 2.0 ** (mu - l0) + 2.0 ** (-thp * A)
    rho = 2 * z + 2.0 ** (-th * B) / factorial(B) + 2.0 ** (-th - K)
    return lamb.mean(), rho


prod = [a | b << 4 | c << 8 | d << 12 for a, b, c, d in itertools.product((1, 2), repeat=4)]
low = [a | b << 4 for a, b in itertools.product((1, 2, 3, 4), repeat=2)]
high = [d << 12 for d in range(16)]
for nm, P in (("prod", prod), ("low", low), ("high", high)):
    for par in ((4, 12, 1, 4, 3, 8, 3), (4, 12, 0, 3, 2, 6, 2), (4, 8, 2, 1, 4, 3, 2), (4, 12, 1, 2, 1, 8, 4)):
        e, r = test(P, *par)
        print(nm, par, "%.4f <= %.4f" % (e, r), "OK" if e <= r else "FAIL")
