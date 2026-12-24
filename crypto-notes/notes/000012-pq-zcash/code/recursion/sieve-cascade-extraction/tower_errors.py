# round-1 errors (full sums), last-round errors, code lengths, encoded bytes and extraction time for the plans with
# 512-bit digests
import re
from math import *


def lC(n, k):
    return (
        (lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)) / log(2)
        if n < 1e9
        else k * log2(n) - lgamma(k + 1) / log(2)
    )


def e1(ln, k, L, eta, e, s0, r):
    n = 2 ** (ln + 0.0001)
    lq = L * eta
    N0 = k + e - 1
    t = [lC(n, N0 + s0 + 1) - (s0 + 1) * lq, -r * e * lq]
    j = 1
    while j * e <= s0 and j < r:
        for w in range(0, s0 - j * e + 1):
            t.append(lC(n, k - 1 + (j + 1) * min(w + 1, e) + w) - (j * e + w) * lq)
        j += 1
    m = max(t)
    return m + log2(sum(2 ** (x - m) for x in t))


h = None
for l in open('tower.out'):
    if l.rstrip().endswith(' B'):
        h = l.split()
        G = {'S': 32, 'M': 38}[h[1]]
        continue
    if 'lgn' in l and 'd512' in h[2]:
        g = lambda s: float(re.search("'%s', ([0-9.]+)" % s, l).group(1))
        fin = "'top'" in l
        k, q, ln, L, eta, e, s0, r, D = [g(x) for x in ('k', 'q', 'lgn', 'L', 'eta', 'e', 's0', 'r', 'D')]
        print(
            h[0],
            h[1],
            h[2],
            'top' if fin else 'hidden',
            'lgn',
            ln,
            'kap',
            D * L,
            'e1',
            round(e1(ln, int(k), L, eta, int(e), int(s0), int(r)) - (13 if fin else G - 5), 1),
            'eR',
            round(q * (log2(2 * k - 2 + s0) - ln + 0.0001) - (G - 2 if fin else G - 5), 1),
            'GB',
            round(2**ln * r * L / 8e9),
            'ext',
            round(log2(eta * r * e) + ln, 1),
        )
