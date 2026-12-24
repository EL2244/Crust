# cited_bounds.py levels.out : the bits per round that published coding bounds guarantee for each format, with the same
# points and grinding and the seeds ignored.
# Level: a = (1 + 1/2w) sqrt(N(k-1)), list J(a), fold (B + 2J)/q,
# points (a/N)^t + J+/q, times J+ below the last level (no samples there). B = 8/3 N^2 (w+1/2)^3/(k-1) (2026/2056) or
# (w+1/2)^7 N^2 / (3 rho^1.5) (the exponent-7 count of 2025/2051, after 2020/654; there k for k-1 in a, rho = k/N)
import re, sys
from math import log2, sqrt

F = {}
for s in open(sys.argv[1]):
    x = re.match(r'n(\d+) ', s)
    if x:
        n = int(x[1])
        F[n] = []
    x = re.match(r' +L(\d) R(\d) N(\d+) k(\d+) t(\d+) g(\d+),(\d+) ([ar])', s)
    if x:
        l, R, N, k, t, gq, gf = map(int, x.groups()[:7])
        F[n].append((R, N, k, t, gq, gf if x[8] == 'a' else 6))


def lev(L, w, m):
    R, N, k, t, gq, gf = L
    a = (1 + 0.5 / w) * sqrt(N * (k - (m == 0)))
    J = N * (a - k + 1) / (a * a - N * (k - 1))
    B = 8 / 3 * N * N * (w + 0.5) ** 3 / (k - 1) if m == 0 else (w + 0.5) ** 7 * N * N / 3 / (k / N) ** 1.5
    return 128 + gf - log2(B + 2 * J), gq - t * log2(a / N), log2(J)


W = [3, 4, 5, 6, 8, 10, 13, 17, 22, 30, 40, 60, 90, 130, 200, 300, 500]
for m, nm in enumerate(('2026/2056', '2025/2051')):
    o = {}
    for n, L in F.items():
        up = min(max(min(lev(x, w, m)[:2]) for w in W) for x in L[:-2])
        o[n] = round(
            min(
                up,
                max(
                    min(
                        *lev(L[-1], w, m)[:2],
                        max(min(lev(L[-2], v, m)[0], lev(L[-2], v, m)[1] - lev(L[-1], w, m)[2]) for v in W),
                    )
                    for w in W
                ),
            ),
            1,
        )
    print(nm, min(o.values()), max(o.values()), o)
