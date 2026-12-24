# exact erasure constant on one line: th*Pr[votes reach nu before the 2nd true draw ends the line] <= 2 mu/nu
from functools import lru_cache
import sys

sys.setrecursionlimit(100000)


def miss(th, ph, D, nu, both):
    # draw: true w.p. th (1 vote, plus D-1 false ones if both), false-only w.p. ph (D votes), silent else
    z = th + ph
    a = th / z
    vt = D if both else 1

    @lru_cache(None)
    def f(v, t):
        if v >= nu:
            return 1.0
        return (1 - a) * f(v + D, t) + a * (0.0 if t == 1 else f(v + vt, 1))

    mu = th * vt + ph * D
    return th * f(0, 0), mu


best = 0
for nu in (6, 24, 100, 1000):
    for D in sorted(set([1, 2, 3, nu // 4, nu // 2, nu - 1, nu, 2 * nu])):
        if D < 1:
            continue
        for both in (0, 1):
            for k in range(-60, 61):
                r = 2 ** (k / 4)
                th = r / (1 + r)
                ph = 1 - th
                m, mu = miss(th, ph, D, nu, both)
                q = m * nu / mu
                if q > best:
                    best = q
                    arg = (nu, D, both, round(th, 4))
print('max of miss*nu/mu', round(best, 4), arg, '(bound 2)')
