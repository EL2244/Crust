# two-point inequality: float search for theta, 120-bit interval proof; flag condition: interval proof
import math, numpy as np
from functools import lru_cache
from mpmath import iv

iv.prec = 120
I = iv.mpf
tt = np.concatenate([-np.geomspace(40, 0.02, 300), np.geomspace(0.02, 60, 500)])


def FF(al, be, th, x, t):
    e = al / be
    s = 1 / x
    r = 1 / (x + th)
    m = np.logaddexp(np.log(1 - e), np.log(e) + t)
    return np.logaddexp(np.log(1 - al), np.log(al) + r * t) / r - x * np.logaddexp(np.log(1 - be), np.log(be) + s * m)


@lru_cache(None)
def theta(al, be):
    best = (0, 0)
    for x in np.arange(0.03, 0.7, 0.01):
        lo, hi = 0, 1 - x
        for _ in range(22):
            m = (lo + hi) / 2
            if FF(al, be, m, x, tt).min() >= 0:
                lo = m
            else:
                hi = m
        best = max(best, (lo, round(float(x), 2)))
    return math.floor((best[0] - 2e-4) * 1e4) / 1e4, best[1]


def prove(mode, k, th, x, e0='0.5'):
    b0 = I(2) ** (-I(float(k)))
    al = I(e0) * b0
    be = b0 if mode == 1 else 1 - al
    e = I(e0) if mode == 1 else al / be
    x = I(str(x))
    th = I(str(th))
    s = 1 / x
    r = 1 / (x + th)
    lg = iv.log
    ex = iv.exp
    Lf = lambda t: x * lg(1 - be + be * ex(s * lg(1 - e + e * ex(t))))
    Rf = lambda t: lg(1 - al + al * ex(r * t)) / r

    def pq(t):
        return (
            1 / (1 + (1 - al) / (al * ex(r * t))),
            1 / (1 + (1 - e) / (e * ex(t))),
            1 / (1 + (1 - be) / (be * ex(s * lg(1 - e + e * ex(t))))),
        )

    def d2(t):
        p, w, q = pq(t)
        return r * p * (1 - p) - s * q * (1 - q) * w * w - q * w * (1 - w)

    def d1(t):
        p, w, q = pq(t)
        return p - q * w

    d = 0.25
    while not d2(I([-d, d])).a > 0:
        d /= 2
        if d < 1e-5:
            return 'loc'
    Tm = 1
    while not (Lf(I(-Tm)) - lg(1 - al) / r).b < 0:
        Tm *= 2
        if Tm > 4096:
            return 'tail-'
    Tp = 8
    while not (Lf(I(Tp)) - Tp - lg(al) / r).b < 0:
        Tp *= 1.5
        if Tp > 4096:
            return 'tail+'
    st = [(-Tm, -d), (d, Tp)]
    c = 0
    while st:
        a, b = st.pop()
        c += 1
        if c > 60000:
            return 'cnt'
        m = (a + b) / 2
        F = Rf(I(m)) - Lf(I(m))
        if F.b < 0:
            return 'FALSE'
        if (F + d1(I([a, b])) * (I([a, b]) - I(m))).a > 0:
            continue
        st += [(a, m), (m, b)]
    return 'ok%d' % c


def flag(x0, al):
    x0 = I(x0)
    al = I(al)
    P = lambda y, p: iv.exp(p * iv.log(y))
    F = lambda x: 1 + (1 - al) * (x - 1) - (x - x0) * P(x - 1, -al) - P(x0, 1 - al)
    dF = lambda x: (1 - al) - P(x - 1, -al) + al * (x - x0) * P(x - 1, -al - 1)
    X = 64.0  # beyond X: dF>=1-al-(X-1)^-al>0
    assert (1 - al - P(I(X) - 1, -al)).a > 0
    st = [(float(x0.a) - 1e-12, X)]
    c = 0
    while st:
        a, b = st.pop()
        c += 1
        m = (a + b) / 2
        if c > 200000 or F(I(m)).b < 0:
            return 'FALSE'
        if (F(I(m)) + dF(I([a, b])) * (I([a, b]) - I(m))).a > 0:
            continue
        st += [(a, m), (m, b)]
    return 'ok%d' % c


if __name__ == '__main__':
    print(
        [
            (p, flag(*p))
            for p in (('2.004', '0.1'), ('2.107', '0.25'), ('2.385', '0.5'), ('3', '0.5'), ('2.0039', '0.1'))
        ]
    )
