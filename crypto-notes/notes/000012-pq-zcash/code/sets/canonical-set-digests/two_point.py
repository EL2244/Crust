# Two-point hypercontractivity: grid search for the exponents, and an interval proof at given parameters.
# Distribution of the pair (a,b): P(1,1)=al, P(0,1)=be-al, P(0,0)=1-be.
# need E f(a)g(b) <= |f|_r |g|_s, 1/r=x+th, 1/s=1-x  <=> |Tf|_{1/x} <= |f|_r, Tf(0)=f0, Tf(1)=(1-e)f0+e f1, e=al/be
import numpy as np, math
from mpmath import mp, iv

U = np.concatenate([-np.logspace(-3, 2.2, 1500)[::-1], np.logspace(-3, 2.6, 2500)])  # log f1, f0=1


def lse(a, b):
    return np.logaddexp(a, b)


def ok(al, be, x, th):
    e = al / be
    r = 1 / (x + th)
    sp = 1 / x
    if (r - 1) / (sp - 1) < (al * (1 - be)) / (be * (1 - al)) * (1 + 1e-9):
        return False  # local (u~0) condition rho^2
    if x * math.log(be) + math.log(e) > math.log(al) / r + 1e-12:
        return False  # f0=0
    lt = lse(math.log(1 - e), math.log(e) + U)
    L = x * lse(math.log(1 - be), math.log(be) + sp * lt)
    R = lse(math.log(1 - al), math.log(al) + r * U) / r
    return bool(np.all(L <= R + 1e-15))


def theta(al, be):
    best = (0, 0)
    for x in np.linspace(0.01, 0.7, 70):
        lo, hi = 0, 1 - x - 1e-6
        for _ in range(18):
            m = (lo + hi) / 2
            if ok(al, be, x, m):
                lo = m
            else:
                hi = m
        if lo > best[0]:
            best = (lo, x)
    return (best[0] - 1e-3, best[1])


cache = {}


def th_(e, k):
    if (e, k) not in cache:
        cache[(e, k)] = theta(e * 2.0**-k, 2.0**-k)
    return cache[(e, k)]


mp.prec = 120
iv.prec = 120


def prove(e, k, th, x):
    I = iv.mpf
    e = I(e)
    be = I(2) ** (-I(float(k)))
    al = e * be
    x = I(float(x))
    th = I(float(th))
    s = 1 / x
    r = 1 / (x + th)
    lg = lambda z: iv.log(z)
    ex = iv.exp
    Lf = lambda t: x * lg(1 - be + be * ex(s * lg(1 - e + e * ex(t))))
    Rf = lambda t: lg(1 - al + al * ex(r * t)) / r

    # second derivative in t=ln u. R''=r p(1-p), p=al e^{rt}/(..). L: q=be m^s/(1-be+be m^s), w=e e^t/m; L'=q w; L''=s
    # q(1-q)w^2+q w(1-w)
    def d2(t):
        p = 1 / (1 + (1 - al) / (al * ex(r * t)))
        m = 1 - e + e * ex(t)
        w = 1 / (1 + (1 - e) / (e * ex(t)))
        q = 1 / (1 + (1 - be) / (be * ex(s * lg(m))))
        return r * p * (1 - p) - s * q * (1 - q) * w * w - q * w * (1 - w)

    def d1(t):
        p = 1 / (1 + (1 - al) / (al * ex(r * t)))
        m = 1 - e + e * ex(t)
        w = 1 / (1 + (1 - e) / (e * ex(t)))
        q = 1 / (1 + (1 - be) / (be * ex(s * lg(m))))
        return p - q * w

    d = 0.25
    while not d2(I([-d, d])).a > 0:
        d /= 2
        if d < 1e-4:
            return 'loc'
    cnt = 0
    # tails: t<=-Tm: L(t)<=L(-Tm) <= R(-inf); t>=Tp: L-t decreasing, R-t >= ln(al)/r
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
    while st:
        a, b = st.pop()
        cnt += 1
        if cnt > 60000:
            return 'cnt'
        m = (a + b) / 2
        F = Rf(I(m)) - Lf(I(m))
        if F.b < 0:
            return 'FALSE at %g' % m
        if (F + d1(I([a, b])) * I([a - m, b - m])).a > 0:
            continue
        st += [(a, m), (m, b)]
    return 'ok%d' % cnt


if __name__ == '__main__':
    print(
        '# Columns: log(1/beta); proof at these parameters; proof with log(1/beta) rounded to three decimals; control.'
    )
    print(
        '# okN means proved, after examining N intervals. The control raises theta by 0.002 and is expected to print FALSE.'
    )
    for k, th, x in (
        (3.515625, 0.1319, 0.29),
        (2.828125, 0.1504, 0.30),
        (2.25, 0.1718, 0.32),
        (2.109375, 0.1782, 0.32),
        (1.625, 0.2055, 0.33),
        (1.3125, 0.2296, 0.33),
        (1.1875, 0.2414, 0.34),
    ):
        print(k, prove(0.5, k, th, x), prove(0.5, round(k + 1e-9, 3), th, x), prove(0.5, k, th + 0.002, x))
