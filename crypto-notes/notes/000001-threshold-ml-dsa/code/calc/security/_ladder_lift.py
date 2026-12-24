"""Shared by the ladder-sums scripts: the distribution W = D/(9 p) and the loss of the lift."""
from mpmath import mp, mpf, exp, log, pi, cos, fsum
mp.dps = 60
M = 9                      # number of values of the stock secret
def gauss(a, c, L):
    xs = range(int(c) - L, int(c) + L + 1)
    w = {x: exp(-(x - c) ** 2 / (2 * a * a)) for x in xs}
    z = fsum(w.values())
    return {x: v / z for x, v in w.items()}
def classes(D):
    p = [mpf(0)] * M
    for x, v in D.items(): p[x % M] += v
    return p
def deconv(W):
    lo, hi = min(W), max(W); nu = {}
    for x in range(lo, hi + 2):
        nu[x + 4] = nu.get(x - 5, mpf(0)) + M * (W.get(x, mpf(0)) - W.get(x - 1, mpf(0)))
    return nu
def check(D, name):
    p = classes(D); W = {x: v / (M * p[x % M]) for x, v in D.items()}
    nu = deconv(W); tol = mpf(10) ** -50
    neg = min(nu.values())
    err = max(abs(fsum(nu.get(x - u, mpf(0)) for u in range(-4, 5)) / M - W[x]) for x in W)
    return neg > -tol, err < tol, neg
def moment(a, c, al):      # E_W (D/W)^al for one coefficient
    p = classes(gauss(a, c, int(20 * a) + 20))
    return fsum((M * x) ** al for x in p) / M
def ratios(a, c):
    # 9 p_r by Poisson summation (exact series), faster than the table
    num = lambda r: fsum(exp(-2 * pi**2 * a*a * k*k / M**2) * cos(2 * pi * k * (r - c) / M) for k in range(-40, 41))
    den = fsum(exp(-2 * pi**2 * a*a * k*k) * cos(2 * pi * k * c) for k in range(-5, 6))
    return [num(r) / den for r in range(M)]
CS = [mpf(i) / 16 for i in range(0, 9)]   # other centres follow by symmetry
_c = {}
def rat(a):
    if a not in _c: _c[a] = [ratios(mpf(a), c) for c in CS]
    return _c[a]
def logmom(a, al):         # max over centres of ln E (D/W)^al
    return max(log(fsum(x ** al for x in r) / M) for r in rat(a))
def logmax(a): return max(log(max(r)) for r in rat(a))
def loss(parts, lam, keys=1):
    """bits lost: P <= (E L^al)^(1/al) Q^(1-1/al), Q = 2^-lam; or the ratio bound (al = infinity)."""
    best = (keys * sum(n * logmax(a) for a, n in parts) / log(2), 'inf')
    al, top = mpf(1.05), 100 / min(logmax(a) for a, n in parts)   # the best order is near 0.3 / kappa here
    while al < top:
        v = lam / al + keys * sum(n * logmom(a, al) for a, n in parts) / (al * log(2))
        if v < best[0]: best = (v, al)
        al *= 1.04
    return best
