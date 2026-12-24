"""The rules that fix the parameter rows of Nilas and Flurry. Deviations are standard deviations."""
import math
from collections import namedtuple
from functools import cache

from scipy.optimize import minimize_scalar
from scipy.special import i0e, log_ndtr

Q, BASE = 8380417, 12.8
Set = namedtuple("Set", "k l eta tau omega gamma2 z_max")  # z_max is gamma1 - beta
P44, P65, P87 = Set(4, 4, 2, 39, 80, 95232, 130994), Set(6, 5, 4, 49, 55, 261888, 524092), Set(8, 7, 2, 60, 75, 261888, 524168)
TAU = P65.tau
EACH = 67 * math.log(2)  # the target for each part of the test; rows.py prints the sum over the five parts
CHAIN = [1, 7, 49, 346, 2446]
# Nilas: largest T of a row -> bits of a nonce commitment, bits of a response, most draws for a value of y
NILAS = {3: (9, 18, 5), 5: (10, 18, 5), 9: (11, 18, 5), 17: (11, 18, 5), 33: (12, 17, 5), 67: (12, 17, 4), 128: (13, 16, 4)}
FLURRY = (3, 5, 10, 16, 25, 40, 64, 100, 128)


def width(w):
    """The deviation of a weighted sum of base draws."""
    return BASE * math.sqrt(sum(x * x for x in w))


def join(w):
    """The least smoothing width over the steps of the weighted sum."""
    return min([99.0] + [BASE * width(w[:i]) / width(w[: i + 1]) for i in range(1, len(w))])


def weights(target):
    """The fewest draws with deviation at least target and each join at 1.81 or more, or None."""
    for n in range(1, len(CHAIN) + 1):
        rest = (target**2 - width(CHAIN[:n]) ** 2) / BASE**2
        w = CHAIN[:n] + [math.ceil(math.sqrt(max(rest, 1)))]
        if join(w) >= 1.81:
            return w
    return None


def below(target):
    w = weights(target)
    while width(w) > target:
        w = w[:-1] + [w[-1] - 1]
    return w


def posterior(s, y, budget):
    """The deviation that a share keeps given one noisy copy of precision budget/(y^2 - 4)."""
    return (1 / s**2 + budget / (y * y - 4)) ** -0.5


def needed(s, post, budget):
    return math.sqrt(budget / (1 / post**2 - 1 / s**2) + 4)


def ripple(a, n=9):
    """Bound on n p - 1, for p the mass of a class mod n under a discrete Gaussian of deviation a and any centre."""
    return 2 * sum(math.exp(-2 * (math.pi * a * m / n) ** 2) for m in range(1, 9))


def log_k(a1, a2, p=P65):
    return 256 * (p.l * math.log1p(ripple(a1, 2 * p.eta + 1)) + p.k * math.log1p(ripple(a2, 2 * p.eta + 1)))


def log2_w1(b, p=P65):
    """log2 of the mean over A of the largest mass of w1: the root of the chance that two nonces agree on all k rows."""
    return 128 * p.k * math.log2((2 * math.floor(2 * p.gamma2 + Q / 2**b + 1) + 1) / Q)


def radius(total, p=P65):
    return round(2.4 * math.sqrt(total**2 + p.tau * 2**26 / 12))


def last(ok, lo, hi):
    """The largest integer in [lo, hi) that passes a test which holds up to some point."""
    while hi - lo > 1:
        mid = (lo + hi) // 2
        lo, hi = (mid, hi) if ok(mid) else (lo, mid)
    return lo


def least(f, hi):
    return last(lambda x: f(x) > -EACH, 1, hi) + 1


def logsum(t):
    m = max(t)
    return m + math.log(sum(math.exp(x - m) for x in t))


def log_peak(h, tau, m=32):
    """ln Pr[some |c(zeta)|^2 > h]: 128 roots, m directions d, and E exp(s <c(zeta), d>) <= I0(s)^tau."""
    r = math.sqrt(h) / tau * math.cos(math.pi / m)
    best = minimize_scalar(lambda s: math.log(i0e(s)) + s - s * r, bounds=(0, 400), method="bounded").fun
    return min(0.0, math.log(128 * m) + tau * best)


@cache
def levels(tau):
    tops = list(range(200, tau * tau, 50)) + [tau * tau]
    return list(zip([0.0] + [log_peak(h, tau) for h in tops[:-1]], tops))


def log_energy(e, v0, vs, polys, tau):
    """ln Pr[squared norm > e] for noise of variance v0 plus c times a secret of variance vs. For each level of the
    peak of |c(zeta)|^2 it takes the worst spectrum with sum 128 tau and a Chernoff bound."""
    out = []
    for p, h in levels(tau):
        n = 128 * tau // h
        lam = [(v0 + vs * h, n), (v0 + vs * (128 * tau - n * h), 1), (v0, 127 - n)]
        top = lam[0][0]
        f = lambda u: -u * e / (2 * top) - polys * sum(k * math.log(1 - u * x / top) for x, k in lam)
        out.append(p + min(0.0, minimize_scalar(f, bounds=(0, 0.999999), method="bounded").fun))
    return logsum(out)


def z_sup(var, p):
    return least(lambda z: math.log(512 * p.l) + log_ndtr(-z / math.sqrt(var)), 10**6)


def nilas(t, post=(26.0, 7.5), gap=11800, bits=None, p=P65, ws1=(1, 7)):
    """The largest budget whose posterior is at least post, whose noise fits gap and whose responses fit b_z bits."""
    b, bz, draws = bits or NILAS[t]
    step, ws1, tau = Q / 2**b, list(ws1), p.tau
    s1, best = width(ws1), None
    for ws2 in ([1, k] for k in range(1, 8)):
        s2 = width(ws2)

        def fits(n):
            w1, w2 = weights(needed(s1, post[0], 100 * n)), weights(needed(s2, post[1], 100 * n))
            if w1 is None or len(w1) > draws or t * (width(w2) ** 2 + tau * s2**2 + step**2 / 12) > gap**2:
                return False
            return z_sup(width(w1) ** 2 + tau * s1**2, p) < 2 ** (bz - 1)

        n = last(fits, 0, 20000)
        key = (n, -(width(weights(needed(s2, post[1], 100 * n))) ** 2 + tau * s2**2))
        if best is None or key > best[0]:
            best = (key, ws2)
    budget, ws2 = 100 * best[0][0], best[1]
    s2 = width(ws2)
    wy1, wy2 = weights(needed(s1, post[0], budget)), weights(needed(s2, post[1], budget))
    y1, y2 = width(wy1), width(wy2)
    v0 = y2**2 + (step + 2) ** 2 / 12
    total = math.sqrt(t * (y2**2 + tau * s2**2 + step**2 / 12))
    # The slacks of e_sup and e_norm cover the uniform part in [-eta, eta] that is split off the nonce. That of e_root
    # covers it only in part, which rows.py counts.
    return dict(
        t=t, s1=ws1, s2=ws2, y1=wy1, y2=wy2, b=b, bz=bz, B=budget, cap=budget // tau, R=radius(total, p), gap=total,
        z_sup=z_sup(y1**2 + tau * s1**2, p),
        z_poly=least(lambda z: math.log(p.l) + log_energy(z * z, y1**2, s1**2, 1, tau), 10**7),
        e_sup=p.eta + least(lambda z: math.log(512 * p.k) - z * z / 2 / (v0 + tau * s2**2), 10**6),
        e_norm=math.ceil(16 * p.eta * math.sqrt(p.k)) + least(lambda z: log_energy(z * z, v0, s2**2, p.k, tau), 10**7),
        e_root=2 + least(lambda x: math.log(128) + p.k * math.log(x / 2 / p.k) + p.k - x / 2 if x > 2 * p.k else 0, 1000),
        v0=math.ceil(v0), vs=math.ceil(s2**2), post=(posterior(s1, y1, budget), posterior(s2, y2, budget)),
        sent=112 + 32 * (p.l * bz + p.k * b), set=p)


def flurry(n, gap=12800, spread=110000):
    """The widest nonces for n makers, and the budgets for a second posterior of 6 and of 7.5."""
    room = gap**2 / n
    b = next(b for b in range(9, 16) if (Q / 2**b) ** 2 / 12 <= room / 10)
    ws1, ws2, rounding = [1, 7], [1, 3], (Q / 2**b) ** 2 / 12
    s1, s2 = width(ws1), width(ws2)
    wy2 = below(math.sqrt(room - rounding - TAU * s2**2))
    wy1 = below(min(math.sqrt(spread**2 / n - TAU * s1**2), width(CHAIN)))
    y1, y2 = width(wy1), width(wy2)
    budget = {p: int((y2 * y2 - 4) * (1 / p**2 - 1 / s2**2) // 100 * 100) for p in (6, 7.5)}
    total = math.sqrt(n * (y2 * y2 + TAU * s2 * s2 + rounding))
    post = {p: (posterior(s1, y1, x), posterior(s2, y2, x)) for p, x in budget.items()}
    return dict(n=n, s1=ws1, s2=ws2, y1=wy1, y2=wy2, b=b, B=budget, post=post, R=radius(total), gap=total,
                sent=48 + 160 * 23 + 64 + 192 * b, set=P65)


def counted(budget, log2_keys=40, level=192):
    """The most sessions that a plain count allows: their spectrum passes the budget with chance under 2^-level/keys."""
    slack = math.log(128) + (log2_keys + level) * math.log(2)
    need = lambda n: 1 + minimize_scalar(lambda u: (slack - n * math.log(1 - TAU * u)) / u, method="bounded",
                                         bounds=(1e-9, 1 / TAU - 1e-12), options={"xatol": 1e-12}).fun
    return last(lambda n: need(n) <= budget, 0, 10**6)
