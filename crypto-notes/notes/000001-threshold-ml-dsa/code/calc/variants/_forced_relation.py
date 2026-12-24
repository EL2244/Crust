"""A relation for proved refusals and disputes: constants, bounds, sizes, and an honest witness with the checks in exact integers modulo 2^64 - 2^32 + 1."""
from functools import lru_cache
from math import ceil, exp, lgamma, log, log2, sqrt

import numpy as np
from scipy.special import erfi
from scipy.stats import chi

from _named_relation import FINE, HIGH, cen, ev, haar, image, mat, mul, obj, pledge, radius, rnd, sq, star, top, uneven, wide
from named_pledge import CELL, G, M as ROWS_OF_TEST, P, Q, WIDTH, random_norm
from named_sizes import best, cd

PP, DX, LN2 = 2 ** 20 - 3, 5040, log(2)
FAIL, GROUND, REFUSALS, DISPUTES, SHORT = 150 * LN2, 380 * LN2, 32, 2, 48  # GROUND: the level at which 2^128 tosses leave 2^-102 and one toss leaves 2^-150
BITS = dict(rand=16, eta=19, y=16, w=16, n=16, e=16, x=16, nu=26, slack=19, h=16, g=16, rho=16, limbs=16, gap=31)
lc = lambda n, k: lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)


class Row:
    """Total deviations of the first part, row 0, the coarse and the fine noise; places refined in a row; the variance of a rest; M; nu_1 over the mean shift, or nu_1; the peak over 59; the share of fit values; log2 of the pairs of party and set."""

    def __init__(s, T, s1, sw, sa, sb, m, m0, M, nu1=1.39, peak=4.0, share=.0074, rho=(.7, .45), pairs=23, la=44):
        s.T, s.m, s.peak, s.mass, s.pairs, s.la = T, m, 59 * peak, share * 512 / 60, pairs, la
        s.V1, s.VW, s.VA, s.VB = (round(x * x / T) for x in (s1, sw, sa, sb))
        s.V = np.array([s.V1] * 7 + [s.VW] + [s.VB] * 7 + [s.VA - s.VB] * 7, float)
        s.sig = np.sqrt(s.V - 1 / 256)
        s.v1, s.v2 = m0 * rho[0] ** 2 , m0 * rho[1] ** 2
        s.mean = 256 * (7 * s.v1 / s.V1 + s.v2 / s.VW) + 7 * s.v2 * ((256 - m) / s.VA + m / s.VB)
        s.nu = sqrt(59 * s.mean)
        s.nu1 = nu1 * s.nu if nu1 > 1 else nu1
        s.Mh = ceil(M * 1024)
        s.M = s.Mh / 1024
        s.K = [round(2.0 ** 53 / x) for x in s.sig]
        s.W, s.Wn = ([f(2 ** a / v) for v in (s.V1, s.VW, s.VA, s.VB)] for f, a in ((round, 46), (ceil, 40)))
        s.C, s.wr = 2 ** 28 * DX, ceil(2 ** 19 * s.nu1 ** 2 / 2 + 59 / 2) + 1
        s.key = (T, s1, sw, sa, sb, m, m0, rho)


def tail(r, b2):
    """log2 of the mean over rests and nonces of the chance that the squared length of eta passes b2 times the mean eigenvalue, for each set I."""
    a = [x / r.mean for x in (r.v1 / r.V1, r.v2 / r.VW, r.v2 / r.VA, r.v2 / r.VB)]
    count = [1792, 256, 7 * (256 - r.m), 7 * r.m]

    def base(k):
        t = [1 - 256 * k * x for x in a]
        return (-.5 * sum(n * log(x) for n, x in zip(count, t)), [x / y for x, y in zip(a, t)]) if min(t) > 0 else None

    def roots(w, j):  # j roots at the exponent mu: on a refined row the part of I has the trace j m and eigenvalues of at most 128
        full, rest = divmod(j * r.m, 128)
        ln = lambda e: -.5 * np.log(np.maximum(1 - 2 * mu * e, 1e-300))
        return 2 * j * (7 * ln(128 * w[0]) + ln(128 * w[1])) + 7 * (full * ln(128 * w[3]) + ln(128 * w[2] + rest * (w[3] - w[2])) + (2 * j - full - 1) * ln(128 * w[2]))
    mu = np.linspace(0, .995, 100) / (2 * max(128 * a[1], 128 * a[2] + r.m * (a[3] - a[2])))
    levels, out = np.r_[0, np.geomspace(2, 32, 70)], []

    def beyond(w, c0, c):  # nine or more further roots: each term is at most exp(A + j B), since C(127, j) <= (127 e / 9)^j
        ln = lambda e: -.5 * np.log(np.maximum(1 - 2 * mu * e, 1e-300))
        each, jump = 2 * (7 * ln(128 * w[0]) + ln(128 * w[1]) + 7 * ln(128 * w[2])), 7 * (ln(128 * w[3]) - ln(128 * w[2]))
        slope = log(127 * np.e / 9) + c + each + jump * r.m / 128
        return np.where(slope < -.01, c0 + each + jump * (1 + r.m / 128) + 9 * slope - np.log(np.maximum(-np.expm1(np.minimum(slope, -.01)), 1e-9)), 1e9).min() + log(128)
    for lo, hi in zip(levels, levels[1:]):
        low = 1e9
        for f in np.linspace(.4, .97, 20):
            lam = f / (2 * hi)
            for knee in (2.5, 3.2, 4, 5, 7, hi):
                B = knee <= hi and base(-log(1 - 2 * lam * knee) / knee)
                if not B or lo == 0 and knee < hi:
                    continue
                k, (b, w) = -log(1 - 2 * lam * knee) / knee, B
                c0 = np.maximum(*[-log(1 - 2 * lam * x) - (k + mu) * x for x in (lo, hi)])
                t = (c0 + roots(w, 1)).min() + log(128) if lo else 0
                if knee < hi:
                    x = np.linspace(knee, hi, 80)
                    c = (np.log(np.expm1(-np.log1p(-2 * lam * x[1:]) - k * x[1:]))[None] - mu[:, None] * x[None, :-1]).max(1)
                    one = lambda j: lc(127, j) + (c0 + j * c + roots(w, j + 1)).min() + log(128)
                    ts = np.r_[t, [one(j) for j in range(1, 9)], beyond(w, c0, c)]
                    t = ts.max() + log(np.exp(ts - ts.max()).sum())
                low = min(low, b + t - lam * b2)
        out.append(low)
    out = np.r_[out, (log(128) - mu * levels[-1] + roots(base(0)[1], 1)).min()]
    return (out.max() + log(np.exp(out - out.max()).sum())) / LN2


@lru_cache(None)
def _beta(key, want):
    r, lo, hi = Row(*key[:7], 1.3, rho=key[7]), 2.4, 3.4
    for _ in range(6):
        lo, hi = (lo, (lo + hi) / 2) if tail(r, 256 * ((lo + hi) / 2) ** 2) <= want else ((lo + hi) / 2, hi)
    return hi


def beta(r):
    """The bound on eta over its typical length, at which 2^la attempts, all pairs and 4.1 sets for an attempt leave 2^-100."""
    return _beta(r.key, -100 - r.la - r.pairs - log2(4.1))


def refusal_loss(r, b, slack):
    """tau- and kappa-bar: with x = -<c', eta> and g the chance over U that no refusal is proved, -ln(M g) <= tau- - x + k(c') on |x| <= 1, where the even part of k and the event |x| > 1 have the mean kappa-bar at most over fit c'."""
    p, x = 59 / 255, np.linspace(-1, 1, 4001)
    rate = lambda lam: (lambda t: (np.log(1 - p + p * np.cosh(lam * t)) / t ** 2).max() * 1.001)(np.linspace(1e-4, b, 600))
    y = x - r.wr * 2.0 ** -19
    h = x - np.log(np.minimum(1, (1 + y + y * y / 2 + y ** 3 / 6 - slack) / r.M - 2.0 ** -16)) - log(r.M)
    h, out = (h + h[::-1]) / 2 + 1e-6, (9, 9)
    far = min(2 * exp(rate(l) * b * b - l) for l in range(4, 60)) / r.mass
    for lam in np.arange(6, 46.0):
        more, c = exp(rate(lam) * b * b) - 1 - lam * lam * p * b * b / 2, np.cosh(lam * x) - 1 - (lam * x) ** 2 / 2
        for a2 in (0, .002, .005, .01, .02, .035, .05, .075, .1, .15, .2):
            for a0 in (1e-6, 1e-5, 3e-5, 1e-4):
                need = h - h[2000] - a0 - a2 * x * x
                if (need[c <= 1e-12] <= 0).all():
                    k = a2 * 59 / 197 * b * b + 1.001 * max(0, (need[c > 1e-12] / c[c > 1e-12]).max()) * more / r.mass + far
                    out = min(out, (h[2000] + a0 + k, h[2000] + a0))
    return out[1], out[0] - out[1]


@lru_cache(None)
def figures(r):
    """Honest bounds, proved lengths, the sides of each equation over P, and what a passing witness implies."""
    n, tol = 5632, 1.2e-4 + 2.0 ** -15
    lam = np.linspace(0.02, 60, 3000)[:, None] * r.sig.min() ** 2
    a = np.sqrt(lam) / r.sig / 2
    ru = sqrt(((FAIL + 256 * np.log(sqrt(np.pi) / 2 * erfi(a) / a).sum(1)) / lam[:, 0]).min()) + sqrt((r.sig ** -2.0).sum() / 256)
    t = np.linspace(0.01, 0.49, 500)[:, None] * (16 * r.sig.min()) ** 2
    ru += sqrt(((FAIL - 128 * np.log1p(-2 * t / (16 * r.sig) ** 2).sum(1)) / t[:, 0]).min())  # with the dither
    step = 1.001 * (2.0 ** -36 + 2.0 ** -40) / 4
    v = uneven(22) * step  # the roundings of directions and matrices act as a normal vector beside these, at the worst split of the squared radii
    t = np.linspace(0.01, 0.49, 500) / v.max()
    rest = sqrt(((GROUND - 128 * np.log1p(-2 * t[:, None] * v).sum(1)) / t + ru * ru / (1 - 2 * t * v.max())).min())
    yn = {c: r.sig[i] * top(256 * k) + 16 * sqrt(k) for c, i, k in (("y", 0, 7), ("w", 7, 1), ("n", 8, 7), ("e", 15, 7))}
    sure = sqrt(22) * (1.0001 * tol + 24.5 * 2.0 ** -32) + sqrt(n) * 2.0 ** -29 + sqrt(sum(v * v for v in yn.values())) * 2.0 ** -54
    s, b = rest + sure, beta(r) * 16 * sqrt(r.mean) + sqrt(15) * 128 / DX * top(n) / sqrt(r.VB)  # the second term is for the rounding of the rest
    exact = dict(rand=random_norm(), eta=sqrt((b * 2 ** 19 + 8) ** 2 + 12 * 2 ** 18), **yn, x=1.25 * DX * sqrt(1792 * r.v1 + 2048 * r.v2) + 31, nu=sqrt(2.0 ** 40 * (1 + 1 / min(r.Wn))) * DX * r.nu1,
                 slack=s * 2 ** 28, h=sqrt(22) * 2 ** 9, g=17 * 2 ** 10 + 8, rho=sqrt(22) * 24.6 * 2 ** 14, limbs=512 * sqrt(3584))
    unit = {c: max(0, ceil(log2(v * v)) - BITS[c]) for c, v in exact.items()}
    over = {c: 2620 * 2.0 ** (u - 1) if u else 0 for c, u in unit.items()}
    most = {c: sqrt(v * v + over[c]) for c, v in exact.items()}
    k, d = REFUSALS + DISPUTES, DISPUTES
    tied = sqrt((REFUSALS + 4 * d) * most["rand"] ** 2 + k * (most["eta"] ** 2 + 2 ** 17) + d * (22 * (1.001 * 2.0 ** 36 + 2 ** 18) + sum(most[c] ** 2 for c in ("y", "w", "n", "e", "x", "limbs"))))
    places = REFUSALS * 1806 + d * 26000
    honest = dict(dir=2 ** 18 * 1.001 * sqrt(22 * d), rand=exact["rand"] * sqrt(REFUSALS + 4 * d), y=sqrt(d * sum(v * v for v in yn.values())), x=exact["x"] * sqrt(d), slack=exact["slack"] * sqrt(d),
                  eta=exact["eta"] * sqrt(k), small=sqrt(d * (exact["rho"] ** 2 + exact["h"] ** 2 + exact["g"] ** 2 + exact["limbs"] ** 2 + 22 * 2 ** 30)),
                  quot=sqrt(6 * (sqrt(places) * tied / 2 + 1) ** 2 + 6 * d * (sqrt(5388) * sqrt(exact["y"] ** 2 + exact["limbs"] ** 2 + 12 * 2 ** 18) / 2 + 1) ** 2),
                  r1=sqrt(d * n) * 2.0 ** 24, rad=sqrt(22 * d) * 2.0 ** 23, g0=sqrt(22 * d) * 2.0 ** 7, cut=sqrt(d) * 2.0 ** 23)
    need = {c: v * {"quot": 150, "r1": 130, "g0": 150, "rad": 150, "cut": 200}.get(c, 250) for c, v in honest.items()}
    x = 16 * max(max(need.values()), 2620 * 2.0 ** 29, max(over.values()))
    used = sqrt(sum((SHORT * honest[c] / need[c]) ** 2 for c in honest) + (3 * REFUSALS + 17 * d) * (SHORT / 2620) ** 2)
    far, far_s = 2.0 ** 18.8, sqrt(59) * most["eta"] * 2.0 ** -19 + r.wr * 2.0 ** -19
    off = most["h"] * 2.0 ** -24 + need["rad"] * 2.0 ** -48
    longer = (most["g"] * 2 ** 8 + need["g0"]) / 2.0 ** 37
    nu = most["nu"] / DX / 2 ** 20
    whole = most["rho"] * 2.0 ** -14 * (1.001 + 256 * 2.0 ** -20) + most["slack"] * 2.0 ** -28 + need["r1"] * 2.0 ** -53  # the whitened length of a proved nonce
    sides = dict(squares=max(need[c] for c in ("dir", "rand", "y", "x", "slack", "eta", "small")) ** 2 + 2.0 ** 43,
                 radius=2.0 ** 34 * most["rho"] + 2.0 ** 24 * most["h"] + 2.0 ** 54 + need["rad"], length=need["dir"] ** 2 + 2.0 ** 8 * most["g"] + need["g0"] + 2.0 ** 36,
                 nonce=max(kk * most[c] for kk, c in zip(r.K, "y" * 7 + "w" + "n" * 7 + "e" * 7)) + far * 2.0 ** 39.01 + 2.0 ** 25 * most["slack"] + need["r1"],
                 shift=max(r.Wn) * (r.peak + 1) * most["x"] ** 2 + 2 * most["nu"] ** 2, score=1.0001 * 2.0 ** 46 * DX * whole * nu + r.C * 2.0 ** 19 + 2.0 ** 41 + need["cut"],
                 refusal=2.0 ** 57 * (6 * r.M + 6 + 6 * far_s + 3 * far_s ** 2 + far_s ** 3) + 2.0 ** 61 + 2620 * 2.0 ** 29, accept=2.0 ** 54 * (24 * r.M + 65.1) + 2.0 ** 61 + 2620 * 2.0 ** 29,
                 ties=Q / 2 * sqrt(places) * tied + Q * need["quot"], sketches=PP / 2 * sqrt(5388) * tied + PP * need["quot"])
    d1 = most["slack"] * 2.0 ** -28 + need["r1"] * 2.0 ** -53 + whole * r.sig.max() * 2.0 ** -54 + 19.6 * sqrt(22) * (2.0 ** -17.1 + 2.0 ** -32) + 1.001 * (sqrt(22) * 1.2e-4 + off) + 19.7 * longer
    d2 = 1.1 * sqrt(19.7 ** 2 * n * 2.0 ** -42 + (256 * (1 / 12 + 1 / 256) / r.sig ** 2).sum())
    v = 19.7 ** 2 * 2.0 ** -42 + (1 / 12 + 1 / 256) / r.sig ** 2
    t = np.linspace(.01, .49, 400)[:, None] / v.max()
    apart = (-t[:, 0] * d2 * d2 - 128 * np.log1p(-2 * t * v).sum(1)).min() / LN2
    cube = sqrt(448 / r.V1 + 64 / r.VW + 7 * (256 - r.m) / r.VA + 7 * r.m / 4 / r.VB)
    ta = ceil(2 ** 18 * r.nu1 * sqrt(2 * FAIL) * (sqrt(max(1 / r.VB, 2 / r.VA) / 12) + 1 / min(r.W)) + .5)
    near = (ta + 1.63) * 2.0 ** -18 + need["cut"] / r.C / 2 ** 18 + whole * nu / 2 / min(r.W) + (d1 + d2 + cube) * nu
    minus, kappa = refusal_loss(r, most["eta"] * 2.0 ** -19, 2620 * 2.0 ** 29 / 6 / 2.0 ** 57)
    msis = 2 * sqrt(most["rand"] ** 2 + max(22 * 2.0 ** 36 * (1 + longer) ** 2 + most["x"] ** 2 + 22 * 2 ** 16, most["e"] ** 2, most["eta"] ** 2 + 2 ** 15, most["limbs"] ** 2))
    kernel = max(lc(256, t) - 8 * (256 - t) * log(Q) + 256 * np.log1p(r.sig[:15] / 8 / Q ** (t / 256)).sum() for t in range(256) if Q ** (t / 256) <= r.sig.max() / 16) / LN2 + 8
    t = np.linspace(.01, .49, 400) / max(r.v1, r.v2)
    long_rest = (-t * 1.5625 * (1792 * r.v1 + 2048 * r.v2) - 896 * np.log1p(-2 * t * r.v1) - 1024 * np.log1p(-2 * t * r.v2)).min() / LN2
    return dict(exact=exact, unit=unit, most=most, honest=honest, need=need, x=x, width={c: x / v for c, v in need.items()}, used=used, sides={c: v / P for c, v in sides.items()}, ru=ru, rest=rest, s=s,
                mean=sqrt((256 * (1 / 12 + 1 / 256) / r.sig ** 2).sum() + n * 256 * step * 2 / 3 + 22 * 1e-4 ** 2), d1=d1, d2=d2, beta=most["eta"] * 2.0 ** -19, times=beta(r), nu=nu, ta=ta, plus=near + nu * nu / 2, over=over,
                eps=(nu + near) ** 2 / 24 + r.M * 2.0 ** -16 + 2620 * 2.0 ** 29 / 24 / 2.0 ** 54, minus=minus, kappa=kappa, kernel=kernel, apart=apart, msis=log2(msis), long_rest=long_rest, whole=whole)


def witness(refusals, disputes, m=41):
    """Entries, and masked values that are sent."""
    tests, b = max(cd(refusals, REFUSALS), cd(disputes, DISPUTES)), BITS
    coin = 256 + 16 + 12 + 1536 + 2 + b["gap"] + b["eta"] + b["rand"]
    each = coin + 3 * 5632 + 22 * 100 + 3840 + 14 * m + 36 + 6 + 2 * (1536 + b["rand"]) + sum(b[c] for c in ("y", "w", "n", "e", "x", "nu", "slack", "h", "g", "rho"))
    return tests * (ROWS_OF_TEST + 9) + refusals * coin + disputes * each + (disputes > 0) * (3584 + 1536 + b["rand"] + b["limbs"]), tests * (ROWS_OF_TEST + 7 + ROWS_OF_TEST * 6 // 8)


def size(refusals, disputes, m=41, K=78, T=17, hb=32, **options):
    """kB of the proof, and of the whole reply, with the name of the proof, but for the signature on the sketches."""
    proof, path = best(*witness(refusals, disputes, m), hb=hb, **options)[0], hb * ceil(log2(K))
    return proof / 1e3, (proof + 32 + refusals * (1024 + path) + disputes * (3 * (1024 + path) + 2 * hb + 5888 + 32 + cd(7 * m * 19, 8) + 15 * (T - 1))) / 1e3


# ---- statements and witnesses ----
def challenge(r, rng):
    while True:
        c = np.zeros(256)
        c[1 + rng.choice(255, 59, replace=False)] = rng.choice([-1, 1], 59)
        p = abs(ev(c)) ** 2
        if p.max() <= 236 and np.sqrt(np.mean((p - 59) ** 2)) <= .95 * 59:
            return obj(c)


fill = lambda v: obj(list(v) + [0] * (256 - len(v)))
bytes_of = lambda bits: [sum(b << i for i, b in enumerate(bits[a:a + 8])) for a in range(0, len(bits), 8)]
split = lambda v: (cen(v, 1024), (v - cen(v, 1024)) // 1024)
number = lambda bits: sum(b << i for i, b in enumerate(bits))
real = lambda a, b: (np.fft.ifft(ev(a) * ev(b)) / np.exp(1j * np.pi * np.arange(256) / 256)).real
joined = lambda st, y: np.r_[y[:8], [y[8 + i] + y[15 + i] * (1 - st["I"][i]) for i in range(7)]]


def deal(r, seed, flag, long=1.0, far=0.0, nobit=0, wide_class=False):
    """A statement and a witness for one attempt of an honest party whose flag is the given one. The options bend the first direction or radius."""
    rng = np.random.default_rng(seed)
    uni = lambda m, *shape: obj(rng.integers(0, m, shape))
    x = obj(np.rint(rng.standard_normal((15, 256)) * np.sqrt([r.v1] * 7 + [r.v2] * 8)[:, None] * DX))
    st = dict(r=r, A=uni(Q, 8, 7, 256), B=uni(Q, 4, 40, 256), c=challenge(r, rng), I=np.array([np.isin(np.arange(256), rng.choice(256, r.m, replace=False)) for _ in range(7)]).astype(int), tag=seed, cache={})
    hat, rot = [(lambda g: g / np.linalg.norm(g))(rng.standard_normal(256)) for _ in range(22)], [haar(rng, 256) for _ in range(22)]
    st.update(O=[np.floor(o * 2.0 ** 20 + rng.random(o.shape)).astype(np.int64) for o in rot], coin=rng.integers(0, 2, (22, 32)), Om=uni(PP, 6, 1792), lam=int(rng.integers(1, PP)), seed6=rng.integers(0, 2, 16))
    bits = rng.integers(0, 2, (22, 32))
    forced = bits ^ st["coin"]
    rad = [chi.ppf(float(f @ 2.0 ** -np.arange(1, 33)) + rng.random() * 2.0 ** -32, 256) for f in forced]
    if wide_class or nobit or far:
        run = next(i for i in range(32) if forced[0, i] != forced[0, 0])
        if wide_class:
            forced[0, :20], rad[0] = 1, chi.isf(2.0 ** -33, 256)
        forced[0, run + 12] += nobit
        bits[0] = (forced[0] - st["coin"][0]) * (1 - 2 * st["coin"][0])
        rad[0] = radius(list(obj(forced[0])), 0, FINE[256], 20, 12) / 2.0 ** 48 if nobit else rad[0] + far
    hat[0] = long * hat[0]
    centre = np.array([s * a * o @ h for s, a, o, h in zip(r.sig, rad, rot, hat)])
    fine = np.rint((centre + rng.standard_normal(centre.shape) / 16) * 256) / 256
    weight = np.r_[np.full((7, 256), 1 / r.V1), np.full((1, 256), 1 / r.VW), np.where(st["I"], 1 / r.VB, 1 / r.VA)]
    xf = x.astype(float) / DX
    eta = sum(real(star(a), b) for a, b in zip(xf, joined(st, fine) * weight))
    v = np.array([real(st["c"].astype(float), a) for a in xf])
    theta = -float(st["c"].astype(float) @ eta) - (v * v * weight).sum() / 2 - log(r.M)
    while True:
        u = rng.random()
        if (u < min(1, exp(theta))) == flag:
            break
    share, pc, masks = cen(uni(PP, 7, 256), PP), cen(uni(PP, 6), PP), uni(PP, 1792)
    w = dict(a=[obj(np.floor(h * 2.0 ** 18 + rng.random(256))) for h in hat], bits=obj(bits), y=obj(np.floor(fine + .5)), x=x, eta=obj(np.rint(eta * 2 ** 19)), f=list(split(share)), pc=list(split(pc)),
             u=obj((int(u * 2 ** 16) >> np.arange(16) & 1) ^ st["seed6"]), free=[round(rad[0] * 2 ** 12) - HIGH if wide_class else 0] + [0] * 21, set={"rho0": round(rad[0] * 2 ** 14)} if far and not wide_class else {})
    w.update({k: obj(np.rint(rng.standard_normal((6, 256)) * WIDTH)) for k in ("rd", "re", "rc", "rf")})
    st.update(masks=masks, sum=(st["Om"] @ masks + pc) % PP, theta=theta, score=-float((joined(st, fine) * v * weight).sum()), shift=sqrt((v * v * weight).sum()))
    send(st, w), seal(st, w)
    return st, w


def send(st, w):
    """Image, e on I and response for the nonce of w, whose entries are read as halves where they are no short integers."""
    twice = cen(2 * w["y"])
    y = twice * pow(2, -1, Q) % Q
    st["W"], st["e"] = image(st["A"], np.r_[y[:8], y[8:15] + y[15:]]) % Q, cen(y[15:], Q)[st["I"] == 1]
    st["z"] = ((twice[:7] * pow(2, -1, PP) + st["lam"] * np.array([mul(st["c"], a + 1024 * b) for a, b in zip(*w["f"])])).ravel() + st["masks"]) % PP


messages = lambda w: dict(rd=list(w["a"]) + list(w["x"]) + [fill(bytes_of(list(w["bits"].ravel())))], re=list(w["y"][15:]), rf=list(w["f"][0]) + list(w["f"][1]),
                          rc=[w["eta"], fill(bytes_of(list(w["u"])) + list(w["pc"][0]) + list(w["pc"][1]))])


def seal(st, w, only=None, keep=False):
    """The pledges on the values of w. With keep the sent pledge stays, and the last part of the randomness is solved for it."""
    for tag, msg in messages(w).items():
        if only in (None, tag):
            cells, full = pledge(st, [cen(2 * m) * pow(2, -1, Q) % Q for m in msg], w[tag])
            st[tag] = st[tag] if keep else cells
            w[tag] = np.r_[w[tag][:2], cen(w[tag][2:] + st[tag] - full, Q)]


def tie(st, tag, a, values, target):
    """Six combinations modulo q of the rows of [a | I] on the values, less the target, with coefficients reduced and centred."""
    if tag not in st["cache"]:
        om = obj(np.random.default_rng(len(a[0])).integers(0, Q, (6, len(a), 256)))
        st["cache"][tag] = om, np.array([np.concatenate([cen(sum(mul(star(a[i][c]), o[i], Q) for i in range(len(a))), Q) for c in range(len(a[0]))] + [cen(o.ravel(), Q)]) for o in om])
    om, coef = st["cache"][tag]
    return cen(coef @ cen(np.concatenate(values)) - cen(om.reshape(6, -1) @ np.ravel(target), Q))


def check(st, w, dispute, drop=(), mask=False):
    """The names of the checks that fail. Entries that follow from others are set at their best, unless w['set'] names them."""
    r, rng, cls, bad, get = st["r"], np.random.default_rng(0), {}, [], w["set"].get
    f = figures(r)
    put = lambda c, v: cls.setdefault(c, []).extend(np.ravel(v))
    cut = lambda name, v, d: (lambda h: (h, cen(v - h * d)))(get(name, rnd(cen(2 * v), 2 * d)))
    w["seen"] = {}

    def gap(name, value, unit, bits):  # value = 2^unit times a number of so many bits, plus a remainder with a class of its own
        value = int(cen(value))
        rem = value - min(max(rnd(value, 2 ** unit), 0), 2 ** bits - 1) * 2 ** unit
        if name.split()[0] not in drop:
            bad.extend([name] * (abs(rem) > 2620 * 2 ** (unit - 1)))
            cls["=" + name] = (f["x"] / 2620 / 2 ** (unit - 1), [rem])

    def length(name, v):
        c = name.split()[0]
        w["seen"][name] = sqrt(abs(sq(obj(v)))) / f["exact"][c]
        gap(name, int(f["exact"][c]) ** 2 - sq(obj(v)), f["unit"][c], BITS[c])
    read = np.r_[w["u"], w["bits"].ravel()] if dispute else w["u"]
    bad += ["bits"] * (any(b * (b - 1) % P for b in read) and "bits" not in drop)
    U, msg = number(list(w["u"] + obj(st["seed6"]) - 2 * w["u"] * obj(st["seed6"]))), messages(w)
    short = np.r_[w["eta"], w["pc"][0], w["pc"][1]]
    put("eta", short), length("eta", short)
    ties = []
    for tag in ("rc", "rd", "re", "rf")[:4 if dispute else 1]:
        put("rand", w[tag]), length("rand " + tag, w[tag])
        ties.append((tag, tie(st, tag, [b[:2 + len(msg[tag])] for b in st["B"]], list(w[tag][:2]) + msg[tag] + list(w[tag][2:]), st[tag])))
    if not dispute:
        s = int(cen(-(st["c"] * w["eta"]).sum() - r.wr))
        s2 = get("s2", s * s)
        bad += ["square"] * ((s2 - s * s) % P != 0 and "square" not in drop)
        gap("refusal", 6 * r.Mh * (U + 1) * 2 ** 31 - (6 * 2 ** 57 + 6 * s * 2 ** 38 + 3 * s2 * 2 ** 19 + s * s2), 30, 31)
    else:
        y, x, forced, rad, hs, gs = w["y"], w["x"], w["bits"] + obj(st["coin"]) - 2 * w["bits"] * obj(st["coin"]), [], [], []
        for b in range(22):
            rho, rem = cut(f"rho{b}", radius(list(forced[b]), w["free"][b], FINE[256], 20, 12), 2 ** 34)
            (h, lo), (g1, g0) = cut("", rem, 2 ** 24), cut("", sq(w["a"][b]) - 2 ** 36, 2 ** 8)
            rad.append(rho), hs.append(h), gs.append(g1), put("small", [rho, h, g1, w["free"][b]]), put("rad", lo), put("g0", g0), put("dir", w["a"][b])
            bad += ["free"] * (not 0 <= w["free"][b] < 2 ** 15 and "free" not in drop)
        s, r1 = cut("s", np.array([r.K[b] * y[b] - 2 * rad[b] * mat(st["O"][b], w["a"][b]) for b in range(22)]), 2 ** 25)
        for c, v in (("y", y), ("x", x), ("slack", s), ("r1", r1), ("small", w["f"])):
            put(c, v)
        for c, v in (("y", y[:7]), ("w", y[7]), ("n", y[8:15]), ("e", y[15:]), ("x", x), ("slack", s), ("h", hs), ("g", gs), ("rho", rad), ("limbs", w["f"])):
            length(c, v)
        v, on = np.array([mul(st["c"], a) for a in x]), st["I"] == 1
        vi, ni = get("v", v[8:][on]), get("n", y[8:15][on])
        bad += ["copies"] * ((any(cen(vi - v[8:][on])) or any(cen(ni - y[8:15][on]))) and "copies" not in drop)
        bad += ["range"] * (any(not -2 ** 18 <= a < 2 ** 18 for a in st["e"]) and "range" not in drop)  # the judge's test on the shown e
        part = lambda W, a, b: W[0] * (a[:7] * b[:7]).sum() + W[1] * (a[7] * b[7]).sum() + W[2] * (a[8:] * b[8:]).sum()
        gap("nu", int(f["exact"]["nu"]) ** 2 - part(r.Wn, v, v) - (r.Wn[3] - r.Wn[2]) * (vi * vi).sum(), f["unit"]["nu"], BITS["nu"])
        whole = int(cen(part(r.W, np.r_[y[:8], y[8:15] + y[15:]], v) + (((r.W[3] - r.W[2]) * ni - r.W[2] * st["e"]) * vi).sum() + r.C * 2 ** 18))
        hi = get("score", min(max(whole // r.C, 0), 2 ** 19 - 1))
        put("cut", [whole - hi * r.C - min(max(rnd(whole - hi * r.C, 2 ** 24), 0), 2 ** 17 - 1) * 2 ** 24])
        t = 2 ** 18 - hi + f["ta"]
        gap("accept", 24 * 2 ** 54 + 24 * t * 2 ** 36 + 13 * t * t * 2 ** 18 + 4 * t ** 3 - 24 * r.Mh * U * 2 ** 28, 30, 31)
        om = obj(np.random.default_rng(3).integers(0, Q, (6, 7 * r.m)))
        ties += [("image", tie(st, "W", st["A"], list(y[:8]) + list(y[8:15] + y[15:]), st["W"])), ("shown", cen(cen(om, Q) @ y[15:][on] - cen(om @ st["e"], Q)))]
        if "turned" not in st["cache"]:
            st["cache"]["turned"] = np.array([np.concatenate([mul(star(st["c"]), a, PP) for a in row.reshape(7, 256)]) * st["lam"] % PP for row in st["Om"]])
        tu = st["cache"]["turned"]
        rows = cen(st["Om"] @ st["z"] - st["sum"], PP) - cen(st["Om"], PP) @ y[:7].ravel() - cen(tu, PP) @ np.ravel(w["f"][0]) - cen(1024 * tu, PP) @ np.ravel(w["f"][1]) + w["pc"][0] + 1024 * w["pc"][1]
        put("quot", cen(rows * pow(PP, -1, P)) * ("sketch" not in drop))
    put("quot", cen(sum(rows for name, rows in ties if name not in drop) * pow(Q, -1, P)))
    z = np.zeros(ROWS_OF_TEST, object)
    for c, v in cls.items():
        s, v = v if c[0] == "=" else (f["width"][c], v)
        if "class " + c not in drop:
            z = z + (mat(np.rint(rng.standard_normal((ROWS_OF_TEST, len(v))) * s).astype(np.int64), obj(v)) if s * len(v) < 2 ** 36 else wide(rng, s, obj(v), False))
    sigma = G * f["x"] / SHORT
    z = z + (obj(np.rint(rng.standard_normal(ROWS_OF_TEST) * sigma * 0.9)) if mask else 0)
    return bad + ["test"] * (int((cen(z) ** 2).sum()) > (1.05 * sigma) ** 2 * ROWS_OF_TEST and "test" not in drop)
