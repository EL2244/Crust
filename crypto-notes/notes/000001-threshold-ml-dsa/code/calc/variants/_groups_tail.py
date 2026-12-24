"""The tail of the key check of the joined form on a key on small groups, and its rows.
All masses are rounded up, and only positive masses are added. Values at the roots are in units of the mean of the normal part."""
from scipy.special import gammaincc

from _glaze_groups import *

CELL, TOP, RAISE, FACTOR = 0.001, 30.0, 84, 2.1
SPREADS = (0.4, 0.5, 0.6, 0.7, 0.8, 0.9, 1.0, 1.1, 1.25)
CENTRES = (1.05, 1.12, 1.2, 1.28, 1.36)


class Tail(namedtuple("Tail", Grouped._fields + ("m0", "mode")), Grouped):
    """A row with its own m_0, which sets the scale of kappa, and the mode of its check."""
    __slots__ = ()

    @property
    def derived(r):
        s = (6 * 2 ** 21 * 2 ** 128) // (r.m0 * 12786308645202655660)
        return r.m0, s, (s * r.b5 // 10 ** 5) >> 64

    honest_rests = property(lambda r: r.m * comb(r.n - 1, r.signers - 1))


TAILS = [
    Tail(161, F87, 17, 25, 17, 110000, 27000, 55000, 7356, 157, 1299000000, 128, 161, 2851, 14, 19, 944, 2586, 3, LESS, 44, "spared"),
    Tail(162, F87, 17, 25, 17, 110000, 26500, 55000, 6871, 144, 1227000000, 128, 161, 2669, 13, 15, 964, 3276, 4, LESS, 41, "spared"),
    Tail(163, F87, 17, 25, 17, 110000, 26500, 55000, 6524, 138, 1176000000, 128, 161, 2530, 13, 13, 964, 3780, 5, LESS, 39, "spared"),
    Tail(164, F87, 13, 19, 13, 105000, 26000, 50000, 6010, 148, 1102000000, 128, 162, 2032, 12, 8, 982, 4096, 3, LESS, 37, "spared"),
    Tail(165, F87, 17, 25, 17, 110000, 26500, 55000, 7042, 150, 1253000000, 128, 161, 2730, 14, 16, 964, 3072, 3, LESS, 45, "late"),
    Tail(166, F87, 17, 25, 17, 110000, 26500, 55000, 6471, 135, 1169000000, 128, 161, 2510, 13, 13, 964, 3780, 4, LESS, 41, "late"),
    Tail(167, F87, 17, 25, 17, 110000, 26500, 50000, 6139, 130, 1121000000, 128, 161, 2382, 13, 11, 966, 4468, 5, LESS, 39, "late"),
]
BASE = {161: 141, 162: 142, 163: 143, 164: 147, 165: 141, 166: 142, 167: 143}


def parts(r):
    """Shapes, the value at a root of one polynomial of variance 1, the variances of a rest and the sum of its squared weights."""
    w, terms = r.key.weights(r.signers), r.key.terms(r.signers)[1]
    var = [float(sum(n * w[p] ** 2 * r.key.steps(p[0], x / 1000) for p, n, _ in terms)) / 4 ** GRID for x in r.rho]
    v = [float(x) for x in r.variances]
    return (r.fmt.l, r.fmt.k - 1, 1), 256 / np.array(v), np.array([var[0], var[1], var[1]]), float(sum(n * w[p] ** 2 for p, n, _ in terms))


def eps(r, variance, weights, nats):
    """The root of what normal values of this variance in squared steps add at a root, but for exp(-nats), and the rounding to 1 / D."""
    shape, unit, _, _ = parts(r)
    a = unit * variance * weights / 4 ** GRID
    x = optimize.minimize_scalar(lambda s: (nats - sum(n * log(1 - s * y / a.max()) for n, y in zip(shape, a))) / s, bounds=(1e-3, 0.999), method="bounded").fun * a.max() if a.max() else 0
    return sqrt(x) + 163 / 32 / r.scale * sqrt(unit @ shape)


@functools.cache
def masses(shape, scales):
    """A sum of gamma variables of mean 1 on cells, each part at the upper end of its cell, and the mass past TOP."""
    n, out = int(TOP / CELL), None
    e = np.arange(n + 1) * CELL
    for k, w in zip(shape, scales):
        s = gammaincc(k, e / w)
        m = np.concatenate([[0], s[:-1] - s[1:], s[-1:]])
        if out is not None:
            c = np.convolve(out, m)
            m = np.append(c[:n + 1], c[n + 1:].sum())
        out = m
    return e, out[:-1], out[-1]


def spectrum(r, var):
    shape, unit, _, _ = parts(r)
    a = unit * var
    mean = float(a @ shape)
    return (mean, *masses(shape, tuple(np.round(a / mean, 9))))


def over(f, p, far, bar, cells=2000):
    """The chance that the mean of 128 independent values f >= 0 with masses p passes bar."""
    if bar <= 0:
        return 1.0
    j = np.ceil(f / (128 * bar / cells) - 1e-9).astype(int)
    big = j > cells
    q, out = np.bincount(j[~big], p[~big], cells + 1), far + p[big].sum()
    for _ in range(7):
        c = np.convolve(q, q)
        out, q = min(2 * out + c[cells + 1:].sum(), 1.0), c[:cells + 1]
    return out


def limits(r):
    """The unit of kappa, and the bars of (K3) and (K4) on mean + (theta / tau) deviation, in units of Gamma."""
    s, b, tau, theta = r.derived[1] / 2 ** 64, r.derived[2], r.fmt.tau, r.fmt.spread
    unit = s * sqrt((1 + r.wide) / (1 - float(r.omega2)))
    extra = 16 * b * (sqrt(tau) + sqrt(theta * sqrt(127))) + 64 * tau + 656 * theta
    return unit, (b * b - extra) / (tau * unit * unit), ((r.big_b ** 2 - (r.d0 / 1e4) ** 2) / (1 + r.wide) - 2.0 ** -50) / tau


def tests(r, low, high):
    """For roots between low and high: the intervals of squares that (K3) and (K4) read, with their bars."""
    unit, three, four = limits(r)
    floor = 2.0 ** -10 * sqrt(1 - float(r.omega2))
    return ((low ** 2, (np.maximum(high, floor) + RAISE / unit) ** 2, three), (low ** 2, high ** 2, four))


def best(r, mean, squares, p, far, fine=8000, keep=3):
    """The least bound over a and mu, by deviation <= a / 2 + distance^2 / 2 a."""
    low, high, bar = (x / mean for x in squares)
    ratio = r.fmt.spread / r.fmt.tau

    def at(mu, a, cells):
        f, least = (lambda x: x + ratio * (x - mu) ** 2 / (2 * a)), mu - a / (2 * ratio)
        return over(np.maximum(f(low), f(high)) - least, p, far, bar - ratio * a / 2 - least, cells), (mu, a)
    coarse = sorted(at(mu, a, 600) for mu in CENTRES for a in SPREADS)
    return min(at(*x[1], fine) for x in coarse[:keep])


def roots(r, rounding=True):
    """The mean and the masses of the normal part, and for each cell the interval that holds the root of Gamma of the rest."""
    _, _, var, weights = parts(r)
    mean, e, p, far = spectrum(r, var + weights / 4 ** GRID)
    x = eps(r, 1, weights, log(512)) if rounding else 0.0
    return mean, p, far, np.maximum(np.sqrt(np.maximum(e - 3 * CELL, 0) * mean) - x, 0), np.sqrt(e * mean) + x


def fail(r, show=False, rounding=True, **k):
    """log2 of delta: the factor times the chance of the event on the normal part of a rest, for (K3) and (K4) with no cut."""
    mean, p, far, low, high = roots(r, rounding)
    found = [best(r, mean, y, p, far, **k) for y in tests(r, low, high)]
    total = log2(FACTOR * sum(y[0] for y in found) + 1e-320)
    return (total, [(round(log2(y[0] + 1e-320), 1), y[1]) for y in found]) if show else total


def cut(r, bound=364.4):
    """log2 of the factor times the chance that some coefficient of kappa beside the first passes 364, on the normal part."""
    mean, p, far, low, high = roots(r)
    unit, keep, floor = limits(r)[0], p > 0, 2.0 ** -10 * sqrt(1 - float(r.omega2))
    hi, lo, lp, out = np.maximum(high[keep], floor) / sqrt(mean), np.maximum(low[keep], floor) / sqrt(mean), np.log(p[keep]), 128 * far
    for a in range(7):
        size, count = np.unique(np.round(np.abs(np.cos(np.pi * 2 ** a * (2 * np.arange(128) + 1) / 256)), 12), return_counts=True)
        value = lambda s: sum(n / 2 * (logsumexp(lp + s * x * hi) + logsumexp(lp - s * x * lo)) for x, n in zip(size, count)) - s * 128 * bound / (unit * sqrt(mean))
        out += 2 * 2 ** (6 - a) * exp(min(optimize.minimize_scalar(value, bounds=(0.1, 40), method="bounded").fun, 0))
    return log2(FACTOR * out + 1e-320)


def pairs(key, which=0):
    """(log2 of a count, a bound on the correlation) for pairs of rests of two honest parties, or of one party, as in set_counts_late.py, with 0.001 for integer variances."""
    text, names = open(os.path.join(HERE, "set_counts_late.py")).read(), {}
    exec("from _group_keys import C, gcd\nfrom math import log2\nimport numpy as np\n" + text[text.index("def classes"):text.index("def exact")], names)
    return [(c, x + 0.001) for c, x in names["classes"](key)[which]]


late_bits = lambda key, bits: optimize.brentq(lambda d: np.logaddexp2.reduce([c - min(2 * d / (1 + x), 199) for c, x in pairs(key)]) + bits, 1, 200)
asked = lambda r: {"spared": 93 + log2(r.honest_rests), "late": late_bits(r.key, 93)}[r.mode]


# ---- the late check: which rests are open
def apart(r, t):
    """For a rest beside t honest signers: the sums of squared weights on inner and on other copies, and the variance of the hidden vector in each part."""
    key, w, m = r.key, r.key.weights(r.signers), r.m
    inner = float(sum(w[z, j] ** 2 * key.kappa[z] * comb(t - 1, j - 1) * comb(m - t, z - j) for z, j in w))
    hidden = [1 / float(sum(comb(m, z) * key.omega[z] * 4 ** GRID / (key.steps(z, x / 1000) - 4) for z in key.alpha)) for x in r.rho]
    return inner, parts(r)[3] - inner, np.array([hidden[0], hidden[1], hidden[1]])


def given(r, t, a, y, side):
    """ln of masses on the cells of y of a value over (side 1) or under (side -1) the root of Gamma, when the known part has the root a."""
    shape, unit, _, _ = parts(r)
    c, x = unit * apart(r, t)[2] / t ** 2, 1 - np.geomspace(0.03, 1, 40) if side > 0 else -np.geomspace(0.01, 30, 40)
    head = -sum(n * np.log1p(-x * b / c.max()) for n, b in zip(shape, c))
    tail = np.array([np.minimum((head + (x / c.max()) * (z * z / (1 - x) - (y ** 2)[:, None])).min(1), 0) for z in a])[:, ::side]
    with np.errstate(divide="ignore"):
        return np.hstack([tail[:, :-1] + np.log(-np.expm1(np.minimum(np.diff(tail, axis=1), 0))), tail[:, -1:]])


def opened(r, t, bits, cells=3000):
    """log2 of a bound on the chance that a rest is open, where a closed rest fails with chance under 2^-bits given the known part."""
    inner, other, hidden = apart(r, t)
    whole = spectrum(r, parts(r)[2])[0]
    mean, e, p, far = spectrum(r, parts(r)[2] - hidden / t ** 2)
    a, y, near = np.linspace(0, 3 * sqrt(whole), 1000), np.linspace(0, sqrt(14 * whole), 1200), eps(r, 4, inner, 120)
    hi, lo = np.searchsorted(a, np.sqrt(e * mean) + eps(r, 1.5, other, 120)), np.maximum(np.searchsorted(a, np.sqrt(np.maximum(e - 3 * CELL, 0) * mean) - eps(r, 1.5, other, 120)) - 1, 0)
    far, keep = far + p[hi >= len(a)].sum(), hi < len(a)
    above, below = given(r, t, a, y, 1), given(r, t, a, y, -1)
    high, low = np.append(y[1:], 10 * y[-1]) + near, np.maximum(np.append(y[::-1][1:], 0) - near, 0)
    ratio, need, out, used = r.fmt.spread / r.fmt.tau, bits * LN2 + log(3), 128 * exp(-120), []
    for (_, top, bar), (bottom, _, _) in zip(tests(r, 0 * high, high), tests(r, low, low)):
        def at(mu, s, th, cells):
            f, x0 = (lambda x: x + ratio * (x - mu) ** 2 / (2 * s)), mu - s / ratio
            room = 128 * (bar / whole - ratio * s / 2 - f(x0))
            up_, down = (np.minimum(f(np.maximum(top / whole, x0)) - f(x0), room) / room, np.minimum(f(np.minimum(bottom / whole, max(x0, 0))) - f(max(x0, 0)), room) / room)
            both_ = np.logaddexp(logsumexp(above + th * up_, axis=1)[hi[keep]], logsumexp(below + th * down, axis=1)[lo[keep]])
            both_ += np.log1p(-np.exp(-both_))
            return over(np.maximum(both_, 0), p[keep], far, (th - need) / 128, cells), (mu, s, round(th))
        coarse = sorted(at(mu, s, th, 500) for mu in (1.3, 1.4, 1.5) for s in (0.5, 0.6, 0.75) for th in need * np.array([2.5, 4, 6, 9]))
        found = min(at(*x[1], cells) for x in coarse[:2])
        out, used = out + found[0], used + [found[1]]
    return log2(min(1.02 * out, 1.0)), used


def eta(r, bits=93):
    n = {t: r.m * comb(r.m - 1, t - 1) * comb(r.t - 1, r.t - t) for t in range(1, r.m + 1)}
    b = {t: opened(r, t, bits + log2(r.m * n[t]))[0] if t > 1 else 0 for t in n}
    return n, b, 1 + sum(n[t] * 2 ** b[t] for t in n)


# ---- KeyCheck in integers (specs/glaze-centred.md, section 3, on the numbers of specs/glaze-joined.md, section 2)
mp.mp.prec = 120
COSINES = [int(mp.nint(mp.cos(mp.pi * i / 256) * 2 ** 48)) for i in range(512)]
AT = np.array([[COSINES[t * (2 * z + 1) % 512] for t in range(128)] for z in range(128)], object)
LN2W = 58966440806378323534486035691038621100


def numbers(r):
    one, ms = 2 ** 120, lambda a, b, s: (a * b + (1 << s - 1)) >> s
    m0, s, b = r.derived
    t = LN2W * r.m1 // (3 * 2 ** 22)
    bq = (b * (LN2W * m0 // (6 * 2 ** 21))) >> 6
    room = ((ms(bq, bq, 120) - one * r.d0 ** 2 // 10 ** 8) * one // (one + t)) >> 56
    return ms(s, math.isqrt((one + t) * one), 120), room, 2 ** 128 // (2 ** 64 - math.floor(r.omega2 * 2 ** 64)), b


def key_check(x, r):
    """The verdict on a scaled rest of 15 polynomials, kappa, and what the proof reads: the raise, the largest error at a root and the largest coefficient before the cut."""
    s, room, inv, b = numbers(r)
    l, d, tau, spread = r.fmt.l, r.scale, r.fmt.tau, round(100 * r.fmt.spread)
    auto = lambda p: [sum(int(np.dot(y[t:], y[:256 - t])) - int(np.dot(y[:t], y[256 - t:])) for y in p) for t in range(128)]
    cut0 = lambda a, c: a // c if a >= 0 else -(-a // c)
    groups = zip((x[:l], x[l:l + 1], x[l + 1:]), (r.variances[0], r.variances[2], r.variances[1]))
    g = np.sum([[cut0(a * 2 ** 64 * v.denominator, d * d * v.numerator) for a in auto(p)] for p, v in groups], axis=0, dtype=object)
    room = 2 * ((room + 2 ** 72 // 10 ** 6) // 2) - 2 ** 72 // 10 ** 6 - 2 ** 12 - tau * g[0]
    if room < 0 or spread * math.isqrt(2 * sum(a * a for a in g[1:])) > 100 * room:
        return "K4", None, None
    at = lambda p: AT @ (np.array(p, object) * ([1] + [2] * 127))
    target = np.array([((s >> 20) * math.isqrt(max(((a >> 48) * inv) >> 64, 2 ** 44) << 64)) >> 76 for a in at(g)], object)
    raw = [(a + 2 ** 86) >> 87 for a in target @ AT]
    kappa = raw[:1] + [max(-364, min(364, a)) for a in raw[1:]]
    gap = at(kappa) - target * 2 ** 16
    lift = 1 - (min(gap) >> 48)
    kappa[0] += lift
    whole = np.array(kappa + [0] + [-a for a in kappa[:0:-1]], np.int64)
    square = np.convolve(whole, whole)
    square = square[:256] - np.append(square[256:], 0)
    m2 = int(whole @ whole)
    left, more = b * b - tau * m2, sum(int(a) ** 2 for a in square) - m2 * m2
    verdict = "pass" if abs(kappa[0]) <= 29524 and left >= 0 and spread ** 2 * more <= (100 * left) ** 2 else "K3"
    return verdict, whole, (lift, float(max(abs(a) for a in gap)) / 2 ** 48, max(abs(a) for a in raw[1:]))


def sufficient(x, r):
    """The three conditions of the tail bound, on the real values at the roots, with (ii) read at 22 common raises."""
    v = np.repeat([float(a) for a in (r.variances[0], r.variances[2], r.variances[1])], [r.fmt.l, 1, r.fmt.k - 1])[:, None]
    gamma = (abs(np.fft.fft(x / r.scale * np.exp(-1j * np.pi * np.arange(256) / 256))) ** 2 / v).sum(0)[:128]
    unit, three, four = limits(r)
    ratio, root = r.fmt.spread / r.fmt.tau, np.maximum(np.sqrt(gamma), 2.0 ** -10 * sqrt(1 - float(r.omega2)))
    stat = lambda y: y.mean() + ratio * y.std()
    flat = unit * abs(root @ np.cos(np.pi * np.outer(2 * np.arange(128) + 1, np.arange(1, 128)) / 256)).max() / 128
    return flat <= 364.4 and max(stat((root + a / unit) ** 2) for a in np.linspace(0, RAISE, 22)) <= three and stat(gamma) <= four, stat(gamma) / four, flat
