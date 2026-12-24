"""The model behind proofs/pingo-two-rounds.md: level, range, primes, and the bytes of an attempt and of a listing."""
from functools import lru_cache

from scipy.special import betainc
from scipy.stats import gamma

from _few import _fit, points
from _shared_lack import CHANCE, ENDS
from _pingo import *

PRIMES = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43)
LABEL, ROW, LOG_Q = 256, 32, 64  # bits of a label for each prime; bytes of a seed; log2 of the count of prepared attempts
P1, P2 = 2063, 509  # the response lives modulo P1 P2 > 2^20, and its residue modulo P1 comes from seeds
FINE, BLOCK = STEP / 16, 240  # the unit of a cheater's extreme score; attempts of a pool, which has one block


scale = lambda s: 2.0**(14 + s) / STEP  # units of the test value in one nat
widen = lambda b, s: sqrt(b * b + 49 * 14 / scale(s))  # the spectrum of G is rounded to integers, and raised by three deviations
slack = lambda b: 0.044 * b + 0.0006  # what a cheater's score may exceed its forced value by
size_u = lambda b, s: ceil(log2(24.02 * scale(s) * b / 7 + 64)) - 4


@lru_cache(None)
def extremes(b, most):
    """For each sign and 0 to 'most' cheaters: (least value, masses) of sign times their extreme total, in the unit FINE."""
    out = {}
    for sign, base, least in ((1, slack(b) - b * b / 2, 1.001 * b), (-1, slack(b) + 0.501 * b * b, 0)):
        m = np.arange(ceil((base + b * least) / FINE), ceil((base + 24.1 * b) / FINE) + 1)
        y = (m * FINE - base) / (b * (1 + 2**-9.7))
        tail = sum(p * betainc(128, 0.5, np.clip(1 - (y / q)**2, 0, 1)) / 2 for p, q in zip(CHANCE, ENDS))  # the chance that the value exceeds m
        one, total = np.append(1 - tail[0], -np.diff(tail)), (0, np.ones(1))
        for c in range(most + 1):
            out[sign, c] = total
            total = (total[0] + m[0], np.convolve(total[1], one))
    return out


def over(y, v):
    """E(exp(y + theta) - 1)+ for theta normal with variance v and mean -v/2."""
    a, c = y + log_ndtr((y + v / 2) / sqrt(v)), log_ndtr((y - v / 2) / sqrt(v))
    return np.exp(c) * np.expm1(a - c)


def less_offset(total, w):
    """(values in nats, masses) of a total less the offset phi, uniform below w nats and rounded down to the unit FINE."""
    n = ceil(w / FINE)
    u = np.append(w / FINE - (n - 1), np.ones(n - 1)) * FINE / w
    return (total[0] - n + 1 + np.arange(len(total[1]) + n - 1)) * FINE, np.convolve(total[1], u)


def tilt(a, cheats, b, w, end):
    """A function that gives (2^64 (Z - 1), t) at a level, for the upper end 'end' of the range."""
    parts = [(*less_offset(extremes(b, cheats)[1, c], w), (a - c) * b * b) for c in range(cheats + 1)]
    wraps = {t: [over(x - end + t, v) / expm1(t) for x, _, v in parts] for t in (0.01, 0.02, 0.03, 0.05)}

    def count(top):
        top, first = ceil(top / STEP) * STEP, []
        for x, m, v in parts:
            one = over(x - top, v)
            first.append((one, one - np.expm1(x - top) < 2.0**-10))
        z = lambda t: max(float(m @ np.where(e, 2 * d + 1, d)) for (_, m, _), (one, e), k in zip(parts, first, wraps[t]) for d in [(1 + 2.0**-10) * (one + k)])
        return min((2.0**LOG_Q * (1 + 1e-5) * z(t), t) for t in wraps)
    return count


def below(a, cheats, b, w, L):
    """log2 of the chance that the total less phi lies at or under -L w."""
    out = []
    for c in range(cheats + 1):
        start, m = extremes(b, cheats)[-1, c]
        x, phi, v = -(start + np.arange(len(m))) * FINE, (np.arange(64) + 1) / 64 * w, (a - c) * b * b  # phi is rounded up
        out.append(np.mean([m @ ndtr((p - L * w + 2.0**-20 - x + v / 2) / sqrt(v)) for p in phi]))
    return log2(max(out))


def geometry(a, cheats, b0, ps, s, ratio=None):
    """The row for these primes, or None if their product is too short. With 'ratio' the two ends are scaled from an exact row."""
    b, G = ceil(widen(b0, s) * 1e4) / 1e4, ps[-1]
    w, unit = float(np.prod(ps[:-1], dtype=object)) / scale(s), b * sqrt(a)
    if ratio:
        L, top = ceil(ratio[1] * unit / w + 0.8), ratio[0] * unit
        return dict(b=b, p=exp(-top) * -expm1(-w) / w) if (G - L) * w > top * (1 + 6 / ratio[0]**2) else None
    L = next(n for n in range(int(14 * unit / w), 999) if below(a, cheats, b, w, n) <= -90 - LOG_Q)
    count = tilt(a, cheats, b, w, (G - L) * w)
    lo, hi = int(700 * unit), int(100 * min(11 * unit, (G - L) * w))
    if hi <= lo or count(hi / 100)[0] > 0.27:
        return None
    while hi - lo > 1:
        mid = (lo + hi) // 2
        lo, hi = (lo, mid) if count(mid / 100)[0] <= 0.27 else (mid, hi)
    v0, edge = ceil(hi / 100 / STEP), brentq(lambda x: below(a, cheats, b, w, x) + 90 + LOG_Q, L - 1, L)
    return dict(b=b, top=hi / 100, L=L, w=w, p=exp(-(v0 + 0.5) * STEP) * -expm1(-w) / w, z=count(hi / 100)[0], t=count(hi / 100)[1], low=below(a, cheats, b, w, L),
                chain=ceil((v0 + L * w / STEP) / 256), ratio=(hi / 100 / unit, (edge - 0.8) * w / unit))


def loss(r, a, t, f, eta, sets):
    """(bits lost in all, log2 c0) at an advantage of 2^-192, with all statistical terms at zero."""
    q = 2.0**LOG_Q
    c0 = 0.51 / 7.988 * (450 * max(min(a, t - f), 0.55 * a) * q + 30 * sets * a * 2.0**62 + 2**20) / 4.0**43
    inner = lambda x: r["z"] + a * q * (CUT + 2.0**-101) + (2 * a + 2) * q * 2.0**-109 + 0.51 * q * x * 2.0**-85 + (1 - 1 / x) * (log(eta) - 192 * log(2))
    core = 2.0**-66 + (1 - 2.0**-14) * min(inner(x) for x in np.geomspace(2, 2**20, 2000))
    return min(x * c0 + 2.0**-8 + (1 - 1 / x) * core for x in np.geomspace(2, 2**12, 2000)) / log(2) + 192, log2(c0)


def root_cap(active, parties, variance, key, first, second, b):
    """A union bound on the chance that G passes B^2/16 at some root of some rest, for Gaussian rests."""
    v1, v2 = first**2 / active, second**2 / active - ROUNDING
    one, two = (256 * variance * key[0]**2 / v1, 256 * variance * key[1]**2 / v2)  # the mean of one term of Gamma at a root
    x = b * b / 16 * (1 - max(1200**2 / v2, 32 * 1183**2 / v1)) - 14 / scale(0)
    u = np.linspace(0, x, 4001)
    return 128 * parties * comb(parties - 1, active - 1) * (np.trapezoid(gamma.pdf(u, 5, scale=one) * gamma.sf(x - u, 6, scale=two), u) + gamma.sf(x, 5, scale=one))


label = lambda p, n=LABEL: ceil(ceil(n / log2(p)) * log2(p) / 8)
labels = lambda ps, n=LABEL: sum(label(p, n) for p in ps)
table = lambda ps, n=LABEL: sum((p - 1) * labels(ps[i + 1:], n) for i, p in enumerate(ps[:-1]))
entries = lambda mu: ((9, 257), (31, 1), (0, 16), (15, 1), (9, 3), (31, 1), (16, 3), (15, 3), (mu, 256), (2 * mu + 10, 1), (64, 1), (33, 1), (34, 1))


class Form:
    """T sign, 'active' draw nonces, f + 1 speak. load: share of attempts in which the busiest is active; speak: in which it speaks."""

    def __init__(self, T, f, active, load=None, speak=None, pool=BLOCK):
        self.T, self.f, self.A, self.pool = T, f, active, pool
        self.load, self.speak = load or active / T, speak or load or (f + 1) / T

    def parts(self, ps, s, b, packed):
        """Bytes: (sent, received with f readers, received if all read) for an attempt; (sent, received) for a listing and for a list."""
        T, f, A, L, sp, G = self.T, self.f, self.A, self.load, self.speak, ps[-1]
        size = lambda m: bits(m, T, f, 43) / 8
        ell, mu = ceil(log2(G)) + ceil(sum(map(log2, ps[:-1]))), size_u(b, s)
        vec, halves = sum(n * size(m) for m, n in entries(mu)), ell * size(0) + 2
        ands = (G + 4 * f + 2) * 27 + 46 * f + (f + 1) * (G + 8) + (f + 2) * G + 150
        fixed = 128 * (size(20) + size(40) + size(12 + s)) + size(60) + 3 * (size(64) + size(33) + size(34)) + 32 * 116  # with the folding
        once = 32 * 100 + 96 * T + 400  # the engine's check, verdicts, toss, names and commitments
        up = L * (1000 * CELLS + 2 + vec + 1440 * packed) + sp * (halves + table(ps) + 32) + ands / 8 + G * (f + 1) * ROW + (L * (fixed + 3360) + once) / self.pool
        use = L * 1000 * CELLS + 256 * (size(mu) + 0.5) + 16 + ands / 8 + ((A - L) * fixed + once) / self.pool
        z = ceil(1280 / (f + 1)) * 21 / 8 + sp * (T - f - 1) * 32 if packed else L * 1280 * 21 / 8
        self.detail = dict(vec=vec, halves=halves, ands=ands, table=table(ps), rows=G * (f + 1) * ROW, labels=(f + 1) * labels(ps), z=z, ell=ell, mu=mu)
        return ((up, use + f * (L * vec + sp * halves), use - 256 * (size(mu) + 0.5) + (A - L) * vec + (f + 1 - sp) * halves),
                ((f + 1) * labels(ps) + ell / 8 + z, 48 * (1 - L)), (32 * (f + 1), 32 * (f + 1) + 100))

    def streams(self, mu, ell, ands, packed):
        """MB of streams of set seeds for an attempt."""
        T, f, A = self.T, self.f, self.A
        entry = lambda m: 4 + 2 * (m + 43) / 8
        each = lambda n: (n - n / T) * comb(T - 2, f) + n / T * comb(T - 1, f)
        return (each(A) * sum(n * entry(m) for m, n in entries(mu)) + each(f + 1) * ell * entry(0) + comb(T - 1, f) * (ands / 4 + 1280 * 4 * packed)) / 1e6


def lists(p, c, attempt, listing, list_, block=None, most=64):
    """(rounds, sent, K, received with readers, received, bodies) in kB, for lists of K attempts with a chain and reclaim.
    A list lies in one block, whose last attempts may be dropped. With no block, lists stay full."""
    out = []
    for K in range(1, min(most, int(6 / p) + 3)):
        if block is None:
            n = 1 / (-expm1(K * log(1 - p)) * c)
            runs = [(n, n * K, 1 / (p * c))]
        else:
            runs = []
            for drop in {0, K // 4, K // 2, K - 1}:
                val = np.zeros((block + 1, 3))  # lists, bodies and passes from r free attempts
                for r in range(drop + 1, block + 1):
                    k = min(K, r)
                    at = p * (1 - p)**np.arange(k)
                    val[r] = (1, k, at.sum()) + at @ val[r - 1 - np.arange(k)] + (1 - p)**k * val[r - k]
                runs.append((val[block, 0] / val[block, 2] / c, val[block, 1] / val[block, 2] / c, block / val[block, 2] / c))
        out += [(2 * n, (used * attempt[0] + bodies * listing[0] + n * list_[0]) / 1000, K,
                 *((used * x + bodies * listing[1] + n * list_[1]) / 1000 for x in attempt[1:]), bodies, used) for n, bodies, used in runs]
    return [x for x in out if not any(y[0] <= x[0] and y[1] < x[1] for y in out)]


@lru_cache(None)
def chains():
    """For each top prime, count of primes and size in tenths of a bit: the lower primes with the shortest table."""
    best = {}
    for G in (11, 13, 17, 19, 23):
        rest_ = [p for p in PRIMES if p != G]
        for k in range(3, 9):
            for low_ in combinations(rest_, k):
                size = log2(G) + sum(map(log2, low_))
                if 23 <= size < 29:
                    key, cost = (G, k, int(10 * size)), table(low_ + (G,))
                    if key not in best or cost < best[key][0]:
                        best[key] = (cost, low_ + (G,))
    return [x[1] for x in best.values()]


def fit_two(form, parties, variance, key, chosen=None, rounds=2.15):
    """The row at the chosen (widths, scale, primes), or at those with the fewest bytes sent at this mean number of rounds."""
    A, cheats, ratio = form.A, min(form.f, form.A - 1), (9.2, 15.3)
    widths = [(x, y, *pad(A, parties, variance, key, x, y)) for x in range(95000, 125001, 2500) for y in range(18500, 24001, 250)]
    widths = [x for x in widths if x[3] > 2 / rounds + 0.005]
    front = sorted((x for x in widths if not any(y[2] <= x[2] and y[3] > x[3] for y in widths)), key=lambda x: x[2])
    front = front[::max(1, len(front) // 12)]

    def rough(wd, ps, s, packed):  # the list that just meets the rounds
        g = geometry(A, cheats, wd[2], ps, s, ratio)
        if g is None:
            return np.inf
        attempt, listing, list_ = form.parts(ps, s, g["b"], packed)
        return attempt[0] / (g["p"] * wd[3]) + rounds / 2 * (log(1 - 2 / rounds / wd[3]) / log(1 - g["p"]) * listing[0] + list_[0])
    if chosen:
        wd, s, ps = (*chosen[:2], *pad(A, parties, variance, key, *chosen[:2])), *chosen[2:]
        g = geometry(A, cheats, wd[2], ps, s)
    for _ in range(0 if chosen else 2):
        ranked = sorted(((rough(wd, ps, s, True), wd, ps, s) for wd in front for ps in chains() for s in (0, 1, 2)), key=lambda x: x[0])
        g, (_, wd, ps, s) = next((g, x) for x in ranked if (g := geometry(A, cheats, x[1][2], x[2], x[3])))
        ratio = g["ratio"]
    pts, packed = min(((lists(g["p"], wd[3], *form.parts(ps, s, g["b"], k), BLOCK), k) for k in (False, True)), key=lambda x: at_rounds(x[0], rounds) or np.inf)
    form.parts(ps, s, g["b"], packed)
    return g | dict(first=wd[0], second=wd[1], passes=wd[3], ps=ps, s=s, packed=packed, points=pts, detail=dict(form.detail))


def local_two(p, c, rate, cells, load=1.0, response=RESPONSE, extra=0.0, tests=0, cap=None, each=0.18):
    """(rounds, sent, received) in kB for local tests in two rounds: each signer answers all attempts that pass its own test. A session takes 'each' kB
    from a worker and brings it a digest and a seed, 112 bytes, of each of the 'tests' workers. A size above 'cap', the K of a row, runs as sessions side by side."""
    most, count = int(7 / (p * c)) + 3, lambda K: -(-K // cap) if cap else 1
    return [(*session(K, p, c, load * (cells + rate * response) + extra, 0, count(K) * load * each, 2, 0, K),
             session(K, p, c, load * cells, 0, count(K) * (0.13 + load * 0.112 * tests), 2, 0, K)[1]) for K in range(1, most, max(1, most // 150))]
