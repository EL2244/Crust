"""The bound on failed key checks of proofs/pingo-check-factor.md, on the ten rows on a ramp.

Run: python3 pingo_check_factor.py   (about four minutes)

Part 1 gives the constants of Lemmas 1 and 2, part 2 the rate p of Lemma 3 and part 3 the sums of Lemma 4 and the theorem. Sums are in
double precision. Values are rounded outward to cells, levels are lowered by a share 10^-9, and p is raised by a share 10^-6 and then to
three digits. Part 4 holds controls: the integer program Shape at the level and without the margin, a sample of the event against p, the
masses of cells against a closed form at 330 bits, one shell in long double, listed weights against the correlations, one coefficient
against Lemma 2, and three normal numbers against the inequality of Lemma 4.
"""
from itertools import product
from math import ceil, exp, factorial, floor, lgamma, log1p, log2, pi, sqrt, tan

from mpmath import mp, mpf
from scipy import integrate, optimize, special, stats

import _shared_fixed as fixed
from _shared_keys import *

BT = (398162, 421156, 258382, 433258, 511318, 278350, 372747, 287427, 299529, 312236)  # Table 1 of specs/pingo.md
SHIFT, ROUNDING, ORDER, STEP, GRID, SIZE = 82, 7.99, 2**14, 0.001, 0.05, 2**21
EDGES = (4.5, 5.5, 6.5, 7.5, 8.5, 9.5, 10.5, 12, 13.5, 15, 17.5)
SEARCH = (0.5, -1, -8), (2, 3, 3)  # the box in which the three numbers of a shell are searched
BALL = exp(-640 * (0.2 - log(1.2))) + exp(-768 * (0.2 - log(1.2)))
choose = lambda n, k: comb(n, k) if 0 <= k <= n else 0
theta = lambda x: 2 * sum(exp(-2 * pi**2 * x * k * k) for k in range(1, 4))
up = lambda x, d=1: f"{ceil(x / 10**(floor(log(x, 10)) - d)) * 10**(floor(log(x, 10)) - d):.{d}e}"


class Row:
    def __init__(self, k):
        self.row = ROWS[k]
        _, _, n, f, t, *_ = self.row
        self.n, self.f, self.t, self.g, self.k = n, f, t, n - t + 1, min(f, 3)
        self.s, v, z, self.beta = RAMP[n, t]
        self.piece, self.noise, self.var = steps(v), steps(z), rest_variance(n, t)
        (self.v1, self.v2), omega, self.bt = widths(self.row)
        self.gain, self.d, self.sets = SCALE**2 / (1 - omega), 1024 * lcm(*range(1, min(self.g, t) + 1)), comb(n - 1, t - 1)
        self.star = max(min(b for a, b in enumerate(self.beta) if b and a <= t - 1 - j and self.s - 1 - a <= n - t - (named - 1 - j))
                        for named in range(1, self.k + 1) for j in range(named) if j <= t - 1 and named - 1 - j <= n - t)
        self.tau = self.star / 2**30
        self.e = ROUNDING + sqrt(self.gain * 256 * (5 / self.v1 + 6 / self.v2)) * (1 / (2 * self.d) + sqrt(1.2) * self.tau)
        self.level = self.bt**2 - 14 * self.e * self.bt - 556 * self.e**2
        self.a, self.b = (self.gain * 256 * (float(x) / 2**20 + self.tau**2) / y for x, y in zip(self.var, (self.v1, self.v2)))
        self.vectors, self.every = comb(n, self.g) + comb(n, self.s), sum(comb(n, j) for j in range(f + 1))
        first = 1 / (1 + 1 / min(self.noise))
        least = min(b for b in self.beta if b)**2 / 2**40
        self.later = min(1 / (1 / min(x, y) + self.k / (least * y)) for x, y in zip(self.piece, self.noise))
        assert self.bt == BT[k] and max(map(abs, left(n, t).values())) <= 1 and self.later > 100
        self.smooth = exp(2816 * (self.k * theta(first) + self.vectors * theta(self.later)))
        self.range = n * self.sets * sum(2 * c * exp(-(a - 1 / (2 * self.d))**2 / (2 * float(x) / 2**20)) for c, a, x in zip((1280, 1536), (128, 32), self.var))

    def values(self, x):
        return np.maximum(np.sqrt(x), SCALE / 1024) + SHIFT

    def height(self, x):
        """S of Lemma 1, from the values h^2 at the 128 roots."""
        a = self.values(x)
        return statistic(a**2) + 89.52 * self.e * a.max(axis=-1)

    def cells(self):
        """The masses of a G5 + b G6 on cells, in units of the smaller weight, as a mixture of gamma distributions."""
        unit, ratio, m, j = min(self.a, self.b), min(self.a, self.b) / max(self.a, self.b), 6 if self.b >= self.a else 5, np.arange(2000)
        w = np.exp(special.gammaln(j + m) - special.gammaln(j + 1) - lgamma(m) + m * log(ratio) + j * log1p(-ratio))
        mean, dev = (5 * self.a + 6 * self.b) / unit, sqrt(5 * self.a**2 + 6 * self.b**2) / unit
        x, keep = np.arange(int((mean + EDGES[-1] * dev) / STEP) + 2) * STEP, w > 1e-45
        below, above = (sum(c * fun(11 + i, x) for i, c in zip(j[keep], w[keep])) for fun in (special.gammainc, special.gammaincc))
        assert w[~keep].sum() < 1e-42 and w[-1] < 1e-300 and self.a < self.b and abs(below + above - 1).max() < 1e-12
        return unit, mean, dev, x, np.where(below[1:] < 0.5, below[1:] - below[:-1], above[:-1] - above[1:]), above

    def rate(self):
        unit, mean, dev, x, mass, above = self.cells()
        amp = self.values(x * unit)
        v, total, low, self.main = amp**2 / unit, 0.0, 0, None
        for u in EDGES:
            high = int((mean + u * dev) / STEP) // 8 * 8
            q = (self.level - 89.52 * self.e * amp[high]) / unit * (1 - 1e-9)
            def ends(y, stride):
                y = np.clip(y, *SEARCH)
                c, d, w = mean * y[0], dev * exp(y[1]), v[:high + 1:stride]
                phi = 49 * w + FILTER / 2 * ((w - c)**2 / d + d)
                return np.maximum(phi[1:], phi[:-1]), exp(y[2]) / 1000
            rough = np.log(np.maximum(mass[:high].reshape(-1, 8).sum(axis=1), 1e-300))
            def guess(y):
                phi, t = ends(y, 8)
                w = rough + t * (phi - q)
                z = special.logsumexp(w)
                share = np.exp(w - z)
                out = 128 * z if low == 0 else 127 * z + special.logsumexp(w[low // 8:])
                return out - log(1 + 256 * pi * t * t * (share @ phi**2 - (share @ phi)**2)) / 2
            y = np.round(optimize.minimize(guess, [1.12, 0.3, 0.4], method="Nelder-Mead", options=dict(xatol=2e-3, fatol=2e-3)).x, 2)
            phi, t = ends(y, 1)
            assert 0 < phi.min() and phi.max() / GRID < 2**40
            place = np.ceil(phi / GRID * (1 + 1e-12) + 1e-9).astype(np.int64)
            w = np.log(np.maximum(mass[:high], 1e-300)) + t * (place * GRID - q)
            def side(start):
                z = special.logsumexp(w[start:])
                return transform.rfft(np.bincount(place[start:] % SIZE, np.exp(w[start:] - z), SIZE)), z
            (all_, z), (top, zt) = side(0), side(low)
            joint, weight = (all_**128, 128 * z) if low == 0 else (all_**127 * top, 127 * z + zt + log(128))
            first = floor(128 * q / GRID) + 1
            decay = np.exp(-t * ((first + np.arange(SIZE)) * GRID - 128 * q))
            part = np.roll(transform.irfft(joint, SIZE), -(first % SIZE)) @ decay + 1e-12 * decay.sum()
            plain = 128 * mass[low:high].sum() if low else 1.0
            total += min(exp(weight) * min(1.0, part), plain)
            if u == EDGES[2]:
                self.main, self.shell = (x[:high] * unit, mass[:high], np.exp(w - z), total), (place, w, low, first, decay)
            low = high
        self.masses = x, mass
        self.beyond = 128 * above[low]
        return (total + self.beyond + 128e-42) * (1 + 1e-6)

    def pairs(self):
        """For two parties i, j: (is i in the set of j, is j in the set of i, others in both) -> the larger correlation, the count."""
        n, t, keep, b, out = self.n, self.t, left(self.n, self.t), [Fraction(x, 2**20) for x in self.beta], {}
        for i_in, j_in, both in product((0, 1), (0, 1), range(n - 1)):
            c = (both, t - 1 - j_in - both, t - 1 - i_in - both, n - 2 * t + i_in + j_in + both)
            if min(c) >= 0:
                ways = lambda size: [(x, y, z, choose(c[0], x) * choose(c[1], y) * choose(c[2], z) * choose(c[3], size - x - y - z))
                                     for x, y, z in product(range(size + 1), repeat=3)]
                on_pieces = sum(m * keep[1 + j_in + x + y] * keep[1 + i_in + x + z] for x, y, z, m in ways(self.g - 2) if m)
                on_noises = sum(m * b[j_in + x + y] * b[i_in + x + z] for x, y, z, m in ways(self.s - 2) if m)
                r = max(abs(on_pieces * x + on_noises * y) / w for x, y, w in zip(self.piece, self.noise, self.var))
                out[i_in, j_in, both] = float(r) * (1 + 1e-12), factorial(n - 2) // np.prod([factorial(x) for x in c], dtype=object)
        assert sum(w for _, w in out.values()) == self.sets**2
        return out

    def triples(self, pairs, p):
        o, t, total, count = self.n - 3, self.t, 0.0, 0
        for m01, m02, m10, m12, m20, m21 in product((0, 1), repeat=6):  # mij: party j lies in the set of party i
            s0, s1, s2 = t - 1 - m01 - m02, t - 1 - m10 - m12, t - 1 - m20 - m21
            for a in range(min(s0, s1, s2) + 1):  # others in all three sets, then in two of them
                for b01, b02 in ((x, y) for x in range(min(s0, s1) - a + 1) for y in range(min(s0 - x, s2) - a + 1)):
                    for b12 in range(max(0, s0 + s1 + s2 - o - 2 * a - b01 - b02), min(s1 - b01, s2 - b02) - a + 1):
                        c = (a, b01, b02, b12, s0 - a - b01 - b02, s1 - a - b01 - b12, s2 - a - b02 - b12)
                        w = factorial(o) // np.prod([factorial(x) for x in (*c, o - sum(c))], dtype=object)
                        r01, r02, r12 = pairs[m10, m01, a + b01 + m02 * m12][0], pairs[m20, m02, a + b02 + m01 * m21][0], pairs[m21, m12, a + b12 + m10 * m20][0]
                        total, count = total + w * p**(1 / (1 + r01 + r02) + 1 / (1 + r01 + r12) + 1 / (1 + r02 + r12)), count + w
        assert count == self.sets**3
        return total

    def weights(self, i, active):
        """The weights of one rest on all pieces and noises, listed one by one."""
        keep = left(self.n, self.t)
        return (np.array([float(keep[len(active & set(u))]) if i in u else 0 for u in combinations(range(self.n), self.g)]),
                np.array([-self.beta[len(active & set(u)) - 1] / 2**20 if i in u else 0 for u in combinations(range(self.n), self.s)]))


def exact(r, at):
    """The masses of the listed cells, from the tail of Y5 + Y6 / rho by partial fractions."""
    mp.prec = 330
    rho = mpf(r.a) / mpf(r.b)
    one = [rho**6 * mp.binomial(5 + i, i) / ((rho - 1)**6 * (1 - rho)**i) for i in range(5)]  # of (1 + s)^-(5 - i)
    two = [mp.binomial(4 + i, i) * (-rho)**i / (1 - rho)**(5 + i) for i in range(6)]  # of (rho / (rho + s))^(6 - i)
    assert abs(sum(one) + sum(two) - 1) < mpf(10)**-50
    erlang = lambda k, x: mp.exp(-x) * sum(x**m / mp.factorial(m) for m in range(k))
    tail = lambda x: sum(c * erlang(5 - i, x) for i, c in enumerate(one)) + sum(c * erlang(6 - i, rho * x) for i, c in enumerate(two))
    return [tail(mpf(r.masses[0][i])) - tail(mpf(r.masses[0][i + 1])) for i in at]


def shell(r, kind):
    """The distribution Q of the third shell, by transforms in the given precision."""
    place, w, low, first, _ = r.shell
    side = lambda s: transform.rfft(np.bincount(place[s:] % SIZE, np.exp(w[s:] - special.logsumexp(w[s:])), SIZE).astype(kind))
    return np.roll(transform.irfft(side(0)**127 * side(low), SIZE), -(first % SIZE))


def program(r, rng, margin):
    """Shape on an integer rest that is scaled to just under the level of Lemma 1, or under the bare test with no margin."""
    y = rng.standard_normal((11, 256)) * np.repeat(np.sqrt([float(x) / 2**20 for x in r.var]), [5, 6])[:, None]
    x = SCALE**2 * energy(y[None], r.row)[0]
    gap = lambda c: r.height(c * c * x) - r.level if margin else statistic(np.maximum(c * c * x, (SCALE / 1024)**2)) - r.bt**2
    scaled = np.rint(optimize.brentq(gap, 0.5, 2) * (1 - 1e-6) * y * r.d).astype(np.int64).astype(object)
    return fixed.shape(scaled, r.d, (Fraction(r.v1), Fraction(r.v2)), r.bt) is not None


if __name__ == "__main__":
    rows, rng = [Row(k) for k in range(10)], np.random.default_rng(1)
    assert (0.5 + 2**-100) / tan(pi / 512) + 1 + 2**-31 < SHIFT + 1 and sqrt(255) / 2 + 1e-6 < ROUNDING and BALL < 2**-16
    print("1. row | parties joined | beta* | lambda | level over Bt^2 | least later variance | factor of Lemma 2, less 1 | log2 of the range test")
    for r in rows:
        print(f"   {name(r.row)} | {r.k} | {r.star:,} | {ceil(100 * r.e) / 100} | {floor(1e4 * r.level / r.bt**2) / 1e4} | {int(r.later):,} | {up(r.smooth - 1)} | {ceil(log2(max(r.range, 2.0**-1000)))}")
        assert r.smooth < 1 + 2**-14 and r.range < 2**-98 and (r.bt / 7 + r.e)**2 / r.gain < 2**-10 and 11.32 * (r.bt / 7 + r.e) < 2**20
    print("2. row | p | of it beyond the last shell | p times the count of rests")
    for r in rows:
        r.p = float(up(r.rate(), 2))
        print(f"   {name(r.row)} | {r.p:.2e} | {up(r.beyond, 0)} | {up(r.p * r.n * r.sets, 2)}", flush=True)
    print("3. row | correlations | p1; p2; p3 | a key fails | eta; bits | eta from p1 alone; from p1 and p2")
    for r in rows:
        r.pair = r.pairs()
        lift = lambda k: (1 + 2**-14) / (1 - 2**-16)**k
        p1, p2 = lift(1) * r.sets * r.p, lift(2) * sum(w * r.p**(2 / (1 + c)) for c, w in r.pair.values())
        p2 = min(p1, p2)
        p3 = min(p2, lift(3) * r.triples(r.pair, r.p)) if r.k == 3 else 0
        price, fail = r.vectors * (2816 * 2**-92.43 + 2**-118.1), r.vectors * 2**-120.9
        assert price <= 2**-60
        real = lambda x, most: most * fail + exp(price) * most**(1 / ORDER) * (x + most * r.range)**(1 - 1 / ORDER)
        rest = r.every - 1 - r.n - comb(r.n, 2)
        eta = [(1 + 2**-184) * (1 + real(r.n * p1 + comb(r.n, 2) * x + rest * y, r.every)) for x, y in ((p2, p3), (p1, p1), (p2, p2))]
        cs = [c for c, _ in r.pair.values()]
        print(f"   {name(r.row)} | {min(cs):.3f} to {ceil(1e3 * max(cs)) / 1e3} | {up(p1)}; {up(p2)}; {up(p3) if p3 else 'none'} | {ceil(1e4 * real(r.n * p1, 1)) / 100}% | "
              f"{ceil(1e3 * eta[0]) / 1e3}; {ceil(1e3 * log2(eta[0])) / 1e3} | {ceil(100 * eta[1]) / 100}; {ceil(1e3 * eta[2]) / 1e3}")
        assert eta[0] < 1.02 and real(r.n * p1, 1) < 0.011
    print("4. controls")
    for r in (rows[2], rows[4], rows[9]):
        held, bare = (sum(program(r, rng, margin) for _ in range(8)) for margin in (True, False))
        print(f"   Shape, {name(r.row)}: {held} of 8 rests pass at the level; control seen: {bare} of 8 with no margin")
        assert held == 8 and bare == 0
    for r in (rows[4], rows[9]):
        x, mass, tilted, bound = r.main
        at = np.searchsorted(np.cumsum(tilted), rng.random((40000, 128)) * (1 - 1e-12))
        draw = x[at] + rng.random(at.shape) * STEP * min(r.a, r.b)
        seen = (np.exp(np.log(mass[at] / tilted[at]).sum(axis=1)) * (r.height(draw) > r.level)).mean()
        print(f"   sample, {name(r.row)}: the event in the first three shells has {round(seen / bound, 1)} of their bound")
        assert 0.5 < seen / bound < 1
    worst = 0
    for r in rows:
        at = [i for i in range(0, len(r.masses[1]), 499) if r.masses[1][i] > 1e-60]
        worst = max(worst, max(abs(float(r.masses[1][i] / e - 1)) for i, e in zip(at, exact(r, at))))
    moved = abs(float(r.masses[1][at[9] + 1] / exact(r, at[9:10])[0] - 1))
    print(f"   masses of each 499th cell against the closed form: a share under 1e-9: {worst < 1e-9}; control seen, the next cell: {moved > 1e-4}")
    assert 128 * worst < 1e-7 and moved > 1e-4
    for r in (rows[4], rows[9]):
        long, double, single = (shell(r, kind) for kind in (np.longdouble, np.float64, np.float32))
        gap, coarse = (float(abs(x - long).max()) for x in (double, single))
        print(f"   third shell, {name(r.row)}: double against long double, under 1e-15 for each mass: {gap < 1e-15}; control seen, single precision over 1e-12: {coarse > 1e-12}")
        assert gap < 1e-15 and coarse > 1e-12 and np.finfo(np.longdouble).eps < 1e-18
    for r in rows[:6]:
        sets = [[set(a) for a in combinations(range(r.n), r.t) if i in a] for i in (0, 1)]
        for a, b in product(sets[0][::5], sets[1][::3]):
            (u, v), (w, z) = r.weights(0, a), r.weights(1, b)
            c = max(abs(u @ w * x + v @ z * y) / float(s) for x, y, s in zip(r.piece, r.noise, r.var))
            assert abs(c / r.pair[int(0 in b), int(1 in a), len(a & b - {0, 1})][0] - 1) < 1e-9
    print("   listed weights give the same correlations up to ten parties")
    w, b, z = rows[0].noise[1], rows[0].star / 2**20, np.arange(-60000, 60001)
    mass = np.exp(-z**2 / (2 * w)) / np.exp(-z**2 / (2 * w)).sum()
    ratio = lambda tau: max(mass @ stats.norm.pdf(u, b * z, tau) / stats.norm.pdf(u, 0, sqrt(b * b * w + tau * tau)) for u in np.linspace(0, 3 * b, 61))
    print(f"   one noise under Lemma 2: ratio less 1 under {up(theta(1 / (1 + 1 / w)))}: {ratio(b) - 1 < theta(1 / (1 + 1 / w)) + 1e-12}; control seen: {ratio(b / 4):.2f} at a quarter of tau")
    assert ratio(b / 4) > 1.5
    level, c = stats.norm.isf(rows[9].p), 0.2
    joint = integrate.quad(lambda g: stats.norm.pdf(g) * stats.norm.sf((level - sqrt(c) * g) / sqrt(1 - c))**3, 0, 20, epsabs=0, epsrel=1e-8, points=[6])[0]
    print(f"   three normal numbers at correlation {c}: {joint / rows[9].p**(3 / (1 + 2 * c)):.2f} of the bound; control seen: 2^{log2(joint / rows[9].p**3):.0f} times the independent value")
    assert rows[9].p**3 * 1000 < joint < rows[9].p**(3 / (1 + 2 * c))
