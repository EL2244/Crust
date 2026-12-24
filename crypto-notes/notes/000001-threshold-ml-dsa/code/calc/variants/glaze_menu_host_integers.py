#!/usr/bin/env python3
"""The draws and the test of a host as integer programs: the logarithm, E, ln M, the test on exact integers, rules and
verdicts, and the price of a nonce. Words are tested for their size, and values are compared with exact fractions or arithmetic at 400 bits.
Run: python3 glaze_menu_host_integers.py   (from code/calc/variants; needs numpy, scipy, mpmath and numba; about five minutes)
"""
import random

import mpmath as mp

from _glaze_menu_join_checks import *

mp.mp.prec = 400
LOW, failed, RHO, DELTA = int(mp.floor(mp.log(2) * 2 ** 126)), [], 320 << 44, 1 << 44
ROWS = {x[0]: (made(*x), x[5]) for x in LISTED if x[0] in (461, 462, 463, 471, 472)}


def say(holds, text):
    failed.extend([] if holds else [text])
    print("ok  " if holds else "FAIL", text, flush=True)


def word(x, bits=127):
    assert -2 ** bits <= x < 2 ** bits
    return x


def lg(x, steps=72):
    """log2 x for 1 <= x <= 2^64, cut down at 72 bits after the point."""
    j = x.bit_length() - 1
    m, out = x << 126 - j, j
    for _ in range(steps):
        m = word(m * m >> 126, 128)
        out, m = 2 * out + (m >> 127), m >> (m >> 127)
    return out << 72 - steps


def exponential(u, steps=72, more=2):
    return max((64 << 72) - lg(u + 1, steps) - more, 0) * LOW >> 134


def log_m(most):
    return ((lg(most) + 2 - lg(100)) * LOW >> 134) + 2


def ring(a, b):
    out = np.convolve(np.array(a, object), np.array(b, object))
    return [int(x) for x in out[:256] - np.append(out[256:], 0)]


adjoint = lambda a: [a[0]] + [-x for x in a[:0:-1]]
dot = lambda a, b: sum(x * y for x, y in zip(a, b))


class Host:
    """The public words of a row, and what a host forms from its scaled rest x. Parts: first, row 0, the other rows."""
    def __init__(h, r, cells, x, drop=80):
        h.r, h.x, h.sc, h.l, h.drop = r, x, r.scale, r.fmt.l, drop
        twice, cut = round(2 * r.share), 256 if cells else 256 + 4092 ** 2 // 12
        h.d = (r.signers - 1) * twice + 2
        h.n = [2 * (v * v - r.signers * c) + 256 * h.d for v, c in ((r.dev1, 256), (r.dev0, cut), (r.dev2, cut))]
        h.var = [Fraction(n, h.d) for n in h.n]
        assert [h.var[0], h.var[2], h.var[1]] == [v / Fraction(r.share) + 256 for v in r.variances]
        all_ = math.prod(h.n)
        h.w, h.c, h.six = [word(h.d * all_ // n) for n in h.n], word(2 * h.sc ** 2 * all_), word(6 * h.sc * all_)
        h.ln_m, h.part = log_m(round(100 * r.big)), [0] * h.l + [1] + [2] * (r.fmt.k - 1)
        h.xi = h.weigh(x, 2)[:128]
        h.xi[0] = h.weigh(x, 2, 1)[0]

    def sums(h, y):
        out = [[0] * 256 for _ in range(3)]
        for p, a, b in zip(h.part, h.x, y):
            out[p] = [word(s + t, 63) for s, t in zip(out[p], ring(adjoint(a), b))]
        return out

    def weighed(h, y, power):
        """The weighed sums before their rounding, in units of 2^-drop steps."""
        by = [(h.d << 20 + h.drop) // (h.sc ** power * n) for n in h.n]
        return [sum(word(a * f) for a, f in zip(col, by)) for col in zip(*h.sums(y))]

    def weigh(h, y, power, more=0):
        s = h.drop + more
        return [word(a + (1 << s - 1)) >> s for a in h.weighed(y, power)]

    def exact(h, y, power):
        return [sum(a / (h.sc ** power * v) for a, v in zip(col, h.var)) for col in zip(*h.sums(y))]

    def error(h, y, power, true):
        """The largest error of the weighed sums before their rounding, in steps."""
        return max(abs(Fraction(a, 2 ** h.drop) - b * 2 ** 20) for a, b in zip(h.weighed(y, power), true))

    def forms(h, y, c):
        s, t = [0] * 3, [0] * 3
        for p, a, b in zip(h.part, h.x, y):
            w = ring(c, a)
            s[p], t[p] = word(s[p] + dot(w, b)), word(t[p] + dot(w, w))
        return s, t

    def test(h, alpha, e, c, s, t, rho=RHO):
        """Both thresholds, the cut, Phi and the outcome."""
        u = word(sum(word(w * word(2 * h.sc * a + b), 255) for w, a, b in zip(h.w, s, t)) << 64, 255)
        passes = [word(word(e - h.ln_m + x) * h.c - u, 255) >= 0 for x in (0, 2 * rho)]
        cut, cc = abs(word(dot(h.w, s), 255)) > h.six, ring(c, adjoint(c))
        phi = word((min(e - h.ln_m + rho, 8 << 64) >> 44) - dot(c, alpha) - h.r.fmt.tau * h.xi[0] - dot(cc[1:128], h.xi[1:]), 40)
        yes, no = phi % P < 4 ** 12, P - 1 - phi % P < 4 ** 12
        return passes, cut, phi, "firm" if passes[0] and not cut and yes else "no" if not passes[1] and not cut and no else "soft"


def rest(r, rng, most=False):
    """A rest at the variance of the row, or one scaled up to the upper test of the key check."""
    l, root = r.fmt.l, np.exp(1j * np.pi * np.outer(2 * np.arange(256) + 1, np.arange(256)) / 256)
    x = rng.normal(size=(l + r.fmt.k, 256)) * sqrt(r.rest) * r.scale * np.repeat(r.rho, [l, r.fmt.k])[:, None] / 1000
    v = np.array([float(r.variances[0])] * l + [float(r.variances[2])] + [float(r.variances[1])] * (r.fmt.k - 1))[:, None]
    gamma = (abs(x @ root.T / r.scale) ** 2 / v).sum(0)
    x *= sqrt(r.big_b ** 2 / (1 + r.wide) / (r.fmt.tau * gamma.mean() + r.fmt.spread * gamma.std())) if most else 1
    return [[int(c) for c in p] for p in np.trunc(x)]


def challenge(r, rng):
    while True:
        c = np.zeros(256, int)
        c[rng.choice(256, r.fmt.tau, replace=False)] = rng.choice([-1, 1], r.fmt.tau)
        c = [int(a) for a in c]
        if 2 * sum(a * a for a in ring(c, adjoint(c))[1:128]) <= r.fmt.spread ** 2:
            return c


def nonce(h, rng, along=None, by=0):
    y = [[int(a) for a in np.rint(rng.normal(size=256) * sqrt(h.var[p]))] for p in h.part]
    return [[a + round(by * b) for a, b in zip(p, ring(along, q))] for p, q in zip(y, h.x)] if along else y


def passing(x, steps=72, more=2):
    """The count of words u whose E reaches x, which lies between two counts since E is within known bounds of a falling function."""
    low, high = -1, 2 ** 64
    while high - low > 1:
        mid = (low + high) // 2
        low, high = (mid, high) if exponential(mid, steps, more) >= x else (low, mid)
    near = [u for u in range(max(low - 40, 0), min(low + 41, 2 ** 64)) if exponential(u, steps, more) >= x]
    return max(low - 40, 0) + len(near)


if __name__ == "__main__":
    rnd, rng = random.Random(1), np.random.default_rng(1)
    xs = [1, 2, 3, 100, 2 ** 63, 2 ** 64 - 1, 2 ** 64] + [2 ** j + a for j in range(2, 64) for a in (-1, 0, 1)] + [rnd.randrange(1, 2 ** rnd.randrange(1, 65)) for _ in range(3000)]
    off = [mp.log(x, 2) * 2 ** 72 - lg(x) for x in xs]
    say(0 <= min(off) and max(off) < 1 + mp.mpf(2) ** -52, "1. lg lies under log2 by 0 to %.4f units of 2^-72, where the count of cuts allows 1 + 2^-52" % max(off))
    off = [-mp.log(mp.mpf(x) / 2 ** 64) * 2 ** 64 - exponential(x - 1) for x in xs]
    bound = 2 * mp.log(2) / 256 + 1 + mp.mpf(2) ** -56
    say(0 <= min(off) and max(off) < bound and exponential(2 ** 64 - 1) == 0, "E lies under -ln((u + 1) / 2^64) by 0 to %.4f units of 2^-64 (bound %.4f), and is not negative" % (max(off), bound))
    say(mp.log(bound + 1, 2) - 64 < -58, "so a threshold x > 0 is passed with chance from e^-x - 2^%.1f to e^-x, and each x <= 0 surely; the premise asks 2^-58" % (mp.ceil(10 * mp.log(bound + 1, 2)) / 10 - 64))
    ts = [1, 2, 2 ** 20, 2 ** 44, 2 ** 63, 44 << 64, 45 << 64] + [rnd.randrange(1, 2 ** rnd.randrange(40, 70)) for _ in range(150)]
    gaps = lambda **k: [mp.exp(-mp.mpf(t) / 2 ** 64) * 2 ** 64 - passing(t, **k) for t in ts]
    got, coarse, high = gaps(), gaps(steps=52, more=2 << 20), gaps(more=0)
    say(0 <= min(got) and max(got) < bound + 1, "counted on %d thresholds: the chance falls short by 2^%.2f at most" % (len(ts), mp.log(max(got), 2) - 64))
    say(max(coarse) > 64 and min(high) < 0, "controls: 52 squarings fall short by 2^%.1f; a logarithm that is not raised passes e^-x at %d of the thresholds" % (mp.log(max(coarse), 2) - 64, sum(a < 0 for a in high)))
    off = [log_m(m) - mp.log(mp.mpf(m) / 100) * 2 ** 64 for m in range(101, 817)]
    say(0 < min(off) and max(off) < 2.01, "2. lnM lies over ln M by %.3f to %.3f units of 2^-64, for M from 1.01 to 8.16" % (min(off), max(off)))
    print("3. row, rest | lnM | log2 sizes: C; largest w | log2 errors in steps before the rounding, where the count of sizes allows 2^-26.4 and 2^-25.4: alpha; Xi | thresholds exact; largest shift of Phi in steps; outcomes firm, soft, no; of these cut")
    half, allowed = Fraction(1, 2), (Fraction(3, 2 ** 28), Fraction(3, 2 ** 27))
    for n, most in [(n, m) for n in ROWS for m in (False, True)]:
        r, cells = ROWS[n]
        h = Host(r, cells, rest(r, rng, most))
        xi, right, moved, worst, seen = h.exact(h.x, 2), True, 0, 0, dict(firm=0, soft=0, no=0, cut=0)
        near, before = max(abs(a - b * 2 ** (20 - (k == 0))) for k, (a, b) in enumerate(zip(h.xi, xi))), [0, h.error(h.x, 2, xi)]
        for run in range(12):
            c = challenge(r, rng)
            y = nonce(h, rng, c, [0, 0, 40, -40, 1200, -1200][run % 6] / r.scale)
            alpha, true, (s, t) = h.weigh(y, 1), h.exact(y, 1), h.forms(y, c)
            worst, along = max(worst, *(abs(a - b * 2 ** 20) for a, b in zip(alpha, true))), dot(c, true)
            before[0] = max(before[0], h.error(y, 1, true))
            theta = -along - dot(ring(c, adjoint(c)), xi) / 2 - Fraction(h.ln_m, 2 ** 64)
            edge = math.ceil(-theta * 2 ** 64)
            for e in [x for x in (edge - 1, edge, edge - 2 * RHO - 1, edge - 2 * RHO, edge - RHO, 0, exponential(0), exponential(rnd.getrandbits(64))) if x >= 0]:
                passes, cut, phi, how = h.test(alpha, e, c, s, t)
                total = theta + Fraction(e, 2 ** 64)
                due = "soft" if abs(along) > 6 else "firm" if total >= 0 else "no" if total + Fraction(640, 2 ** 20) < 0 else "soft"
                right &= passes == [total >= 0, total + Fraction(640, 2 ** 20) >= 0] and cut == (abs(along) > 6) and how == due
                moved, seen[how] = max(moved, abs(phi - (total * 2 ** 20 + 320)) if e - h.ln_m + RHO < 8 << 64 else 0), seen[how] + 1
                seen["cut"] += cut
        close = all(a <= b and c <= half + b for a, b, c in zip(before, allowed, (worst, near)))
        say(right and close and moved < 280 and min(seen.values()) > 0, "%d, %s | %d | %.1f; %.1f | %.1f; %.1f | %s; %.0f; %d, %d, %d; %d" % (
            n, "at the bound" if most else "drawn", h.ln_m, log2(h.c), log2(max(h.w)), *map(log2, before), right, moved, *seen.values()))
    slack = 1 + 60 * (half + allowed[0]) + (60 + sqrt(127 * 1507)) * (half + allowed[1])
    say(slack < 320 and 8 + 6 + 320 * 2.0 ** -20 < 16 and 6 + 0.045 + 2.1 + 640 * 2.0 ** -20 < 16, "the roundings move Phi by %.1f steps at most, under the 320 of the band, and Phi keeps its range" % slack)
    r, cells = ROWS[461]
    h, misses = Host(r, cells, rest(r, rng)), 0
    for run in range(40):
        c = challenge(r, rng)
        y = nonce(h, rng)
        alpha, (s, t) = h.weigh(y, 1), h.forms(y, c)
        edge = math.ceil(Fraction(sum(w * (2 * h.sc * a + b) for w, a, b in zip(h.w, s, t)) << 64, h.c)) + h.ln_m
        misses += h.test(alpha, edge, c, s, t, 3 << 44)[3] != "firm"
    say(misses > 4, "control: at a band of 3 steps the verdict does not back %d of 40 passes at the edge" % misses)
    h = Host(r, cells, h.x, 30)
    y = nonce(h, rng)
    say(max(abs(a - b * 2 ** 20) for a, b in zip(h.weigh(y, 1), h.exact(y, 1))) > 1, "control: factors with 30 bits in place of 80 miss the nearest step")
    h = Host(r, cells, h.x, 56)
    before = h.error(y, 1, h.exact(y, 1)), h.error(h.x, 2, h.exact(h.x, 2))
    say(all(a > b for a, b in zip(before, allowed)), "control: factors with 56 bits err by 2^%.1f and 2^%.1f steps before the rounding, over both allowances" % tuple(map(log2, before)))
    terms = [log2(256 * 7) + 21 + 20, log2(256 * 7) + log2(60) + 21 + 20 + log2(2 * 2520), log2(868 * 0.3 / 7) + 100]
    say(terms[0] < 63 and terms[1] + 76 + 2 + 64 < 255 and terms[2] + 2 < 127, "term by term, on entries under 2^21 and 2^20: sums 2^%.0f; the compared numbers 2^%.0f; on a checked rest the weighed sums 2^%.0f" % (terms[0], terms[1] + 142, terms[2] + 2))
    print("4. row | log2 price of a draw at Sigma_h: all parts, first part; of n_0 at Sigma_0 / lambda^2: the same; of an attempt | cost over room at M and at the M of lnM | loss, bits")
    for n, (r, cells) in ROWS.items():
        x, (c1, c2), d = conditions(r, cells), r.sizes, checks.divergence
        own = [v / Fraction(r.share) for v in r.variances]
        price = lambda a: (c1 * d(own[0] + a) + (c2 - 256) * d(own[1] + a) + 256 * d(own[2] + a) + 2 * 2.0 ** -118.1, c1 * d(own[0] + a) + 2.0 ** -118.1)
        direct, printed, big = price(256), price(0), float(mp.exp(mp.mpf(log_m(round(100 * r.big))) / 2 ** 64))
        loss = x["loss"] + r.units * r.leaves * 1.001 * gridded.TRIES / x["rate"] * (direct[1] - c1 * d(own[0])) / LN2
        cost = [host.host_cost(r.nu, r.zeta, m) / r.room for m in (r.big, big)]
        say(direct[0] / (1 - 2.0 ** -12) <= 2.0 ** x["each"] and not x["fails"] and max(cost) <= 1 and loss < (0.5 if r.opt.mu <= MOST else 0.82) and own[1] + 256 <= 496 * 4 ** 10 and own[0] + 256 < 51430 ** 2,
            "%d | %.1f, %.1f; %.1f, %.1f; %.1f | %.4f, %.4f | %.3f" % (n, *map(log2, direct), *map(log2, printed), x["each"], *cost, loss))
    print("all bounds and controls hold" if not failed else "A BOUND OR A CONTROL FAILS")
    sys.exit(1 if failed else 0)
