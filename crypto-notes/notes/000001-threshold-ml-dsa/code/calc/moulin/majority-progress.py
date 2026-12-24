#!/usr/bin/env python3
"""Constants of proofs/moulin-majority-progress.md: a lower bound on the chance that an honest attempt signs.

Run: python3 majority-progress.py        (a few minutes)
Each printed figure is a bound in the direction that the proof needs. Counts on challenges are exact fractions. Sums over
frequencies are finite and exact but for rounding, which stays under 1e-9 of each figure, and SLACK covers it.
Table 1 stands here as constants. It and the figures of the theorem and the corollaries are tested at their printed values.
"""
from fractions import Fraction
from math import comb, e, exp, factorial, log, log2, pi, sin, sqrt

import numpy as np
from scipy.optimize import brentq, linprog, minimize_scalar
from scipy.sparse import coo_matrix
from scipy.special import ndtr

from _moulin import GAMMA1, GAMMA2, BETA, P, Q, SETS, VAR, VOID, dither_width, test_rate
from _mldsa import centre, decompose, expand_a
from _pick import Offsets, rd
from proof_bounds import dual_mean

N, OFFSETS, BIN, PERIOD, LEN = 1536, 8192, Q / 2**14, Q / 16, 2**21
SLACK = 1 + 1e-6
# Table 1: level, order, m, H, c, q0, q1, q2
TABLE = ((1385000, 62, 0.596, 0.473, 0.598, 0.141, 0.64, 0.85),
         (1410000, 66, 1.483, 2.652, 1.486, 0.168, 0.71, 0.85),
         (1435000, 70, 3.485, 13.448, 3.491, 0.204, 0.76, 0.75))
RHO, REACH, KNEE = 10.25, 6.3, 34000
CENTRE = (145200, 22700, 2420)
SMALL = tuple(x - 1 for x in CENTRE)
G, E = SETS["small"]["g"], dither_width("small")
S1, S2 = (sqrt(x * x + (1 - 1 / P) ** 2 * VAR / (4 * g * g)) for x, g in zip(E, G))
UNIT2 = 4096**2 / 3
checks = []


def check(name, ok, text):
    checks.append(bool(ok))
    print(("pass " if ok else "FAIL ") + name + ": " + text)


def falling(k):
    return Fraction(comb(256 - k, 49 - k), comb(256, 49))


def filter_share():
    """Mean and variance of the filter's sum on a uniform challenge, exactly, and Cantelli's bound on the share that passes."""
    quads, middles = [], {}
    for j in range(1, 128):
        x = np.arange(256)
        y, sign = (x + j) % 256, np.where(x + j < 256, 1, -1)
        a, b = np.triu_indices(256, 1)
        four = np.sort(np.stack([x[a], y[a], x[b], y[b]]), axis=0)
        both = 2 * sign[a] * sign[b]
        apart = (np.diff(four, axis=0) > 0).all(0)
        quads.append(np.stack([four[:, apart].T @ 256 ** np.arange(4), both[apart]]))
        for u, v, s in zip(a[~apart].tolist(), b[~apart].tolist(), both[~apart].tolist()):
            ends = {u, (u + j) % 256} ^ {v, (v + j) % 256}
            (middle,) = {u, (u + j) % 256} - ends
            at = middles.setdefault(tuple(sorted(ends)), {})
            at[middle] = at.get(middle, 0) + s
    keys, where = np.unique(np.concatenate([x[0] for x in quads]), return_inverse=True)
    sums = np.bincount(where, np.concatenate([x[1] for x in quads])).astype(np.int64)
    square = int((sums**2).sum()) * falling(4)
    for at in middles.values():
        own = sum(s * s for s in at.values())
        square += own * falling(3) + (sum(at.values()) ** 2 - own) * falling(4)
    mean = 1176 - 128 * falling(2)
    var = square + 128 * falling(2) + 128 * 127 * falling(4) - (128 * falling(2)) ** 2
    return mean, var, 1 - var / (var + (1251 - mean) ** 2)


def keys():
    """Shares of keys outside the three conditions on t0, with the bounds that the conditions give."""
    roots = [pow(1753, 2 * i + 1, Q) for i in range(256)]
    d = np.arange(-4, 5)
    most = max(np.unique((d[:, None, None, None] + d[:, None, None] * r + d[:, None] * (r * r % Q) + d * pow(r, 3, Q)) % Q,
                         return_counts=True)[1].max() for r in roots)
    ideal = 8 + 5 * log2(most / 9**4)
    lean = N * log2(1024 * 8192 / Q)
    t2 = np.arange(-4095, 4097).astype(float) ** 2 / 4096**2
    norm = lambda level: lean + minimize_scalar(lambda s: N * (log(np.exp(s * t2).mean()) - s * level / 3), bounds=(0, 5), method="bounded").fun / log(2)
    level = 1.185
    floor, cap, step, shift = 16, 3600, 4, sqrt(6) / (2 * sin(pi / 512)) / sqrt(256 * UNIT2)
    psi = lambda x: (e * x / 6) ** 6 * exp(-x)
    cost = lambda x: max(0.0, (sqrt(x + 1) + shift) ** 2 * ((sqrt(x + 1) + shift) ** 2 - floor))
    size, moves, x = cap // step + 1, [], floor - 1
    while cost(x) <= cap:
        moves.append((int(-(-cost(x) // step)), psi(x)))
        x += 1
    far, mass, over = psi(x) / (1 - (1 + 1 / x) ** 6 / e), np.eye(1, size)[0], 0.0
    for _ in range(128):
        new = mass.copy()
        over = over * (1 + sum(w for _, w in moves) + far) + far * mass.sum()
        for k, w in moves:
            new[k:] += w * mass[:size - k]
            over += w * mass[size - k:].sum()
        mass = new
    top = (floor + sqrt(floor * floor + 4 * cap)) / 2
    peak = min(6 * level, floor / 2)
    energy = (floor * peak - peak * peak + cap / 128) / 2
    return most, ideal, level, norm(level), lean + log2(over), energy, top


PLACES = np.arange(-512, 512)
SCORE = np.maximum(0, np.abs(PLACES) - 390) ** 2
CLASS = np.arange(123) ** 2
EDGE = (390.5 + np.arange(122)) * BIN + 0.5
SHARE = np.concatenate([[2 * EDGE[0]], np.full(120, 2 * BIN), [511.5 * BIN - EDGE[120] + BIN + 0.5, BIN - 1]]) / PERIOD
ALL = np.arange(LEN)


def tilt(s0, share, score):
    return brentq(lambda x: N * (share * score * np.exp(-x * score)).sum() / (share * np.exp(-x * score)).sum() - s0, 1e-7, 1e-3)


def kernel(eta, s0, j):
    """The sum over s from 0 to s0 of exp(eta (s - s0) + i t s) at t = 2 pi j / LEN, over LEN."""
    z = eta + 2j * pi * j / LEN
    return (1 - np.exp(-z * (s0 + 1))) / (1 - np.exp(-z)) * np.exp(2j * pi * (j * s0 % LEN) / LEN) / LEN


def spectrum(weights, score, eta):
    a = np.zeros(LEN)
    np.add.at(a, score, weights * np.exp(-eta * score))
    return np.fft.fft(a)


def low(s0, share, score):
    """Lower and upper bounds on the chance that N scores sum to at most s0, the tilt and the scale of tilted sums."""
    eta = tilt(s0, share, score)
    a = spectrum(share, score, eta)
    m = a[0].real
    scale = exp(eta * s0 + N * log(m))
    with np.errstate(under="ignore"):
        value = (kernel(eta, s0, ALL) * (a / m) ** N).sum().real
    wrap = exp(N * log(share.sum() / m) - eta * LEN)
    return (value / SLACK - wrap) * scale, value * SLACK * scale, eta, m, scale


def pair_norm(s0, order, reach=44):
    """A bound on the norm of the given order, over matrices, of the chance that two offsets both score at most s0."""
    share = np.full(1024, 1 / 1024)
    _, _, eta, m, scale = low(s0, share, SCORE)
    j = np.arange(-reach, reach + 1)
    terms = np.exp(-(eta + 2j * pi * j / LEN)[:, None] * SCORE)
    ahead, back = np.fft.fft(terms, axis=1), np.fft.fft(terms[:, -np.arange(1024) % 1024], axis=1)
    size, sign, inner = np.abs(kernel(eta, s0, j)), (-1.0) ** np.arange(1024), 0.0
    for x in range(len(j)):
        power = (np.abs(np.fft.ifft(back[x] * ahead, axis=1)) / 1024 / m**2) ** order
        inner += size[x] * (size * (power.mean(1) + np.abs((power * sign).mean(1))) ** (N / order)).sum()
    apart = np.minimum(np.arange(1024), 1024 - np.arange(1024)) >= 243
    near = (np.fft.ifft(back[reach] * ahead[reach]).real / 1024 / m**2) ** order
    far = ((np.abs(781 / 1024 - 1 + spectrum(share, SCORE, eta)) + m - 781 / 1024) / m**2) ** order
    mean = (near[~apart].sum() + apart.sum() * far) / 1024
    odd = np.abs((near * sign)[~apart].sum() + sign[apart].sum() * far) / 1024
    size = np.abs(kernel(eta, s0, ALL))
    outer = 2 * size.sum() * (size * (mean + odd) ** (N / order))[np.minimum(ALL, LEN - ALL) > reach].sum()
    return (inner + outer) * SLACK * scale**2


LONGEST = 49 * 4096 + CENTRE[1] + BIN
WIDTH, BORDER = sqrt(S2 * S2 - RHO * RHO), GAMMA2 - REACH * RHO - 1
bend = lambda x: np.where(x <= KNEE, x * x, KNEE * (2 * x - KNEE))
TOP = float(bend(LONGEST))


def crossing(v):
    """For each class, the mass of places in this class or a lower one that may need a hint beside the fixed part v."""
    tail = lambda x: x * ndtr(-x) - np.exp(-x * x / 2) / sqrt(2 * pi)
    lo = np.concatenate([-EDGE, [-512.5 * BIN + 0.5]])
    hi = np.concatenate([EDGE[:121], [511.5 * BIN - 0.5] * 2])
    v = v[:, None]
    up = tail((BORDER - v - lo) / WIDTH) - tail((BORDER - v - hi) / WIDTH)
    down = tail((BORDER + v + hi) / WIDTH) - tail((BORDER + v + lo) / WIDTH)
    return (WIDTH * (up + down) + np.concatenate([np.zeros(121), [1, 1]])) / PERIOD


def lines(mean, eta, step=250):
    """Masses alpha + beta x of hints in each class whose partial sums lie above crossing(v) at x = bend(|v|)."""
    v = np.arange(0, LONGEST + step, step)
    room = step**2 / 8 * (0.8 / WIDTH / PERIOD + 2e-10) + 1e-9
    need, x = np.maximum(crossing(v), crossing(-v)) + room, bend(v) / 1e10
    k, t = np.divmod(np.arange(need.size), 123)
    rows, cols, vals, rhs = [np.arange(need.size)] * 2, [t, 123 + t], [-np.ones(need.size), -x[k]], [-1e3 * need.ravel()]
    at, c, top = need.size, np.arange(1, 123), TOP / 1e10
    for first, sign in ((0, 1.0), (123, 1.0)):
        rows += [at + c - 1] * 2
        cols += [first + c - 1, first + c]
        vals += [np.full(122, sign), np.full(122, -sign)]
        rhs.append(np.zeros(122))
        at += 122
    c0 = np.arange(123)
    rows += [at + c0] * 2 + [at + c] * 2
    cols += [c0, 123 + c0, c - 1, 123 + c - 1]
    vals += [np.ones(123), np.full(123, top), -np.ones(122), np.full(122, -top)]
    rhs.append(1e3 * SHARE * (1 - 1e-6))
    w = np.exp(-eta * CLASS)
    w = w - np.append(w[1:], 0)
    done = linprog(np.concatenate([w, w * mean / 1e10]), A_ub=coo_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols)))).tocsr(),
                   b_ub=np.concatenate(rhs), bounds=(0, None), method="highs-ds")
    a, b = np.maximum.accumulate(done.x[:123]) / 1e3, np.maximum.accumulate(done.x[123:]) / 1e13
    alpha, beta = np.diff(a, prepend=0), np.diff(b, prepend=0)
    sound = (a + b * bend(v)[:, None] >= need - 1e-9).all() and (alpha + beta * TOP <= SHARE).all() and b[-1] < 1e-10
    return alpha, beta, sound


class Heavy:
    """Bounds on the chance of a score of at most s0 with 56 hints or more, with n0 places at x = 0, n1 at TOP and the others at x."""
    SHORT, WIDE, TURNS, LAST = 2**19, 8, 80, 106

    def __init__(self, s0, alpha, beta):
        _, self.cap, eta, m, self.scale = low(s0, SHARE, CLASS)
        every, k = np.arange(self.SHORT), np.arange(self.TURNS // 2 + 1)
        z = eta + 2j * pi * every / self.SHORT
        window = (1 - exp(-eta * self.SHORT)) / (1 - np.exp(-z)) * np.exp(2j * pi * (every * s0 % self.SHORT) / self.SHORT) / self.SHORT
        j = np.arange(-self.WIDE, self.WIDE + 1)
        terms = np.exp(-(eta + 2j * pi * j / self.SHORT)[:, None] * CLASS) / m
        turn = np.exp(-2j * pi * k / self.TURNS) - 1
        count = np.exp(2j * pi * np.outer(k, np.arange(56, self.LAST)) / self.TURNS).sum(1) / self.TURNS * np.where((k == 0) | (2 * k == self.TURNS), 1, 2)
        flat = terms[self.WIDE].real
        self.base = np.append(((terms @ SHARE)[:, None] + (terms @ alpha)[:, None] * turn).ravel(), flat @ (SHARE + alpha))
        self.rise = np.append(((terms @ beta)[:, None] * turn).ravel(), flat @ beta)
        self.weight = np.append((window[j][:, None] * count).ravel(), 2.0**-self.LAST)
        self.logs, self.zero, self.full = {}, np.log(self.base), np.log(self.base + TOP * self.rise)
        fft = lambda w: np.fft.fft(np.bincount(CLASS, w * np.exp(-eta * CLASS), self.SHORT))
        self.rest = (np.abs(fft(SHARE) - fft(alpha)) + np.abs(fft(alpha))) / m
        self.size = np.abs(window) * (np.minimum(every, self.SHORT - every) > self.WIDE) * np.abs(count).sum()
        self.below = exp(-eta * self.SHORT)

    def error(self, share):
        with np.errstate(under="ignore"):
            return ((self.size * ((1 - share) * self.rest + share) ** N).sum() + self.below) * self.scale

    def value(self, n0, n1, x):
        step = int(log(x) * 1000) + 1 if x > 1 else 0
        if exp(step / 1000) >= TOP:
            own = self.full
        else:
            own = self.logs.setdefault(step, None)
            if own is None:
                own = self.logs[step] = np.log(self.base + exp(step / 1000) * self.rise)
        return (self.weight * np.exp(n0 * self.zero + n1 * self.full + (N - n0 - n1) * own)).sum().real * self.scale * SLACK

    def under(self, curve, mean, last):
        """Whether each choice of x with the mean (1 + y) mean, y up to last, stays under the parabola curve(y)."""
        most = 1.2 * (1 + last) * mean / TOP
        error, boxes, seen = self.error(most), [(0, N - 1, 0, int(N * (1 + last) * mean / TOP), -1.0, last)], 0
        while boxes:
            a0, b0, a1, b1, lo, hi = boxes.pop()
            if a1 * TOP > N * (1 + hi) * mean or N * (1 + lo) * mean > (N - a0) * TOP or a0 + a1 >= N:
                continue
            b0, b1 = min(b0, N - 1 - a1), min(b1, N - a0, int(N * (1 + hi) * mean / TOP))
            bar = curve(min(max(curve.least, lo), hi))
            x = min(TOP, (N * (1 + hi) * mean - a1 * TOP) / (N - b0 - a1))
            if bar >= self.cap:
                continue
            if b1 * TOP + (N - a0 - b1) * x * exp(1e-3) <= N * TOP * most:
                seen += 1
                if self.value(a0, b1, x) + error <= bar:
                    continue
            gaps = ((b0 - a0) * x, (b1 - a1) * TOP, N * (hi - lo) * mean)
            if sum(gaps) < 1e-4 * N * mean:
                return False, seen
            if max(gaps) == gaps[0]:
                boxes += [(a0, (a0 + b0) // 2, a1, b1, lo, hi), ((a0 + b0) // 2 + 1, b0, a1, b1, lo, hi)]
            elif max(gaps) == gaps[1]:
                boxes += [(a0, b0, a1, (a1 + b1) // 2, lo, hi), (a0, b0, (a1 + b1) // 2 + 1, b1, lo, hi)]
            else:
                boxes += [(a0, b0, a1, b1, lo, (lo + hi) / 2), (a0, b0, a1, b1, (lo + hi) / 2, hi)]
        return True, seen


class Parabola:
    def __init__(self, q0, q1, q2):
        self.q, self.least = (q0, q1, q2), -q1 / (2 * q2)

    def __call__(self, y):
        return self.q[0] + self.q[1] * y + self.q[2] * y * y


def picked_low(p, mean, pairs):
    """The best bound a mean - b pairs on the mean of 1 - (1 - p)^min(n, 16), over lines a n - b n (n - 1) / 2 below it."""
    n = np.arange(1, 4000)
    b = np.geomspace(1e-3, 1, 600)[:, None]
    a = ((1 - (1 - p) ** np.minimum(n, 16)) / n + b * (n - 1) / 2).min(1)
    return (a * mean - b[:, 0] * pairs).max()


def control(s0, runs=400):
    """On one matrix: the identity for L, that a hint needs |L| >= gamma2, and the counts of low offsets and of low pairs."""
    rng, offsets, counts, sound = np.random.default_rng(7), Offsets(expand_a(bytes(32))), [], True
    for w in rng.integers(0, Q, (runs, N)):
        scores = offsets.scores(rd(w))
        counts.append(int((scores <= s0).sum()))
        k = int(scores.argmin())
        w1 = (offsets.moved(rd(w), k) + 512) % 2**14 // 1024
        parts, noise = (offsets.first[k % 512], offsets.second[k // 512]), np.rint(rng.normal(0, 25000, N)).astype(np.int64)
        seen = (w + sum(parts) + noise) % Q
        y = (w + BIN * sum(np.rint(x / BIN) for x in parts) + 512.5 * BIN) % PERIOD - 512.5 * BIN
        gap = centre(seen - 2 * GAMMA2 * w1, Q)
        sound &= np.abs(gap - y - sum(x - BIN * np.rint(x / BIN) for x in parts) - w1 / 16 - noise).max() < 1e-3
        sound &= (np.abs(gap[decompose(seen)[0] != w1]) >= GAMMA2).all() and scores[k] == SCORE[np.rint(y / BIN).astype(int) + 512].sum()
    counts = np.array(counts)
    return sound, counts.mean(), (counts * (counts - 1) / 2).mean()


if __name__ == "__main__":
    mean_c, var_c, least = filter_share()
    check("filter", least > Fraction(135, 1000), f"mean {float(mean_c):.2f}, variance {float(var_c):.1f}, share that passes at least {int(least * 10**4) / 10**4}")
    most, ideal, level, norm, energy_share, energy, top = keys()
    check("keys", most == 1 and ideal < -55 and norm < -43.4 and energy_share < -44.2 and energy < 45.7 and top < 68.6,
          f"shares 2^{ideal:.1f}, 2^{norm:.1f}, 2^{energy_share:.1f}; sum of squares {energy:.2f}, largest frequency {top:.2f}")
    smooth = dual_mean(S1, 16 * RHO)
    check("smoothing", smooth < -98 and 69678 < S1 < 69679 and 17278 < S2 < 17279, f"widths {S1:.1f}, {S2:.1f}; mean of the dual sum 2^{smooth:.1f}")
    share = 2.0**-199 + 2.0**-53 + 2.0**-55 + 2.0**-43.4 + 2.0**-44.2 + 3 * 2.0**-43
    check("share of matrices and keys", share < 2.0**-40.9, f"2^{log2(share):.2f}")
    spare = sqrt(0.004)
    wide = 2560 * exp(-(5000 / spare / E[0]) ** 2 / 2) + 3072 * exp(-(800 / spare / E[1]) ** 2 / 2)
    ratio = (130 / spare / E[1]) ** 2
    wide += exp(-768 * (ratio - 1 - log(ratio))) + 2.0**-88
    check("centre", 140000 + 65 + 5000 <= SMALL[0] and 12 * E[1] + 65 + 800 <= SMALL[1] and sqrt(1.5) * E[1] + 65 + 130 <= SMALL[2] and wide < 2e-7, f"missed with chance {wide:.2g}")
    long = 2560 * exp(-((GAMMA1 - BETA - 1 - CENTRE[0]) / S1) ** 2 / 2)
    gap = 3072 * exp(-(261118 - CENTRE[1] - 0.5) ** 2 / 2 / (S2 * S2 + 49 * 4096**2)) / 0.135
    blur = 2 * N * ndtr(-REACH)
    check("tails", long < 1e-3 and gap < 1e-6 and blur < 5e-7 and 512.5 * BIN + BIN + 1 + 261118 < 2 * GAMMA2 - 1, f"long {long:.2g}, gap {gap:.2g}, blur {blur:.2g}")
    fixed = N * (CENTRE[2] + BIN) ** 2
    mean = 49 * 1.185 * UNIT2 + fixed / N
    var = (4 * 256 * float(falling(2)) * 45.7 * (256 * UNIT2) ** 2 + 4 * 49 / 256 * 68.6 * 256 * UNIT2 * fixed) / (N * mean) ** 2
    check("squared length", mean < 3.334e8 and var < 0.017, f"mean {mean:.4g} a place, relative variance {var:.5f}")
    mean, var = 3.334e8, 0.017
    heavier = (1 + 1023 / Q) ** 40 * (1 + 2.0**-200)
    rest = comb(OFFSETS, 2) * (1 + 1023 / Q) ** N * 1.5**40 / factorial(40) * 2
    check("from uniform bins to true ones", heavier / 1.0049 + rest / TABLE[0][3] < 1, f"factor {heavier:.6f}, added {rest:.2g}")
    for s0, order, m, h, c, q0, q1, q2 in TABLE:
        lo = OFFSETS * low(s0, np.full(1024, 1 / 1024), SCORE)[0] * (1 - 1 / Q) ** N * (1 - 2.0**-200)
        pairs = comb(OFFSETS, 2) * pair_norm(s0, order) * ((1 + 1023 / Q) ** 3072 * 2.0**43) ** (1 / order) * 1.0049
        alpha, beta, sound = lines(mean, tilt(s0, SHARE, CLASS))
        heavy = Heavy(s0, alpha, beta)
        cap = OFFSETS * heavy.cap * (1 + 2.0**-40)
        curve = Parabola(q0 * heavy.cap, q1 * heavy.cap, q2 * heavy.cap)
        held, seen = heavy.under(curve, mean, (sqrt(q1 * q1 + 4 * q2 * (1 - q0)) - q1) / (2 * q2) + 1e-6)
        check(f"level {s0}", lo >= m and pairs <= h and cap <= c and sound and held and q1 * q1 < 4 * q0 * q2,
              f"offsets {int(lo * 1e4) / 1e4} >= {m}, pairs {np.ceil(pairs * 1e4) / 1e4} <= {h}, cap {np.ceil(cap * 1e4) / 1e4} <= {c}, under the parabola {q0}, {q1}, {q2}")
    sound, mean_low, pairs_low = control(TABLE[1][0])
    check("control on one matrix", sound and pairs_low < TABLE[1][3], f"low offsets {mean_low:.2f}, low pairs {pairs_low:.2f}")
    edges = np.arange(135, 1001) / 1000
    worth = [max(picked_low(a, m, h) - c * (b * q0 + q2 * var) for _, _, m, h, c, q0, q1, q2 in TABLE) for a, b in zip(edges, edges[1:])]
    check("picked, low and at most 55 hints", min(worth) >= 0.145,
          ", ".join(f"{int(worth[i - 135] * 1e3) / 1e3} at p = {i / 1000}" for i in (135, 200, 300, 500, 694, 999)))
    good = 0.145 - 1e-3 - 1e-6 - 5e-7 - 2e-7 - 2.0**-250
    rate = test_rate("small") * (1 - 1e-9)
    check("one attempt in the last game", good > 0.14 and rate > 0.5908, f"short with chance {int(good * 1e4) / 1e4}, accepted with chance {int(rate * 1e4) / 1e4}")
    lift = lambda x, n: 1.000001 * ((1 + 1e-6) ** n * x + 2**-19.6) ** (511 / 512) + 2.0**-199
    one = lift(1 - 0.5908 * 0.14, 1)
    block = lift((1 - (1 - 0.0041) * 0.5908 * 0.14) ** 4, 4)
    check("theorem", one <= 0.9175 and block <= 0.7096 and VOID <= 0.0041, f"an attempt misses with chance {one:.6f}, a block with chance {block:.6f}, void {VOID:.6f}")
    fresh = 4 * 16 * 2.0 ** (181 - 384)
    key = 2.0**-40.9 * (1 + 2.0**-183) + 2.0**-75 + 1.001 * 2.0 ** (64 - 190)
    check("terms of Corollary 2", 0.7096 * exp(2**-76.4) < 0.71 and exp(2 ** (64 - 76.4)) < 1.001 and fresh < 2.0**-190 and key < 2.0**-40.8,
          f"fresh answers 2^{log2(fresh):.0f} a block, key and answers 2^{log2(key):.2f}")
    five, forty = (0.71**40 + n * 2**-22.88 for n in (5, 40))
    check("forty blocks", five < 2.0**-19 and forty < 2.0**-17.2, f"in 5 batches of 32: 2^{log2(five):.2f}, in 40 batches of 4: 2^{log2(forty):.2f}")

    def lean(n, k, parties=1023):
        """The largest value of Lean's bound failure in the four forms, at the caps of Clean.Sizes."""
        moves = 2.0**24 * (parties + 1) ** 2 * (256 + n * n)
        factor = exp(2 ** (23 - 89.29) + 2 ** (64 - 76.4))
        inner = (0.918 + (moves + 1) / 2.0**368) ** (n - k) + (257 + n) * parties / 2.0**82 + 256 * (2.0**-40 + 2.0**-198 + moves / 2.0**241) + 2.0**-14
        return factor * inner + n / (k + 1) / 2**22.88 + n / 2**53 + 2.0**-13 + 6 * (2.0 ** (90 - 329) + 2.0 ** (90 - 169)) + 2.0 ** (23 - 144)

    check("Lean's network", one <= 0.918 and lean(128, 1) < 2**-12.2 and 2.0**-13 + 2.0**-14 < 2**-12.4,
          ", ".join(f"{n} batches: 2^{log2(lean(n, 1)):.2f}" for n in (64, 128, 192)))
    raise SystemExit(0 if all(checks) else 1)
