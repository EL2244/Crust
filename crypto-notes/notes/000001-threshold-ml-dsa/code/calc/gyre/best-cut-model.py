"""The best of several cuts: a second program for the pass rates, the gates with their rounds, and the costs.

Run: python3 best-cut-model.py [attempts]      (240,000 attempts, about five minutes on four cores)

It follows A.1 to A.7 of specs/gyre.md and FIPS 204. It shares no code with the toy best-cut.py,
and reads only its printed rates, to compare. The list of 11 products for a coefficient is that of the toy.
Part 1 runs gates on values in the clear and notes the round of each, by the
rules of A.2. Part 2 draws attempts on the second block. The vectors Ay and t and the challenge are uniform and the key is new each
time, so no signature is encoded, and UseHint is tested on each pass. Patterns come from a stream, under a new
constant for each of 48 jobs. Each term of (C2) is formed, and all rows share the draws of an attempt. Part 3 prices the rows, with
the first block from its formula.
"""
import hashlib
import itertools
import math
import re
import sys
from multiprocessing import Pool
from pathlib import Path

import numpy as np
from numba import njit

Q, N1, N2, BETA, TAU, OMEGA, GAMMA2, V0 = 8380417, 1280, 1536, 196, 49, 55, 261888, 261880
G, g, SLACK = 2**17, 2**13, 2**7
SIZES, JOBS = (1, 2, 4, 8, 32, 64, 128, 256), 48
SETTINGS = ((173, 101), (186, 129))
SLOT = 23 + 1 + 2  # bits, the scale and the masks of two products (A.3)
AHEAD = 80453 + 2 * 5635 + 2830 + 5660  # the tape of A.5 before the groups of masks


def check(name, ok, control):
    print("pass" if ok else "FAIL", name, "| control", "PASSED" if control else "failed, as it must")
    if not ok or control:
        sys.exit(1)


def patterns(m, constant, family):
    """The matrix of the rule, or rows of the Sylvester matrix of order 2,048 on the columns 1 to 1,536, under the shift."""
    stream, at = hashlib.shake_256(b"best cut" + bytes([m - 1, constant])).digest(4 * N2), 0
    columns = [0] * N2 if family == "rule" else list(range(1, N2 + 1))
    for i in range(N2 if family == "rule" and m > 1 else 0):
        while stream[at] % m == 0:
            at += 1
        columns[i], at = stream[at], at + 1
    shift = [stream[at + i // 8] >> i % 8 & 1 for i in range(N2)]
    parity = np.array([bin(x).count("1") & 1 for x in range(2048)], np.int8)
    return parity[np.arange(m)[:, None] & np.array(columns)] ^ np.array(shift, np.int8)


# ---- Part 1: gates ----
class Shared:
    """Values modulo q. made is the round of the last product in them, and told that of the last opened value that weighs or picks them."""
    products = 0

    def __init__(s, v, made=0, told=0):
        s.v, s.made, s.told = np.asarray(v, np.int64) % Q, made, told

    def __add__(s, o):
        o = o if isinstance(o, Shared) else Shared(o)
        return Shared(s.v + o.v, max(s.made, o.made), max(s.told, o.told))

    def times(s, k, told=0):
        return Shared(s.v * (np.asarray(k, np.int64) % Q), s.made, max(s.told, told))

    def __mul__(s, o):
        v = s.v * o.v
        Shared.products += v.size
        return Shared(v, max(s.made, s.told, o.made, o.told) + 1)

    def __getitem__(s, k): return Shared(s.v[k], s.made, s.told)
    def __sub__(s, o): return s + (o.times(-1) if isinstance(o, Shared) else -o)
    def __rsub__(s, o): return s.times(-1) + o
    def opens(s): return max(s.made, s.told + 1)  # a plain value opens with its last product, and after the values that weigh it
    __radd__ = __add__


def slot(n):
    """The bits of kept slots, which the tests of round 3 pick."""
    return [Shared(n >> i & 1, told=3) for i in range(23)]


def number(bits, low=0): return sum(b.times(2**(i - low)) for i, b in enumerate(bits) if i >= low)


def pair(b, i):
    """Tests of the digit 2 b[i + 1] + b[i] against public values. They are linear in 1, the two bits and their product."""
    both = b[i + 1] * b[i]
    def test(f, told):
        f0, f1, f2, f3 = (np.asarray(f(d), np.int64) for d in range(4))
        return Shared(1).times(f0, told) + b[i].times(f1 - f0, told) + b[i + 1].times(f2 - f0, told) + both.times(f3 - f2 - f1 + f0, told)
    return test


def fine_cut(b, d, told):
    """A.6: the cut on the bits 8 to 22."""
    th, p = (Q - d) >> 8, [pair(b, 2 * j + 9) for j in range(7)]
    gt, eq = ([p[j](lambda x: f(x, th >> 2 * j + 1 & 3), told) for j in range(7)] for f in (np.greater, np.equal))
    w = gt[0] + eq[0] * (b[8].times(th & 1, told) + (1 - (th & 1)))
    g4, e4, g6, e6 = eq[4] * gt[3], eq[4] * eq[3], eq[6] * gt[5], eq[6] * eq[5]
    w = gt[1] + eq[1] * w
    w = gt[2] + eq[2] * w
    w = gt[4] + g4 + e4 * w
    return gt[6] + g6 + e6 * w, th << 8


def public(d):
    th = (Q - d) // G
    return th, (th >= 1) & (th <= 61), ((Q - d) % G >= G // 2) * 1


def one_cut(b, d, told, eps):
    th, active, near = public(d)
    t, p = th + np.where(active, eps[0], near), [pair(b, i) for i in (17, 19, 21)]
    low = p[1](lambda x: x > (t >> 2 & 3), told) + p[1](lambda x: x == (t >> 2 & 3), told) * p[0](lambda x: x >= (t & 3), told)
    return p[2](lambda x: x > t >> 4, told) + p[2](lambda x: x == t >> 4, told) * low, np.minimum(G * t, Q)


def match(a, b, rng):
    """The bit of each match, on a tree over eight digits."""
    r = slot(rng.integers(0, Q, a.v.shape))
    omega, p = a - b - number(r), [pair(r, i) for i in range(7, 23, 2)]
    told, k0 = omega.opens(), -omega.v % Q
    k1 = (k0 + (Q - 1) // 2) % Q
    digit = lambda j: k0 >> 7 + 2 * j & 3
    nodes = [(p[j](lambda x: x >= digit(j) if j == 0 else x > digit(j), told), p[j](lambda x: x == digit(j), told)) for j in range(8)]
    while len(nodes) > 1:
        nodes = [(hi[0] + hi[1] * lo[0], hi[1] * lo[1] if j else None) for j, (lo, hi) in enumerate(zip(nodes[::2], nodes[1::2]))]
    top = p[7](lambda x: x > k1 >> 21, told) + p[7](lambda x: x == k1 >> 21, told) * (r[20].times(k1 >> 20 & 1, told) + (1 - (k1 >> 20 & 1)))
    return nodes[0][0] - top + (k1 < k0) * 1


def join(a, b): return Shared(np.concatenate([a.v, b.v], -1), max(a.made, b.made), max(a.told, b.told))


def scaled(vec, bit):
    """bit times a vector whose entries sum to 1. The last entry follows from the others."""
    if vec.v.shape[-1] == 1:
        return bit[:, None]
    head = vec[:, :-1] * bit[:, None]
    return join(head, bit[:, None] - Shared(head.v.sum(-1, keepdims=True), head.made))


def best_cut(b, d, told, eps, rng, carried=True, fault=False):
    """The whole rule. The vector of the winner goes on at each match, or it is formed from the top once all bits are ready."""
    th, active, near = public(d)
    p = [pair(b, i) for i in (17, 19, 21)]
    same = lambda h: p[2](lambda x: x == h >> 2, told) * p[1](lambda x: x == h & 3, told)
    h = th >> 2
    here, next_ = same(h), same(np.where(th & 3 == 0, h - 1, h + 1))
    over = p[2](lambda x: x > h >> 2, told) + p[2](lambda x: x == h >> 2, told) * p[1](lambda x: x > h & 3, told)
    cell = lambda t: (here.times(t >> 2 == h, told) + next_.times(t >> 2 != h, told)) * p[0](lambda x: x == t & 3, told)
    lo, mid, hi = cell(th - 1), cell(th), cell(th + 1)
    top = over + (here - mid).times(th & 3 < 2, told) - lo.times(th & 3 == 1, told) + hi.times(th & 3 == 2, told)
    delta = (number(b[:17], 4) * (mid.times(2) - lo - hi) + (hi - mid).times(0 if fault else g)).times(active, told)
    compared, scores = Shared.products, Shared(eps.astype(np.int64) @ delta.v, delta.made, delta.told)
    s, vec, bits = scores, Shared(np.ones((len(eps), 1))), []
    while len(s.v) > 1:
        bit = match(s[::2], s[1::2], rng)
        bits.append(bit)
        if carried:
            vec = join(vec[::2] - scaled(vec[::2], bit), scaled(vec[1::2], bit))
        s = s[::2] + bit * (s[1::2] - s[::2]) if len(s.v) > 2 else s[:1]
    for n, bit in enumerate([] if carried else bits[::-1]):
        upper = vec[0] * bit if n else bit
        lower = (vec[0] if n else Shared(1)) - upper
        vec = Shared(np.stack([lower.v, upper.v], -1).reshape(1, -1), upper.made, upper.told)
    matches = Shared.products - compared
    sigma = Shared(vec.v[0] @ eps, vec.made, vec.told).times(active, told) + near * (1 - active)
    return top + mid * (1 - sigma), np.minimum(G * (th + sigma.v), Q), matches, (scores.v + Q // 2) % Q - Q // 2, vec.v[0]


def rounding(form, m, rng, **how):
    """One attempt. Gives the tape, the round of E, the products of the cut for a coefficient, those of the matches, and whether all is right."""
    x, u, r, eps = rng.integers(0, Q, N2), rng.integers(0, 16, N2), rng.integers(0, Q, N2), patterns(m, 0, "rule")
    x[:96] = (rng.integers(-1, 2, 96) * rng.integers(0, 2**rng.integers(4, 19, 96))) % Q  # so that R lies near q - D, and low digits decide
    b, ub, Shared.products = slot(r), [Shared(u >> i & 1, told=1) for i in range(4)], 0
    opened = Shared(x, told=3) - number(b)
    d, told, matches, good = opened.v, opened.opens(), 0, True
    if form == "best":
        wrap, cut, matches, scores, vec = best_cut(b, d, told, eps, rng, **how)
        th, active, _ = public(d)
        tent = np.interp((r >> 4) - g * th, [-g, 0, g, 2 * g], [0, -g, g, 0]).astype(np.int64) * active
        true = eps @ tent
        good = (scores == true).all() and sorted(vec) == [0] * (m - 1) + [1] and true[vec.argmax()] <= true.min() + SLACK * round(math.log2(m))
    else:
        wrap, cut = fine_cut(b, d, told) if form == "fine" else one_cut(b, d, told, eps)
    each = (Shared.products - matches) // N2
    sign = b[0] - ub[0]
    for i, same in enumerate([1 - ub[i] - b[i] + (ub[i] * b[i]).times(2) for i in (1, 2, 3)], 1):
        sign = b[i] - ub[i] + same * sign
    square = sign * sign
    e = number(ub) - number(b[:4]) + wrap + (square + sign).times(8) + ((1 - square) * (1 - wrap)).times(16)
    good = good and (wrap.v == (r >= cut)).all() and (e.v == (u - r + (r >= cut) - 1) % 16 + 1).all()
    return AHEAD + SLOT * (m - 1) + Shared.products, e.made, each, matches, bool(good)


# ---- Part 2: the model ----
@njit
def below(s, n):
    """A uniform integer under n, from SplitMix64."""
    s[0] += np.uint64(0x9E3779B97F4A7C15)
    z = s[0]
    z = (z ^ (z >> np.uint64(30))) * np.uint64(0xBF58476D1CE4E5B9)
    z = (z ^ (z >> np.uint64(27))) * np.uint64(0x94D049BB133111EB)
    return np.int64((z ^ (z >> np.uint64(31))) % np.uint64(n))


@njit
def times_c(c, a, out):
    out[:] = 0
    for p in range(256):
        if c[p]:
            for base in range(0, N2, 256):
                for n in range(p):
                    out[base + n] -= c[p] * a[base + 256 + n - p]
                for n in range(p, 256):
                    out[base + n] += c[p] * a[base + n - p]


@njit
def slope(p):
    return 0 if p < -g or p >= 2 * g else 2 if 0 <= p < g else -1


@njit
def tent(p):
    return 0 if p < -g or p >= 2 * g else -(p + g) if p < 0 else 2 * p - g if p < g else 2 * g - p


@njit
def lines(p):
    """The present slope of Delta at p, the step to the slope beyond a kink within beta, and the height of that second line over the first at p."""
    kink = (p + g // 2) // g * g
    turn = slope(kink - 1 if p >= kink else kink) - slope(p) if abs(p - kink) < BETA else 0
    return slope(p), turn, turn * (p - kink)


@njit
def adjoint(c, at, out):
    """c* times the monomial X^at."""
    out[:] = 0
    for n in range(256):
        if c[n]:
            out[(at - n) % 256] = c[n] if at >= n else -c[n]


@njit
def add(into, column, factor):
    factor = np.int32(factor)
    for i in range(256):
        into[i] += factor * column[i]


@njit
def bound(eps, j, k, gap, zone, nz, now, turn, rise, column, acc, bent, on, narrow):
    """B_k, or -1 for a twin. The zone lists the active places within beta of the support of Delta, with their lines."""
    acc[:] = 0
    twin, n = True, 0
    for z in range(nz):
        eta = eps[k, zone[z]] - eps[j, zone[z]]
        if eta:
            twin = False
            add(acc[zone[z] >> 8], column[z], eta * now[z])
            if eta * rise[z] > 0 or rise[z] == 0 and eta * turn[z] > 0:
                bent[n], on[n], n = z, 0, n + 1
    if twin:
        return -1.0
    if gap <= SLACK or n > 10:
        return 1.0
    total = 0.0
    for step in range(1, 2**n + 1):
        norm = 0
        for p in range(6):
            for i in range(256):
                norm += acc[p, i] * acc[p, i]
        if norm:
            total += math.exp(-3.0 * narrow * (gap - SLACK)**2 / (40.0 * norm))
        if step < 2**n:  # the next choice of lines differs at one kink
            t = 0
            while not step >> t & 1:
                t += 1
            z = bent[t]
            way = 1 - 2 * on[t]
            on[t] ^= 1
            eta = eps[k, zone[z]] - eps[j, zone[z]]
            add(acc[zone[z] >> 8], column[z], way * eta * turn[z])
            gap += way * eta * rise[z]
    return total


@njit
def attempts(seed, count, eps, start, size, sign, narrow, out):
    """Columns of out: 0 attempts; 1 passes of (C1) at 173, 2 wrong lifts among them; 3 close rivals and 4 the sum of bounds at eps0 = 1/4;
    then for each margin: passes of (C1), passes with (C2), those with at most 55 hints, hints, and wrong lifts or hints that fail.
    For the controls, sign = -1 turns the public Delta, and narrow multiplies the exponent of (C2). near_cut lists the places at which
    the cut matters, with the depth of a in the window of either cut and whether X = a + 16 c s2 for each pair of cuts (right).
    held lists the places of the true Delta with its values (secret), and seen holds the public values on the zone."""
    s = np.array([seed], np.uint64)
    c, s2, t0, v, ct0 = np.zeros(256, np.int64), np.zeros(N2, np.int64), np.zeros(N2, np.int64), np.zeros(N2, np.int64), np.zeros(N2, np.int64)
    near_cut, depth, right = np.zeros(N2, np.int64), np.zeros((N2, 2), np.int64), np.zeros((N2, 2, 2), np.bool_)
    hint, valid = np.zeros((N2, 2), np.int64), np.zeros((N2, 2), np.bool_)
    held, secret, zone, seen = np.zeros(N2, np.int64), np.zeros(N2, np.int64), np.zeros(N2, np.int64), np.zeros(N2, np.int64)
    now, turn, rise = np.zeros(N2, np.int32), np.zeros(N2, np.int32), np.zeros(N2, np.int64)
    column, acc, bent, on = np.zeros((N2, 256), np.int32), np.zeros((6, 256), np.int32), np.zeros(N2, np.int64), np.zeros(N2, np.int64)
    score, true, alive = np.zeros(256, np.int64), np.zeros(256, np.int64), np.zeros(256, np.int64)
    x_, a_ = np.zeros(2, np.int64), np.zeros(2, np.int64)
    for _ in range(count):
        c[:] = 0
        for i in range(256 - TAU, 256):
            p = below(s, i + 1)
            c[i] = c[p]
            c[p] = 1 - 2 * below(s, 2)
        for i in range(N2):
            s2[i] = below(s, 9) - 4
            t0[i] = (below(s, Q) + 4095) % 8192 - 4095
        times_c(c, s2, v)
        times_c(c, t0, ct0)
        nc, nh, nz, hints, fine = 0, 0, 0, 0, True
        for i in range(N2):
            w, u, r = below(s, Q), below(s, 16), below(s, Q)
            x = (16 * (w + below(s, 18) - 9 + V0) + u) % Q
            d = (x - r) % Q
            th, e = (Q - d) // G, r // G
            active, near = 1 <= th <= 61, int((Q - d) % G >= G // 2)
            lo, mid, hi, top = int(e == th - 1), int(e == th), int(e == th + 1), int(e > th)
            delta = (r % G // 16) * (2 * mid - lo - hi) + g * (hi - mid)
            if active and delta != 0:
                held[nh], secret[nh], nh = i, delta, nh + 1
            psi, centre = (x - 16 * v[i]) % Q, G * th + G // 2
            p = (centre - Q // 2 + (psi - d - centre + Q // 2) % Q) // 16 - g * th
            if active and -g - BETA <= p <= 2 * g + BETA:
                zone[nz], seen[nz] = i, sign * tent(p)
                now[nz], turn[nz], rise[nz] = lines(p)
                adjoint(c, i % 256, column[nz])
                nz += 1
            shown = (w - v[i] + ct0[i]) % Q  # A z - c t1 2^d, and its parts by Decompose
            low = (shown + GAMMA2 - 1) % (2 * GAMMA2) - GAMMA2 + 1
            high = 0 if shown - low == Q - 1 else (shown - low) // (2 * GAMMA2)
            low -= int(shown - low == Q - 1)
            for b in range(2):
                sigma = b if active else near
                o = d + min(G * (th + sigma), Q) - Q
                x_[b], a_[b] = d + r - Q * (top + mid * (1 - sigma)), o + (psi - o) % Q
                depth[nc, b] = min(a_[b] - o, o + Q - 1 - a_[b])
                w1 = (u - x_[b]) % 16
                hint[nc, b] = int(high != w1)
                valid[nc, b] = high == w1 or (high + (1 if low > 0 else 15)) % 16 == w1
            for b in range(4):
                right[nc, b >> 1, b & 1] = x_[b >> 1] == a_[b & 1] + 16 * v[i]
            if right[nc].all() and min(depth[nc, 0], depth[nc, 1]) >= 16 * BETA:
                hints, fine = hints + hint[nc, 0], fine and valid[nc, 0]
            else:
                near_cut[nc], nc = i, nc + 1
        for row in range(len(start)):
            m, f = size[row], start[row]
            out[row, 0] += 1
            j = 0
            for k in range(m):
                score[k] = 0
                for z in range(nz):
                    score[k] += eps[f + k, zone[z]] * seen[z]
                if score[k] < score[j]:
                    j = k
            least = Q
            for n in range(nc):
                least = min(least, depth[n, eps[f + j, near_cut[n]]])
            if least < 16 * SETTINGS[0][0]:
                continue
            for k in range(m):
                true[k], alive[k] = 0, k
                for n in range(nh):
                    true[k] += eps[f + k, held[n]] * secret[n]
            left = m
            while left > 1:
                left //= 2
                for k in range(left):
                    a, b, r = alive[2 * k], alive[2 * k + 1], below(s, Q)
                    k0 = -(true[a] - true[b] - r) % Q
                    k1 = (k0 + (Q - 1) // 2) % Q
                    alive[k] = b if int(r >> 7 >= k0 >> 7) - int(r >> 20 >= k1 >> 20) + int(k1 < k0) else a
            wrong, count_h, good = False, hints, fine
            for n in range(nc):
                won = eps[f + alive[0], near_cut[n]]
                wrong = wrong or not right[n, won, eps[f + j, near_cut[n]]]
                count_h, good = count_h + hint[n, won], good and valid[n, won]
            total, close = 0.0, False
            for k in range(m):
                if abs(score[k]) >= 2**19 and m > 1:
                    total = 1.0
                if k != j and total <= 0.25:
                    term = bound(eps, f + j, f + k, score[k] - score[j], zone, nz, now, turn, rise, column, acc, bent, on, narrow)
                    total, close = total + max(term, 0.0), close or term >= 0 and true[k] - true[j] <= SLACK
            out[row, 1] += 1
            out[row, 2] += wrong
            if total <= 0.25:
                out[row, 3] += close
                out[row, 4] += total
            for n in range(2):
                if least >= 16 * SETTINGS[n][0]:
                    out[row, 5 + 5 * n] += 1
                    if total <= 2.0**-SETTINGS[n][1]:
                        out[row, 6 + 5 * n] += 1
                        out[row, 7 + 5 * n] += count_h <= OMEGA
                        out[row, 8 + 5 * n] += count_h
                        out[row, 9 + 5 * n] += wrong or not good


def job(arg):
    constant, count, rows, sign, narrow = arg
    eps, size = np.concatenate([patterns(m, constant, family) for family, m in rows]), np.array([m for _, m in rows])
    out = np.zeros((len(rows), 15))
    attempts(constant + 1, count, eps, np.cumsum(size) - size, size, sign, narrow, out)
    return out


def bounds_agree(rng, cyclic=False, one_line=False):
    """bound() beside a direct count, on zones whose places crowd round the kinks. The lines are read off the values of Delta at the ends."""
    room = lambda *shape: np.zeros(shape, np.int64)
    for _ in range(300):
        c, zone, eps = room(256), np.sort(rng.choice(N2, 40, replace=False)), rng.integers(0, 2, (2, N2)).astype(np.int8)
        c[rng.choice(256, TAU, replace=False)] = rng.choice([-1, 1], TAU)
        p = rng.integers(-g - BETA, 2 * g + BETA + 1, 40)
        p[:12] = g * rng.integers(-1, 3, 12) + rng.choice([-BETA, -BETA + 1, -40, -1, 0, 1, 40, BETA - 1, BETA], 12)
        gap, column, choices = int(rng.integers(0, 4000)), np.zeros((40, 256), np.int32), []
        for z, at in enumerate(zone):
            adjoint(c, at % 256, column[z])
            f = (int(eps[1, at]) - int(eps[0, at])) * np.interp(p[z] + np.arange(-BETA, BETA + 2), [-g, 0, g, 2 * g], [0, -g, g, 0])
            left, right = f[1] - f[0], f[2 * BETA] - f[2 * BETA - 1]
            both = {(f[0] + BETA * left - f[BETA], left), (f[2 * BETA] - BETA * right - f[BETA], right)}
            choices.append(sorted(both)[:2 - one_line] if left > right else [(0, f[BETA + 1] - f[BETA] if left < right else left)])
        star, total = np.concatenate([c[:1], -c[:0:-1]]), 0.0  # c(1/X)
        for pick in itertools.product(*choices):
            gamma = np.zeros(N2)
            gamma[zone] = [s for _, s in pick]
            full = [np.append(np.convolve(star, block), 0) for block in gamma.reshape(6, 256)]
            norm = sum(((x[:256] + (1 if cyclic else -1) * x[256:])**2).sum() for x in full)
            total += math.exp(-3 * max(gap + sum(h for h, _ in pick) - SLACK, 0)**2 / (40 * norm))
        now, turn, rise = np.array([lines(x) for x in p]).T.copy()
        got = bound(eps, 0, 1, gap, zone, 40, now.astype(np.int32), turn.astype(np.int32), rise, column, np.zeros((6, 256), np.int32), room(N2), room(N2), 1.0)
        if not (got == 1 if gap <= SLACK else abs(got - total) <= 1e-9 * total):
            return False
    return True


if __name__ == "__main__":
    count = (int(sys.argv[1]) if len(sys.argv) > 1 else 240000) // JOBS
    rng = np.random.default_rng(1)
    print("1. Gates: values of the tape, round in which the rounding ends, products of the cut for a coefficient, products of all matches")
    runs = lambda form, m, n=12, **how: [rounding(form, m, rng, **how) for _ in range(n)]
    gates = {("A.6", 1): runs("fine", 1), ("carried", 1): runs("one", 1)}
    gates |= {(how, m): runs("best", m, carried=how == "carried") for how in ("carried", "from the top") for m in SIZES[1:]}
    for (how, m), r in gates.items():
        print(f"   {'one cut' if (how, m) == ('carried', 1) else how if m == 1 else f'M {m}, vector {how}'}: {r[0][0]:,}, {r[0][1]}, {r[0][2]}, {r[0][3]:,}")
    check("the gates give Delta, a winner within 2^7 a level of the least score, wrap and E", all(x[4] for r in gates.values() for x in r), any(x[4] for x in runs("best", 32, fault=True)))
    check("A.6 returns 137,077 values, round 10 and 16 products", gates["A.6", 1][0][:3] == (137077, 10, 16), gates["carried", 1][0][:3] == (137077, 10, 16))
    level = lambda m: round(math.log2(m))
    form = lambda how, f: all(SLOT * (m - 1) + gates[how, m][0][3] == f(m) for m in SIZES[1:])
    carried = lambda m: 46 * (m - 1) + m - 2 + m * level(m) - 2 * m + 2
    check("a match takes 46 values, one more for the score below the last level, and 2^l - 2 more for the vector at level l", form("carried", carried), form("from the top", carried))
    check("formed from the top, all matches take 48 (M - 1) - 2", form("from the top", lambda m: 48 * (m - 1) - 2), form("carried", lambda m: 48 * (m - 1) - 2))
    rounds = lambda how: all(gates[how, m][0][1] == 9 + 4 * level(m) - (m == 2) for m in SIZES[1:])
    check("with the vector carried the rounding ends in round 9 + 4 log2 M, or 12 at M = 2", rounds("carried"), rounds("from the top"))
    wide = np.concatenate([rng.integers(SLACK + 1, 3 * 10**6, 50000), np.full(5000, SLACK + 1), np.full(5000, 3 * 10**6 - 1)])
    sides = lambda x: all((match(Shared(sign * x), Shared(0 * x), rng).v == (sign > 0)).all() for sign in (1, -1))
    check("a match is right on differences between 2^7 and 3 10^6", sides(wide), sides(np.full(5000, 60)))
    check("the terms of (C2) meet a direct count", bounds_agree(rng), bounds_agree(rng, cyclic=True) or bounds_agree(rng, one_line=True))

    rows = [("rule", m) for m in SIZES] + [("rows", m) for m in SIZES[1:]]
    job((0, 1, rows[:1], 1, 1.0))  # compiles once, before the workers start
    with Pool(4) as pool:
        each = np.array(pool.map(job, [(n, count, rows, 1, 1.0) for n in range(JOBS)], 1))
        turned = sum(pool.map(job, [(n, count // 10, [("rule", 32)], -1, 1.0) for n in range(JOBS)], 1))[0]
        narrow = sum(pool.map(job, [(n, count, [("rule", 32)], 1, 4.0) for n in range(JOBS)], 1))[0]
    out = dict(zip(rows, each.sum(0)))
    error = lambda f: float(np.std(f(each.transpose(1, 2, 0)), ddof=1) / math.sqrt(JOBS))
    toy = {(int(m), int(b)): float(p) for m, b, p in re.findall(r"M (\d+) blocks 1 margin (\d+) eps \S+ real: second (\S+)", Path(__file__).with_name("best-cut.out").read_text())}
    print(f"\n2. The second block on {count * JOBS:,} attempts. The standard error of each rate is {0.5 / math.sqrt(count * JOBS):.4f}.")
    print("   At 173 | at 186: (C1) alone, with (C2), the toy, share that (C2) rejects, mean of hints, share over 55 | wrong lifts of (C1) alone at 173")
    near, spread = {}, []
    for n, (family, m) in enumerate(rows):
        o, cells = out[family, m], []
        for at, (margin, _) in zip((5, 10), SETTINGS):
            p, t = o[at + 1] / o[0], toy[m, margin]
            near[family, m, margin] = abs(p - t) < 3.5 * math.sqrt(t * (1 - t) * (1 / o[0] + 1 / 18000))
            spread.append(error(lambda x: x[n, at + 1] / x[n, 0]) / math.sqrt(p * (1 - p) / o[0]))
            cells.append(f"{o[at] / o[0]:.4f} {p:.4f} {f'{t:.3f}' if family == 'rule' else '-'} {1 - o[at + 1] / o[at]:.3f} {o[at + 3] / o[at + 1]:.1f} {1 - o[at + 2] / o[at + 1]:.4f}")
        print(f"   {'patterns of the rule' if family == 'rule' else 'rows of order 2,048'}, M {m}: {cells[0]} | {cells[1]} | {o[2]:,.0f} of {o[1]:,.0f}")
    second, first = (lambda b: (1 - 32 * b / Q)**N2), (lambda b: (1 - 16 * b / Q)**N1)
    one = lambda shift: all(abs(out["rule", 1][at + 1] / out["rule", 1][0] - second(b + shift)) < 0.0035 * math.sqrt(5000 / count) for at, (b, _) in zip((5, 10), SETTINGS))
    print(f"   the spread over the {JOBS} constants is {min(spread):.1f} to {max(spread):.1f} times that of sampling alone")
    print(f"   one cut by (1 - 32 beta'/q)^1536: {second(173):.4f} and {second(186):.4f}; first block by (1 - 16 beta'/q)^1280: {first(173):.4f} and {first(186):.4f}")
    check("one cut meets its formula", one(0), one(4 * math.sqrt(5000 / count)))
    check("no pass lifts wrongly, and hints restore w1 on each", sum(o[9] + o[14] for o in out.values()) == 0, out["rule", 32][2] == 0 or turned[9] == 0)
    print(f"   with the sign of the public Delta turned, M 32: {turned[2]:,.0f} wrong lifts in {turned[1]:,.0f} passes of (C1), and {turned[9]:,.0f} in {turned[6]:,.0f} with (C2)")
    print(f"   at eps0 = 1/4, M 32: a rival comes within 2^7 of j in {out['rule', 32][3]:,.0f} passes, under bounds that sum to {out['rule', 32][4]:,.0f};"
          f" with four times the exponent {narrow[3]:,.0f} and {narrow[4]:,.0f}")
    check("the bounds of (C2) cover these events at each M", all(o[3] <= o[4] for o in out.values()), narrow[3] <= narrow[4])
    check("the patterns of the rule meet the toy within 3.5 standard errors", all(v for k, v in near.items() if k[0] == "rule"), near["rows", 2, 173])

    print("\n3. Costs at 173. An attempt signs if both blocks pass with at most 55 hints. The first block and one cut take their formulas.")
    print("   With reuse the 1,280 slots of xi, of 26 values each, are spent once for each pass of the second block, and all else on each try.")
    print("   Second block, share that signs, values per attempt, per signature, its standard error, with reuse, rounds ahead | beside one cut:")
    print("   factor on attempts, its standard error, saving, saving with reuse")
    kept = SLOT * N1
    def price(family, m, how, at=5, margin=173):
        o, tape = out[family, m], gates[how, m][0][0]
        p = o[at + 1] / o[0] if m > 1 else second(margin)
        signs = first(margin) * p * o[at + 2] / o[at + 1]
        return p, signs, tape, tape / signs, (tape - kept * (1 - p)) / signs
    base = price("rule", 1, "carried")
    for family, how in (("rule", "carried"), ("rule", "from the top"), ("rows", "carried")):
        print(f"   {'patterns of the rule' if family == 'rule' else 'rows of order 2,048'}, vector {how}")
        for m in SIZES[how != "carried" or family != "rule":]:
            p, signs, tape, whole, reuse = price(family, m, how)
            o = out[family, m]
            se = whole * math.sqrt((1 - o[7] / o[0 if m > 1 else 6]) / o[7])
            print(f"   M {m}: {p:.3f} {signs:.3f} {tape:,} {round(whole, -2):,.0f} {round(se, -2):,.0f} {round(reuse, -2):,.0f} {gates[how, m][0][1]}"
                  f" | {signs / base[1]:.3f} {signs / base[1] * se / whole:.3f} {100 * (1 - whole / base[3]):.1f}% {100 * (1 - reuse / base[4]):.1f}%")
    cost = lambda x, m: gates["carried", m][0][0] * x[rows.index(("rule", m)), 0] / x[rows.index(("rule", m)), 7] / first(173)
    print("   values per signature above those at M 64, with the standard error on shared draws: " + ", ".join(
        f"M {m} {round(price('rule', m, 'carried')[3] - price('rule', 64, 'carried')[3], -2):,.0f} {round(error(lambda x: cost(x, m) - cost(x, 64)), -2):,.0f}" for m in (32, 128)))
    print("   attempts that sign at 186: " + ", ".join(f"M {m} {price('rule', m, 'carried', 10, 186)[1]:.3f}" for m in SIZES))
