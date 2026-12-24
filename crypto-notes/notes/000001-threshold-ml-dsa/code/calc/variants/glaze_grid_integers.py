#!/usr/bin/env python3
"""The programs of a try on the grid in words of 128 bits (proofs/glaze-grid-nonce.md, section 5): the tree of a rest, the leaf condition,
centres, chances and the choice. Signed words are tested for their size, and the values are compared with arithmetic at 300 bits. Step 1 only makes inputs, in floating point.
The rests are rounded normals, discrete Gaussian pieces or shapes at the edge. Each rest of part 1 is also put to the key check and the test of length of the joined form, in integers.
Run: python3 glaze_grid_integers.py   (from code/calc/variants; needs numpy, scipy and mpmath; a few minutes)
"""
import random

import mpmath as mp

from _glaze_grid import *

mp.mp.prec = 300
near = lambda x, s: int(mp.floor(x * mp.mpf(2) ** s + mp.mpf(1) / 2))
fix = lambda x, s: word(near(x, s))
LOG2E, failed, C = 1 / mp.log(2), [], 84  # C: bits after the point of a centre


def say(holds, text):
    failed.extend([] if holds else [text])
    print("ok  " if holds else "FAIL", text, flush=True)


def word(x):
    assert -2 ** 127 <= x < 2 ** 127
    return x


mul = lambda a, b, s: word(a * b >> s)
cmul = lambda a, b, s: (word(mul(a[0], b[0], s) - mul(a[1], b[1], s)), word(mul(a[0], b[1], s) + mul(a[1], b[0], s)))
add, sub = lambda a, b: (word(a[0] + b[0]), word(a[1] + b[1])), lambda a, b: (word(a[0] - b[0]), word(a[1] - b[1]))
conj, half = lambda a: (a[0], -a[1]), lambda a: (a[0] >> 1, a[1] >> 1)
ANGLES = {2: [128]}
for size in (4, 8, 16, 32, 64, 128, 256):
    ANGLES[size] = [b for a in ANGLES[size // 2] for b in (a // 2, a // 2 + 256)]
EXACT = {n: [mp.expjpi(mp.mpf(a) / 256) for a in v[::2]] for n, v in ANGLES.items()}
TURN = {n: [(fix(z.real, 126), fix(z.imag, 126)) for z in v] for n, v in EXACT.items()}
SIXTEENTH, TAYLOR = [near(2 ** (-mp.mpf(i) / 16), 128) - (i == 0) for i in range(16)], [near(mp.log(2) ** i / mp.factorial(i), 128) - (i == 0) for i in range(13)]


def at_roots(a):
    """The values of a polynomial at one root of each conjugate pair; places 2i and 2i + 1 hold z and -z."""
    if len(a) == 2:
        return [(a[0], a[1])]
    turned = [cmul(o, z, 126) for o, z in zip(at_roots(a[1::2]), TURN[len(a)])]
    return [v for e, o in zip(at_roots(a[0::2]), turned) for v in (add(e, o), sub(e, o))]


def power(x):
    """2^-x with 128 bits after the point, for x below 128 with 104 bits: a shift, a sixteenth from a table, and twelve terms."""
    assert 0 <= x < 128 << 104
    rest, s = (x & (1 << 100) - 1) << 24, TAYLOR[12]
    for k in reversed(TAYLOR[:12]):
        s = k - (s * rest >> 128)
    return (s * SIXTEENTH[x >> 100 & 15] >> 128) >> (x >> 104)


def ring(a, b):
    out = [0] * 256
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[(i + j) % 256] += x * y if i + j < 256 else -x * y
    return out


def grow(lam):
    """The factors of a tree, at 126 bits, from variances over sigma^2 at 124 bits; a leaf holds its variance."""
    if len(lam) == 1:
        return lam[0]
    mean = [a + b >> 1 for a, b in zip(lam[::2], lam[1::2])]
    lean = [word(((a - b) << 125) // m) for a, b, m in zip(lam[::2], lam[1::2], mean)]
    return ([conj((mul(z[0], x, 126), mul(z[1], x, 126))) for x, z in zip(lean, TURN[2 * len(lam)])], grow(mean),
            grow([word(a * b // m) for a, b, m in zip(lam[::2], lam[1::2], mean)]))


tips = lambda t: [t] if isinstance(t, int) else tips(t[1]) + tips(t[2])


class Key:
    """What a party forms from its rest x (scaled, in the order of drawing), kappa and the row."""
    def __init__(k, r, cells, x, kappa):
        k.r, k.cells, k.x, k.kappa, l = r, cells, x, kappa, r.fmt.l
        v = [mp.mpf(a.numerator) / a.denominator + 256 for a in r.variances]
        k.var = [v[0]] * l + [v[1]] * (r.fmt.k - 1) + [v[2]]
        k.root = mp.sqrt(1 + r.m1 * mp.log(2) / (3 * 2 ** 16))
        k.scale = 6 * 2 ** 21 / (r.derived[0] * mp.log(2)) * k.root
        kap = [mul(a[0], fix(1 / k.scale, 144), 128) for a in at_roots([c << 104 for c in kappa])]
        k.lead = [mul(a, fix(k.root, 126), 126) for a in kap]
        a = [[(mul(z[0], s, 115), mul(z[1], s, 115)) for z in at_roots([c << 96 for c in p])] for p, s in zip(x, (fix(1 / (r.scale * mp.sqrt(w)), 139) for w in k.var))]
        left, k.f, k.b, k.tree = [mul(z, z, 120) for z in kap], [], [], []
        for j, p in enumerate(a):
            after = [w - mul(z[0], z[0], 120) - mul(z[1], z[1], 120) for w, z in zip(left, p)]
            if j >= l:
                dev, inv = fix(mp.sqrt(k.var[j]), 108), fix(1 / mp.sqrt(k.var[j]), 136)
                k.f.append([tuple(word((mul(c, dev, 120) << 108) // w) for c in z) for z, w in zip(p, left)])
                k.b.append([conj((mul(z[0], inv, 124), mul(z[1], inv, 124))) for z in p])
                k.tree.append(grow([word((u << 124) // w) for u, w in zip(after, left)]))
            left = after
        k.first = fix(1 / (r.scale * k.var[0]), 154)
        caps = []
        for j, t in enumerate(k.tree):
            rate = fix(2 * mp.pi ** 2 * LOG2E * k.var[l + j] * (mp.mpf(cells[j]) / (Q - 1)) ** 2, 116)
            e = [power(mul(u, rate, 136)) >> 8 for u in tips(t)]
            e = [u + (u >> 56) + 4 for u in e]
            caps.append([word(2 * u + 3 * mul(mul(u, u, 120), mul(u, u, 120), 120) + 8) for u in e])
        k.caps, k.sum = caps, 0
        for m in sum(caps, []):
            k.sum = min(word(k.sum + 2 * m), 2 << 120)
        k.passes = k.sum <= int(mp.log(2) * 2 ** 120)
        if k.passes:
            room, k.leaf = (fix(mp.log(mp.mpf(9) / 4), 120) - k.sum) // (256 * r.fmt.k), []
            for j, t in enumerate(k.tree):
                d, w = (Q - 1) // cells[j], k.var[l + j]
                h = [word((fix(LOG2E / (2 * w), 150) << 120) // u) for u in tips(t)]
                peak = [word((fix(d / mp.sqrt(2 * mp.pi * w), 120) << 120) // math.isqrt(u << 116)) for u in tips(t)]
                top = [p * power(mul(m + room, fix(LOG2E, 126), 142)) >> 120 for p, m in zip(peak, caps[j])]
                assert max(top) < 2 ** 128
                k.leaf.append([(u, a, power(2 * d * d * u >> 42) >> 1, power(2 * d * u >> 42) >> 1) for u, a in zip(h, top)])


def chances(c, b, leaf, n, side):
    """The nearest index, the distance f to it, and the chances of the points 0, 1, -1, 2, -2 .. with the gaps at the wrap."""
    (h, top, step, unit), d = leaf, (Q - 1) // n
    u = word(c + (b << C))
    u -= (mul(u, fix(mp.mpf(1) / Q, 148), 148 + C) * Q) << C
    i = mul(u + (d << C - 1), fix(mp.mpf(1) / d, 138), 138 + C)
    assert -1 <= i <= n
    f = u - ((i * d + i // n) << C)
    i, fh = i % n, mul(f, h, C + 30)  # f h with 116 bits
    rising = 2 * i >= n
    steps = min(n - i if rising else i + 1, side + 1)
    wrap = power(((2 * steps * d + 1) * h >> 42) + ((-fh if rising else fh) >> 11)) >> 1
    out, one, reach = [top * power(mul(fh, f, C + 12)) >> 128], 1 << 127, []
    runs = [[out[0], power((d * d * h >> 42) - (s * d * fh >> 11) + (1 << 104)), 0] for s in (1, -1)]
    for t in range(1, side + 1):
        for s, run in zip((1, -1), runs):
            here = t == steps and rising == (s == 1)
            run[0] = run[0] * (run[1] * (wrap if here else one) >> 127) >> 127
            run[1] = (run[1] * step >> 127) * (unit if here else one) >> 127
            run[2] += here
            out.append(run[0])
            reach.append(s * (t * d + run[2]))
    return i, f, out, [0] + reach


def walk(mu, tree, leaves, b, n, side, bits, places, log):
    """Draws the coefficients at these places, and gives the distance from the centre at the roots."""
    if len(mu) == 1:
        leaf, r = next(leaves), []
        for c, p in zip(mu[0], places):
            i, f, w, reach = chances(c, b[p], leaf, n, side)
            u, sums = bits(), np.cumsum(np.array(w, object))
            assert sums[-1] < 2 ** 128
            k = sum(u >= s for s in sums)
            miss, k = k == len(w), k % len(w)
            r.append((reach[k] << C) - f)
            assert (c + r[-1]) % 2 ** C == 0
            log.append((p, c, (c + r[-1]) >> C, (i + (k + 1) // 2 * (1 if k % 2 else -1)) % n, w[k], miss))
        return [tuple(r)]
    turn = TURN[2 * len(mu)]
    even = walk([half(add(a, c)) for a, c in zip(mu[::2], mu[1::2])], tree[1], leaves, b, n, side, bits, places[::2], log)
    shift = [cmul(e, x, 126) for e, x in zip(even, tree[0])]
    odd = [add(cmul(half(sub(a, c)), conj(z), 126), s) for a, c, z, s in zip(mu[::2], mu[1::2], turn, shift)]
    odd = [cmul(add(o, s), z, 126) for o, s, z in zip(walk(odd, tree[2], leaves, b, n, side, bits, places[1::2], log), shift, turn)]
    return [v for e, o in zip(even, odd) for v in (add(e, o), sub(e, o))]


def step_two(k, g, y, b, bits):
    l, w, logs = k.r.fmt.l, [0] * 256, []
    for p, a in zip(k.x, y):
        w = [s + t for s, t in zip(w, ring([p[0]] + [-c for c in p[:0:-1]], a))]
    t = [sub((mul(z[0], a, 120), mul(z[1], a, 120)), (mul(v[0], k.first, 110), mul(v[1], k.first, 110)))
         for z, a, v in zip(at_roots([c << 32 for c in g]), k.lead, at_roots([c << 68 for c in w]))]
    for j, n in enumerate(k.cells):
        mu, log = [cmul(f, s, 208 - C) for f, s in zip(k.f[j], t)], []
        r = walk(mu, k.tree[j], iter(k.leaf[j]), b[j], n, int(12 * mp.sqrt(k.var[l + j]) * n / (Q - 1)) + 2, bits, list(range(256)), log)
        t = [sub(s, cmul(x, add(m, e), 20 + C)) for s, x, m, e in zip(t, k.b[j], mu, r)]
        logs.append(log)
    return logs


def exact_values(a):
    if len(a) == 2:
        return [mp.mpc(a[0], a[1])]
    return [v for e, o, z in zip(exact_values(a[::2]), exact_values(a[1::2]), EXACT[len(a)]) for v in (e + z * o, e - z * o)]


def exact_walk(e, lam):
    """For the distance e of the drawn polynomial from its mean: the distance from the centre and the variance at each leaf."""
    if len(e) == 1:
        return [(e[0].real, lam[0]), (e[0].imag, lam[0])]
    z, m = EXACT[2 * len(e)], [(a + b) / 2 for a, b in zip(lam[::2], lam[1::2])]
    even = [(a + b) / 2 for a, b in zip(e[::2], e[1::2])]
    odd = [((a - b) / 2 - (p - q) / (2 * s) * u) / w for a, b, p, q, s, u, w in zip(e[::2], e[1::2], lam[::2], lam[1::2], m, even, z)]
    return exact_walk(even, m) + exact_walk(odd, [a * b / s for a, b, s in zip(lam[::2], lam[1::2], m)])


def errors(k, g, y, logs):
    """log2 of: the norm of the errors of the centres, the largest relative error of a variance, the summed errors of the logarithms."""
    l, xs = k.r.fmt.l, [[z / k.r.scale for z in exact_values(p)] for p in k.x]
    kap = [z.real / k.scale for z in exact_values(k.kappa)]
    t, left = [k.root * a * z / 2 ** 80 for a, z in zip(kap, exact_values(g))], [a * a for a in kap]
    room, norm, rel, total, under = (mp.log(mp.mpf(9) / 4) - mp.mpf(k.sum) / 2 ** 120) / (256 * k.r.fmt.k), 0, 0, 0, True
    for j, x in enumerate(xs):
        after = [w - abs(z) ** 2 / k.var[j] for w, z in zip(left, x)]
        drawn = exact_values(y[j] if j < l else [e[2] for e in sorted(logs[j - l])])
        if j >= l:
            d, lam = (Q - 1) // k.cells[j - l], [k.var[j] * u / w for u, w in zip(after, left)]
            leaves_ = exact_walk([a - z * s / w for a, z, s, w in zip(drawn, x, t, left)], lam)
            for i, ((r, v), e) in enumerate(zip(leaves_, logs[j - l])):
                m = mp.mpf(k.caps[j - l][i // 2]) / 2 ** 120
                under &= m >= mp.log(mp.jtheta(3, 0, mp.exp(-2 * mp.pi ** 2 * v / d ** 2)))
                norm += (e[2] - r - mp.mpf(e[1]) / 2 ** C) ** 2 / v
                rel = max(rel, abs(k.var[j] * tips(k.tree[j - l])[i // 2] / 2 ** 124 / v - 1))
                total += abs(mp.log(mp.mpf(e[4]) / 2 ** 128 * mp.sqrt(2 * mp.pi * v) / d) + m + room + r * r / (2 * v))
        t, left = [s - z.conjugate() * a / k.var[j] for s, z, a in zip(t, x, drawn)], after
    return float(mp.log(norm, 4)), float(mp.log(rel, 2)), float(mp.log(total, 2)), under


ROOTS = np.exp(1j * np.pi * np.outer(2 * np.arange(256) + 1, np.arange(256)) / 256)


def rest(r, rng, shape):
    l = r.fmt.l
    x = rng.normal(size=(l + r.fmt.k, 256)) * sqrt(r.rest) * r.scale * np.repeat(r.widths, [l, r.fmt.k])[:, None] / 1000
    if shape == "floor":
        for _ in range(2):
            x = (x + np.concatenate([-x[:, -1:], x[:, :-1]], 1)) / 2
    if shape == "piece":
        v = np.arange(-12, 13)
        mass = [np.exp(-(v * 1000 / w) ** 2 / 2) for w in np.repeat(r.widths, [l, r.fmt.k])]
        x = np.array([rng.choice(v, 256, p=p / p.sum()) for p in mass], float)
    if shape == "one":
        x[-2] *= 2
        x[:l] /= 2
    if shape in ("flat", "tight"):
        x[:] = 0
        x[0, 0], x[l if shape == "flat" else -1, 0] = (30, 30) if shape == "flat" else (41, 1)
    x, v = np.rint(x), np.array([float(r.variances[0])] * l + [float(r.variances[1])] * (r.fmt.k - 1) + [float(r.variances[2])])[:, None]
    gamma, s = (abs(x @ ROOTS.T / r.scale) ** 2 / v).sum(0), r.derived[1] / 2 ** 64 * sqrt(1 + r.wide)
    target = s * np.maximum(np.sqrt(gamma / (1 - float(r.omega2))), 2.0 ** -10)
    kappa = np.rint((target @ ROOTS.conj()).real / 256)
    kappa[128], kappa[129:] = 0, -kappa[127:0:-1]
    kappa[0] += math.ceil((target - (kappa @ ROOTS.T).real).max()) + 1
    return [[int(c) for c in p] for p in x], [int(c) for c in kappa]


def joined(r, x, kappa):
    """The verdict on a scaled rest at a deal: KeyCheck in integers and the test of length (specs/glaze-joined.md, section 3). It also tells if KeyCheck returns another kappa."""
    l = r.fmt.l
    x = np.array(x[:l] + x[-1:] + x[l:-1], np.int64)  # KeyCheck reads the centred polynomial first in the second part
    verdict, own, _ = key_check(x, r)
    least = [256 * j * (w * r.scale) ** 2 * int(1000 * r.rest) // 10 ** 9 // 2 for j, w in zip((l, r.fmt.k), r.widths)]
    short = any(sum(int(c) ** 2 for c in p.flat) < y for p, y in zip((x[:l], x[l:]), least))
    found = [verdict] * (verdict != "pass") + ["short"] * short + ["another kappa"] * (own is not None and list(own) != kappa)
    return ", ".join(found) or "passes"


def step_one(k, rng):
    """A latent and a first part in floating point, which serve as inputs, and a uniform b."""
    l, dev, g = k.r.fmt.l, float(mp.sqrt(k.var[0])), rng.normal(size=256)
    u = np.array(k.x[:l]) @ ROOTS.T / k.r.scale / dev / ((np.array(k.kappa) @ ROOTS.T).real / float(k.scale))
    w, s = rng.normal(size=(l, 256)) @ ROOTS.T, (abs(u) ** 2).sum(0)
    e = w - (1 - np.sqrt(1 - s)) / s * (u.conj() * w).sum(0) * u + u * (g @ ROOTS.T) * float(k.root)
    y = np.rint(dev * (e @ ROOTS.conj()).real / 256)
    return [int(c * 2 ** 40) << 40 | rnd.getrandbits(40) for c in g], [[int(c) for c in p] for p in y], [[rnd.randrange(Q) for _ in range(256)] for _ in k.cells]


if __name__ == "__main__":
    from _groups_tail import key_check
    mp.mp.prec = 300  # the import lowers it
    rnd, rng = random.Random(1), np.random.default_rng(1)
    bits = lambda: rnd.getrandbits(128)
    xs = [0, (1 << 100) - 1, 1 << 100, (1 << 104) - 1, (32 << 104) - 1] + [rnd.randrange(32 << 104) for _ in range(2000)]
    worst = max(abs(power(x) * 2 ** (mp.mpf(x) / 2 ** 104 - 128) - 1) for x in xs)
    say(worst < mp.mpf(2) ** -88, "powers of two below the exponent 32 err by a relative 2^%.1f at most" % mp.log(worst, 2))
    print("1. row, rest | least kappa | sum of m' | log2 errors: centres; variances; summed logarithms of the chances taken | at a deal: passes, or fails (K3) or (K4) of KeyCheck, is too short, or runs here on another kappa than that of KeyCheck")
    verdicts, pieces = [], np.random.default_rng(7)
    for n, shape in [(n, "plain") for n in GRID] + [(203, "floor"), (207, "floor"), (213, "floor"), (225, "floor"), (207, "tight"), (206, "piece"), (207, "piece")]:
        if (n, shape) == (206, "piece"):
            later = rnd.getstate()
        draw = pieces if shape == "piece" else rng
        k = Key(GRID[n], CELLS[n], *rest(GRID[n], draw, shape))
        g, y, b = step_one(k, draw)
        b[0][:64] = [rnd.choice([0, Q - 1]) for _ in range(64)]
        logs = step_two(k, g, y, b, bits)
        e, on = errors(k, g, y, logs), all((b[j][p] + v - i * ((Q - 1) // c)) % Q == 0 for j, c in enumerate(k.cells) for p, _, v, i, _, _ in logs[j])
        verdicts.append((joined(k.r, k.x, k.kappa), e[:3]))
        say(k.passes and on and e[3] and e[0] < -68 and e[1] < -76 and e[2] < -60,
            "%d, %s | 2^%.1f | %.3f | %.1f; %.1f; %.1f | %s" % (n + 30, shape, log2(min(k.lead)) - 120, k.sum / 2 ** 120, *e[:3], verdicts[-1][0]))
    rnd.setstate(later)
    inside = [e for v, e in verdicts if v == "passes"]
    print("     errors at most: on all %d rests 2^%.1f, 2^%.1f and 2^%.1f; on the %d that pass 2^%.1f, 2^%.1f and 2^%.1f"
          % (len(verdicts), *map(max, zip(*[e for _, e in verdicts])), len(inside), *map(max, zip(*inside))))
    k = Key(GRID[203], CELLS[203], *rest(GRID[203], rng, "one"))
    say(not k.passes, "control: a rest with much of its length in the last plain polynomial fails the leaf condition (at a deal: %s)" % joined(k.r, k.x, k.kappa))
    k = Key(GRID[207], CELLS[207], *rest(GRID[207], rng, "flat"))
    whole = 2 * sum(map(sum, k.caps))
    say(joined(k.r, k.x, k.kappa) == "passes" and not k.passes and (whole + 2 ** 127) % 2 ** 128 - 2 ** 127 < 0,
        "control: a flat rest passes key check and test of length, and its sum is %.0f; the capped sum fails, and one that wraps in a word would pass" % (whole / 2 ** 120))
    k = Key(GRID[203], CELLS[203], *rest(GRID[203], rng, "plain"))
    g, y, b = step_one(k, rng)
    C = 40
    e = errors(k, g, y, step_two(k, g, y, b, bits))
    C = 84
    say(e[0] > -59 and e[2] > -51, "control: centres with 40 bits after the point err by 2^%.1f, and the logarithms by 2^%.1f" % (e[0], e[2]))
    delta = 60 * (2.0 ** -60 + 2.0 ** -65) + 2824 * 2.0 ** -78 + 4096 * 2.0 ** -80
    parts = [-79.9 + 9.8, -99 + 19.5 + 3 + 1.5, -59 - 28.6 + 16 + 1.5, -99 + 7 + 16 + 2.9 + 1.5, -74 - 12.2 + 6 + 2.9 + 1.5, -74 + 5.5 - 10.2, -78 + 5.9 + 3 + log2(7)]
    say(log2(sum(2.0 ** x for x in parts)) < -65 and delta < 2.0 ** -53.9 and log2(2048 * 39) - 116 < -99,
        "the bounds of the proof on the centres sum to 2^%.1f, delta is 2^%.1f, and 2^%.1f is rounded away" % (log2(sum(2.0 ** x for x in parts)), log2(delta), log2(2048 * 39) - 116))
    print("2. All points of a leaf, at the wrap and away from it")
    over, short, seen = 0, 0, 0
    for j, n in enumerate(k.cells):
        d, side = (Q - 1) // n, int(12 * mp.sqrt(k.var[7 + j]) * n / (Q - 1)) + 2
        for leaf in (min(k.leaf[j]), max(k.leaf[j])):
            for u in [0, Q - 1, Q - 1 - d // 2, Q - d // 2, d // 2, d // 2 + 1, 3 * d, Q - 4 * d, Q // 2] + [rnd.randrange(Q) for _ in range(4)]:
                c = rnd.randrange(-Q << C, Q << C) if u % 7 == 0 else rnd.randrange(-2 << C, 2 << C)
                i, f, w, reach = chances(c, u, leaf, n, side)
                seen += len({r % d for r in reach}) > 1
                assert all((u + (c + (r << C) - f >> C)) % Q % d == 0 and (u + (c + (r << C) - f >> C)) % Q < Q - 1 for r in reach) and min(max(reach), -min(reach)) - d > 12 * mp.sqrt(k.var[7 + j]) - d / 2
                for r, x in zip(reach, w):
                    true = leaf[1] * 2 ** (-(r - mp.mpf(f) / 2 ** C) ** 2 * leaf[0] / 2 ** 146)
                    over, short = max(over, x / true - 1), max(short, true * (1 - mp.mpf(2) ** -78) - x)
    say(over < mp.mpf(2) ** -78 and short < 2 ** 7 and seen > 50, "a chance passes its value by a relative 2^%.1f at most, and falls short by 2^-78 of it and %d units of 2^-128; %d windows hold the wrap" % (mp.log(over, 2), max(short, 0) + 1, seen))
    print("3. The rate")
    kept = sum(not any(e[5] for log in step_two(k, *step_one(k, rng), bits) for e in log) for _ in range(240))
    say(abs(kept - 240 * 4 / 9) < 3 * sqrt(240 * 20 / 81) < abs(kept - 240 * exp(-k.sum / 2 ** 120)), "%d of 240 tries are kept, where 107 are due; control, %.0f at the party's own sum" % (kept, 240 * exp(-k.sum / 2 ** 120)))
    print("4. The leaf condition with 2e + 3e^4 for ln(1 + theta): row | union bound on a failure")
    import _glaze_grid
    _glaze_grid.cap = lambda s: 2 * np.exp(-2 * math.pi ** 2 * s) + 3 * np.exp(-8 * math.pi ** 2 * s)
    for n in (203, 204, 206, 213, 214, 221):
        x = GRID[n].rests * tail(GRID[n], CELLS[n], least=2e-4 / GRID[n].rests)[0]
        say(x <= 0.002, "%d | %s" % (n + 30, "%.4f" % x if x > 2e-4 else "under 0.0002"))
    print("all bounds and controls hold" if not failed else "A BOUND OR A CONTROL FAILS")
