#!/usr/bin/env python3
"""The figures of proofs/glaze-keygen-all.md: key generation for Glaze at N = T.
Run: python3 glaze_keygen_all.py   (from code/calc/variants; needs numpy and mpmath; under two core-minutes)

1. The classes: variances of a piece, its largest mass, the price of Sample, and the lengths of the inputs that the games set.
2. The share of draws that pass KeyCheck in integers at all rows of a key. The program is that of
   specs/reference/glaze_centred.py, and pieces take the masses of Sample's tables. Control: a lower B refuses many.
3. Bytes, by the lengths of specs/rime.md. Control: the formula gives Rime's printed sizes at 5 of 5.
4. The terms of the two theorems that hold no advantage.
"""
import importlib.util
import os
from fractions import Fraction
from math import comb, log2, pi, sqrt
from multiprocessing import Pool

os.environ["OPENBLAS_NUM_THREADS"] = "1"
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("centred", os.path.join(HERE, "..", "..", "..", "specs", "reference", "glaze_centred.py"))
ref = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ref)

# The two plain rows of Table 3 in specs/glaze.md that the tables on the centred row do not number.
ROW = dict(ref.ROW)
ROW["5 of 5"] = (87, 5, 105000, 18500, 18500, 388, 856, 9, 3, 11)
ROW["8 of 8"] = (87, 8, 105000, 19000, 19000, 468, 1280, 10, 4, 11)
# format, widths in thousandths, T, the centred row, the plain row
KEYS = [(65, (7200, 1475), 8, 17, 112), (65, (7200, 1475), 12, 18, 113), (65, (7200, 1475), 16, 19, 114),
        (65, (7200, 1475), 17, 20, None), (65, (7200, 1475), 20, 21, 115), (87, (1000, 663), 5, None, "5 of 5"),
        (87, (1000, 663), 8, None, "8 of 8"), (87, (1000, 663), 17, 28, 122), (87, (1000, 1000), 17, 24, None)]
assert sorted(n for k in KEYS for n in k[3:] if isinstance(n, int)) == sorted(n for n, r in ref.TABLES.items() if r[4] == r[5])
for fm, w, t, *rows in KEYS:
    assert all(tuple(ref.TABLES[n][1:7]) == (fm, *w, t, t, t) for n in rows if isinstance(n, int))
DRAWS, LOWER = 800, 0.97
good = []


def say(ok, text):
    good.append(ok)
    print("  " + text + ("" if ok else "  WRONG"))


def masses(w):
    """The masses of the values -255..255 under Sample's alias table, for a variance with no lower level."""
    thr, alias, levels, fair = ref.table(w * w, 10 ** 6)
    assert levels == 0 and not fair
    size = [0] * 256
    for y in range(256):
        size[y] += thr[y]
        size[alias[y]] += 2 ** 96 - thr[y]
    assert sum(size) == 2 ** 104
    return [Fraction(size[abs(y)], 2 ** 104 if y == 0 else 2 ** 105) for y in range(-255, 256)]


plain_mul, plain_at = ref.mul, ref.at
WAVE = np.array([[ref.COS[t * (2 * z + 1) % 512] * (2 if t else 1) for t in range(128)] for z in range(128)], dtype=object)


def fast_mul(a, b):  # entries of a piece and of kappa keep each sum under 2^63
    f = np.convolve(np.array(a, dtype=np.int64), np.array(b, dtype=np.int64))
    return [int(v) for v in f[:256] - np.append(f[256:], 0)]


def fast_at(p):
    return list(WAVE.dot(np.array(p[:128], dtype=object)))


def piece(rng, fm, w):
    k, l = ref.FM[fm][:2]
    p = [np.array([float(m) for m in masses(x)]) for x in w]
    return lambda: [[int(v) for v in rng.choice(511, 256, p=p[j >= l] / p[j >= l].sum()) - 255] for j in range(l + k)]


def rate(job):
    (fm, w, t, centred, plain), seed = job
    ref.mul, ref.at = fast_mul, fast_at
    draw, rows, fails, low = piece(np.random.default_rng(seed), fm, w), [r for r in (centred, plain) if r], np.zeros(3, int), 0
    for i in range(DRAWS):
        x = draw()
        bad = {r: ref.key_check(ROW[r], x)[1] != "pass" for r in rows}
        fails += [bad.get(centred, False), bad.get(plain, False), any(bad.values())]
        if i < 100:
            r = ROW[rows[0]]
            low += ref.key_check(r[:5] + (round(LOWER * r[5]),) + r[6:], x)[1] != "pass"
    return fails, low


def upper(hits, count, level=1e-3):
    """The largest chance at which at most this many hits have chance above the level."""
    lo, hi = hits / count, 1.0
    for _ in range(60):
        mid = (lo + hi) / 2
        tail = sum(comb(count, j) * mid ** j * (1 - mid) ** (count - j) for j in range(hits + 1))
        lo, hi = (mid, hi) if tail > level else (lo, mid)
    return hi


def sizes(fm, n, extra):
    image, key, sig = 736 * ref.FM[fm][0], 2592, 4627
    box = 32 + 32 * (n - 1) + 32 + 64
    sent = (96 + 64 * (n - 1)) + (1600 + sig) + 1568 * (n - 1) + (128 * (n - 1) + 128 + image) + 48 + box + sig
    data = 4 + (9 + key * n + extra) + 64 + (96 + 32 * n * (n + 1) + image * n) + n * (box + sig)
    return sent, data


if __name__ == "__main__":
    print("1. width | variance | in the range of the sampler's bound | largest mass")
    for w in (7200, 1475, 1000, 663):
        v, top = Fraction(w * w, 10 ** 6), max(masses(w))
        say(Fraction(1, 4) <= v <= 496, "%d | %s | yes | %.4f" % (w, v, top))
    say(max(masses(7200)) < Fraction(1, 9) and max(masses(1000)) < Fraction(2, 5), "first parts: under 1/9 and under 0.4")
    for fm, count, fail in ((65, 2816, -118.1), (87, 3840, -117.1)):
        price = log2(count * 2 ** -92.43 + 2 ** fail)
        say(price < -73.9, "price of one piece on %d at order 2^14: 2^%.1f, under 2^-73.9" % (fm, price))
    lengths = {202} | {144 + 32 * k[2] for k in KEYS}
    say(not lengths & {48, 64, 832, 1088}, "set inputs have %s bytes, none of 48, 64, 832, 1088" % sorted(lengths))
    pairs = {2 ** 8 * i + 2 ** 20 * j for j in range(1, 21) for i in range(1, j + 1)}
    say(len(pairs) == 210 and max(pairs) < 2 ** 32, "the 210 counters pair(i, j) for 20 parties differ and fit 4 bytes")

    print("2. format, widths, T | draws | refused at the centred row; the plain row; either | least share that passes, at level 0.999 | control at 0.97 B, of 100")
    rng = np.random.default_rng(1)
    for fm, w, t, centred, plain in KEYS:
        x, r = piece(rng, fm, w)(), ROW[centred or plain]
        ref.mul, ref.at = plain_mul, plain_at
        slow = ref.key_check(r, x)
        ref.mul, ref.at = fast_mul, fast_at
        good.append(slow == ref.key_check(r, x) and slow[0][0] > 0)
    with Pool(4) as pool:
        out = pool.map(rate, [(k, 100 + i) for i, k in enumerate(KEYS)])
    worst = 1.0
    for (fm, w, t, centred, plain), (fails, low) in zip(KEYS, out):
        least = 1 - upper(int(fails[2]), DRAWS)
        worst = min(worst, least)
        show = lambda r, x: str(x) if r else "-"
        say(least > 0.98 and low > fails[2] / 8, "%d, %s, %d | %d | %s; %s; %d | %.4f | %d" % (fm, w, t, DRAWS, show(centred, fails[0]), show(plain, fails[1]), fails[2], least, low))
    say(-log2(worst) < 0.025, "the factor 1/p costs at most %.4f bit" % -log2(worst))

    print("3. format, T | bytes that party 1 sends | recovery data, for a name of four bytes and a list of two rows")
    say(sizes(65, 5, 0) == (22838, 60588), "control: Rime at 5 of 5 | %d | %d" % sizes(65, 5, 0))
    for fm, t in sorted({(k[0], k[2]) for k in KEYS}):
        print("  %d, %d | %d | %d" % (fm, t, *sizes(fm, t, 4)))

    print("4. classical terms at 2^128 calls | runs, R_0 = R_1 | once | for all views | R eps_run")
    for r in (1, 2 ** 20):
        q = 2.0 ** 128
        once = q * q * 2.0 ** -513 + r * r * 2.0 ** -256 + r * q * 2.0 ** -256
        say(once < r * q * 2.0 ** -248, "2^%d | 2^%.1f | 2^%.1f | 2^%.1f" % (log2(r), log2(once), log2(r * q * 2.0 ** -255), log2(r * q * 2.0 ** -248)))
    print("   quantum terms at Q = 2^128, n = 2^104, T = 20 | runs | D | outside the root | x_0^2 | x_pad^2 | under the root | all")
    for r in (1, 2 ** 20):
        for d in (32, 64, 96):
            q, n, dd, k = 2.0 ** 128, 2.0 ** 104, 2.0 ** d, 19
            s = q + n
            b = lambda m, bits: (2 * sqrt(dd * q * m) + sqrt(3 * n * m)) ** 2 * 2.0 ** -bits
            col = 4 * (2 * sqrt(2 * dd * q) + sqrt(n)) ** 2 * s * 2.0 ** -512
            cap = (sqrt(n) + 2 * sqrt(dd * q)) ** 2 * 2.0 ** -306
            outside = cap + col + b(1, 256) + 2 * b(r, 512) + 2 * b(r, 256) + r * r * 2.0 ** -255
            e0 = 1.01 * r * 2.0 ** -256
            x0, xs = 2 * sqrt(dd * q * e0), 2 * pi * sqrt(6 * k * s * 2.0 ** -512) * (2 * sqrt(k * dd * q) + k * n)
            under = 3 * n * e0 + r * 2.0 ** -252
            whole = outside + (sqrt(under) + x0 + xs) ** 2
            print("  2^%d | 2^%d | %.1f | %.1f | %.1f | %.1f | %.1f, or %.1f R u" % (log2(r), d, log2(outside), log2(x0 * x0), log2(xs * xs), log2(under), log2(whole), whole / (r * dd * q * 2.0 ** -256)))
    print("all checks and controls hold" if all(good) else "A CHECK FAILED")
