"""The batch proof of the pooled pick (specs/glaze-pooled-proof.md): errors by round, ranges, failure of an honest proof, bytes, and the room that shells leave (proofs/glaze-pooled-pick.md, after Lemma 6).
Run: python3 pooled_pick_batch.py   (seconds). Controls: a field of degree 3, one position fewer, a wider range of Gamma and a shorter index must each fail."""
import re
from math import ceil, isqrt, log2, sqrt
from pathlib import Path

import numpy as np
from scipy.stats import norm

P, M = 524243 * 2**53 + 1, 32
checks = []


def check(name, ok):
    checks.append(ok)
    print("ok  " if ok else "FAIL", name)


def queries(rate, work):
    return ceil((192 - work) * 10000 / (5000 * rate - 224))


def rounds(rows, length, degree=4, fewer=0):
    """log2 of the error of each kind of round, for one call of the hash."""
    field, out = degree * log2(P), {}
    agree = lambda depth, rate, m, words: 7 * log2(m + 0.5) + 2 * depth + 1.5 * rate - log2(3) + log2(words) - field
    listed = lambda rate: log2(M + 0.5) + rate / 2
    columns = (12 + 2 ** (18 - rows)) * 2 ** (rows - length)
    out["point outside"] = 2 * listed(6) + log2(columns) + length - field
    out["lookups"] = listed(4) + log2(4 * (9 * 2**rows + 2**18)) - field
    out["sumchecks, weights, triples"] = listed(4) + log2(1000) - field
    out["link"] = 4 * (1 - log2(P))
    out["columns joined"] = agree(length + 4, 4, M, columns)
    out["pads joined"] = agree(length + 4, length + 4 - log2(941), 3, 1)
    out["folds"] = max(agree(length + 2, 5, M, 8), agree(15, 6, M, 8))
    for name, rate, work in (("positions 1", 4, 20), ("positions 2", 5, 18), ("positions 3", 6, 18)):
        out[name] = (queries(rate, work) - fewer) * (log2(1 + 1 / (2 * M)) - rate / 2) - work
    return out


def nodes(depth, t):
    return sum(2 * 2**k * (1 - (1 - 2.0**-k) ** t) - 2 ** (k + 1) * (1 - (1 - 2.0 ** -(k + 1)) ** t) for k in range(depth))


def size(rows, length):
    t, parts, counts = queries(4, 20), 2 ** (rows - length), 2 ** (18 - rows)
    messages, products = 19 * 18 + 76 + 30 + 10 * rows + 13 + counts, 57
    total = 2 * 84 + 36 * (messages + 3 * products + 2 + messages + 4 * products + 1 + t)
    total += 4 + t * 9 * ((12 + counts) * parts + 12) + 2 * 48 * nodes(length + 4, t)
    for fold, rate, bits in ((3, 5, length - 3), (length - 12, 6, 9)):
        t = queries(rate, 18)
        total += 84 + 72 * fold + 4 + t * 36 * 2**fold + 48 * nodes(bits + rate, t)
    return total + 36 * 512


print("1. Errors by round, log2, and bytes")
for rows, length in ((16, 15), (17, 15), (18, 15)):
    r = rounds(rows, length)
    print("  rows %d, columns %d: %s; %.0f kB" % (rows, length, ", ".join("%s %.1f" % x for x in r.items()), size(rows, length) / 1e3))
    check("each round errs with chance under 2^-192", max(r.values()) <= -192)
check("control, degree 3 fails; one position fewer fails at each level", max(rounds(18, 15, 3).values()) > -192 and all(v > -192 for k, v in rounds(18, 15, 4, 1).items() if k[:3] == "pos"))
check("random entries cover the openings: 87 positions and 4 for the point outside, of 256", queries(4, 20) + 4 <= 256)

print("2. No clause wraps: log2 of the largest size of each side")
top, limb = 188163, 2**15 - 1
most = lambda end: (2**15 - 1) + ceil((end - 2**15) / limb) * limb
wraps = lambda gamma: {"kappa g": 256 * 2**30 * 1.1 * top, "2^30 u + rest": 2**42, "kappa^2": 256 * (2**30 * 1.1) ** 2, "2^29 Gamma": 2**29 * gamma,
                       "squares of Gamma": 2 * 127 * gamma**2 + 2**30, "Gamma at a root": 127 * 2**17 * gamma + 2**35, "counts": 9 * 2**18}
print("  " + ", ".join("%s %.1f" % (k, log2(v)) for k, v in wraps(most(2**18)).items()))
check("all lie under P / 2; control, a range of 2^33 for Gamma wraps", max(wraps(most(2**18)).values()) < P / 2 < max(wraps(2**33).values()))

print("3. An honest proof: mean, end H, slack in steps, deviations of room for the rounding of kappa, log2 of the chance of a miss in 2^68 nonces")
tail = lambda z: norm.logsf(z) / np.log(2) + 1
for mean in (5570, 13428, 19732, 52000):
    sizes = isqrt(25 * mean * 2**29)
    high = -(-(2**29 + sizes // 2 + 2**21) // 2**14)
    z = (2**14 * high - 1 - 2**29 - sizes / 2) / (8 * 2**14)      # the error of kappa has length at most 8 steps of 2^-28
    miss = max(tail(z), tail(2047 / (4096 * sqrt(1.01 * mean / 2**27)))) + 68 + 8
    print("  %d, %d, %.4f, %.1f, %.0f; rows of the table %d" % (mean, high, high / 2**16, z, miss, top + 1 + 2**15 + 2**12 + high))
    check("a miss has chance under 2^-110, and the table fits 260,096 places", miss < -110 and top + 1 + 2**15 + 2**12 + high <= 260096)
    check("the error of kappa^2 fits 2^25", sizes + 64 < 2**25)
step = ((38980579074210680 << 16) + 2**44 >> 45) << 15
check("a dither fits: half a step, the rounding of the step and of the value lie under 2^41", step / 2 + 2**14 * (top + 2) < 2**41)
print("  room of a dither in steps of 2^-14 deviations: %.3f" % ((2**41 + 2**15) / step))

print("4. The sum of 16 dithers at the top of their room and one honest one passes ln 1.016 with chance 2^x")
h, cut = 0.005, norm.isf(2.0**-100)
g = np.arange(-2400, 2401) * h
thr, th, n = np.log(1.016) / (1.5 / 4096), 2.0, 1 << 17


def dithers(bits):
    """For an index of so many bits. A cheater moves each value up by one step h, which passes its room and the width of a shell of 44 bits up to 6.9 deviations, and the last shell to the cut."""
    cheat = np.roll(norm.pdf(g) * h * (np.abs(g) < norm.isf(2.0**-bits)), 1)
    cheat[np.searchsorted(g, cut)] += 2.0**-bits
    a, b = cheat * np.exp(th * g), norm.pdf(g) * h * np.exp(th * g)
    c = np.maximum(np.fft.irfft(np.fft.rfft(a / a.sum(), n) ** 16 * np.fft.rfft(b / b.sum(), n), n), 0)
    pos = (np.arange(n) - 17 * 2400) * h
    return log2((c[pos > thr] * np.exp(-th * (pos[pos > thr] - thr))).sum()) + (16 * np.log(a.sum()) + np.log(b.sum()) - th * thr) / np.log(2)


x, short = dithers(44), dithers(32)
print("  x = %.1f; seventeen honest ones: %.1f; with an index of 32 bits: %.1f" % (x, norm.logsf(thr / sqrt(17)) / np.log(2), short))
check("under 2^-84; control, not with an index of 32 bits", x < -84 < short)

print("5. The room of a cheater's latent: the row, the mean m = v / (T tau), and the share of places with room")
printed = re.findall(r"^  ((65|87), (\d+) of \d+(?:, two blocks|, fours|, triples)?) \(\d+, \d+\): ([\d.]+),", (Path(__file__).parent / "pooled_pick_costs.out").read_text(), re.M)
shares = []
for name, fmt, t, v in (r for r in printed if r[0] != "65, 17 of 25, two blocks"):
    m = float(v) / int(t) / {"65": 49, "87": 60}[fmt]
    shares.append((2 * (0.004 + 13.9 * sqrt(m) / 8), 2 * (0.002 + (5 + 7.9 * 1.19) * sqrt(m) / 8), 2 * (0.02 + 7.9 * 1.19 * sqrt(m) / 8)))
    print("  %s: %.0f steps squared; q of the plain rule %.1f%%; from the slack of the relation %.1f%%; from the 0.52 of Lemma 6 %.1f%%" % (name, m * 2**24, *(100 * y for y in shares[-1])))
width = lambda z: norm.isf(norm.sf(z) - 2.0**-44) - z
print("  a shell that begins at 5.85 deviations is 2^%.2f wide, and one at 6.0 is 2^%.2f; a value lies past 5.85 with chance 2^%.1f" % (log2(width(5.85)), log2(width(6.0)), log2(2 * norm.sf(5.85))))
check("q covers the slack on the eight rows; up to 5.85, half a cell, a shell and the 2^-19 of the table lie under 1.19 2^-15; control, not up to 6.0",
      len(shares) == 8 and all(y[0] >= y[1] for y in shares) and width(5.85) + 2**-19 < 0.19 * 2**-15 < width(6.0) + 2**-19)
print("%d of %d checks hold" % (sum(checks), len(checks)))
raise SystemExit(not all(checks))
