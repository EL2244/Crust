#!/usr/bin/env python3
"""The constants of Tables 3c and 3f in proofs/glaze.md, the errors of score and centre on a wide cell of the radius, the least kappa on rests, three sums of the bound,
and what carries take off a full pool (ideas/test-hidden/glaze.md).
Run: python3 glaze_constants.py   (from code/calc/variants; needs numpy, scipy and mpmath; about two minutes)

Part 1 sets each constant beside its worst value on the rows of its column. A value comes from the functions of glaze_samplers.py and glaze_key.py, or from the stored output that the line names.
Stored values are moved by half a unit of their last digit against the bound. Part 2 runs the forward bounds of glaze_samplers.py at the widest cell of the radius.
Part 3 forms kappa as the key check does, in floating point, on rests that are one discrete Gaussian draw at the variance that the weights of the deal give them. Logarithms are base 2.
Controls: a constant that later columns loosen fails in one of them at its earlier value (the four that only tighten have their controls in the programs that compute them);
a cell four times as wide misses its bounds; kappa is that of glaze_samplers.py on the same rests, the draws have the stored variances, and short rests meet the floor.
"""
import contextlib
import io
import random
import re
import sys
from functools import cache
from math import ceil, comb, e, log, log2, pi, sqrt
from pathlib import Path

import numpy as np
from scipy.stats import binom

import _carries_count as carries
import _glaze_joined as joined

HERE = Path(__file__).resolve().parent
ok = []
def check(holds, text): ok.append(bool(holds)); print("ok  " if holds else "FAIL", text)


def load(name, upto):
    text, env = (HERE / name).read_text(), {"__name__": "loaded", "__file__": str(HERE / name)}
    with contextlib.redirect_stdout(io.StringIO()):
        exec(text[:text.index(upto)], env)
    return env


g, key = load("glaze_samplers.py", "bound = errors("), load("glaze_key.py", 'print("T of N | alpha;')
gr, A, QA = g["gr"], g["A"], g["QA"]
of = lambda table, fmt: [r for r in table if r.fmt == fmt]
COLUMNS = {"3": g["ROWS"], "3b, 65": of(gr.TABLE_3B, gr.F65), "3b, 87": of(gr.TABLE_3B, gr.F87), "3e, 65": of(gr.TABLE_3E, gr.F65), "3e, 87": of(gr.TABLE_3E, gr.F87)}
out = lambda name: (HERE / name).read_text()
up = lambda x: float(x) + 0.5 * 10.0 ** -len((x + ".").split(".")[1])
add = lambda *xs: max(xs) + log2(sum(2.0 ** (x - max(xs)) for x in xs))


def cells(name, r, head, short, long):
    """The cell of a row in a stored table. Rows of Table 3 are split at blanks after the line that begins with head, and the others at bars, on the last line that bears their name."""
    text = out(name)
    if r.bits == 10:
        return re.search(r"^ *%d of %d +(.*)$" % (r.t, r.n), text[text.index(head):], re.M).group(1).split()[short]
    return [x for x in text.splitlines() if x.strip().startswith(r.name + " | ")][-1].split(" | ")[long]


MASK, KEY, TRIES = -105.1, -73.9, (-98, -97.5)      # Table 9: a coefficient of the mask of a pair, and the key in all; the counts of tries, as parts H and I of glaze_samplers.py add them


def named(r): return r.fmt.name + ("" if r.widths == gr.WIDE else " (%g, %g)" % (r.widths[0] / 1000, r.widths[1] / 1000))


def vectors(r):
    """The count and the price of the vectors of the key that Lemma 11 makes exact, with the noises and masks of key generation."""
    if r.n == r.t:
        return 1, key["sampler"]([(key["Fraction"](1), 1)], named(r))[1]
    (alpha, noise), centred = key["read"](key["ROWS"][r.t, r.n]), key["recentred"](r.t, r.n)
    each = [(alpha, 1)] + [(v, comb(r.m, i + 1)) for i, v in enumerate(noise)] + ([(key["ALPHA_0"] / r.m, r.m)] if centred else [])
    return sum(c for _, c in each), add(key["sampler"](each, named(r), True)[1], log2(comb(r.m, 2) * (r.sizes[1] + centred * sum(r.sizes))) + MASK)


hidden = lambda r: log2(2 + 2 ** r.m - 2 + key["recentred"](r.t, r.n)) - 256      # Game 2: the seeds of A and of the hidden piece, the keys of groups, and the bytes of the dealer's noise
again = lambda r: log2(-np.expm1(r.sizes[1] * np.log1p(-1 / gr.Q)))
n0 = {r: 2.0 ** up(x.split("2^")[-1]) for r, x in zip(g["ROWS"] + gr.TABLE_3B + gr.TABLE_3E, [x for x in out("glaze_nonce_sampler.out").splitlines() if re.match(r"\s*\d.* of .*2\^-[\d.]+$", x)])}
attempt = lambda r: add(log2((n0[r] + sum(r.sizes) * g["d_round"] + g["shifts"](0, 2.0 ** -44)[1] + g["D_CONV"]) / (1 - 2 ** again(r)) + g["d_dither"] + g["shifts"](2.0 ** -65, 0)[0] + 257 * g["P_CUT"]), *TRIES)
density = lambda r: up(cells("glaze_z.out", r, "row       log2 of wrap", 5, 3))
z, rime, layout = out("glaze_z.out"), out("../rime/variant_constants.out").split("constants of ML-DSA-"), out("glaze_layout.out")
ripple = 2.0 ** up(re.search(r"ripple 2\^(\S+)", z).group(1))
comb128 = np.array([int(x) for x in out("comb-128.txt").split()]) * g["U0"]
C = np.exp(comb128).mean() / (2 * log(2))
part = lambda r: next(x for x in rime if x.startswith(r.fmt.name))
string = lambda r, j: up(re.search(r"format %s, cells of %d bits: 2\^(\S+) ways, (\d+) cells, chance 2\^(-\d+)" % (r.fmt.name, r.bits), z).group(j))
largest = lambda r, j: up(re.search(r"format %s, first part.*?largest mass (\S+) .*under 2\^(-\d+)" % r.fmt.name, layout).group(j))
failed = lambda r: add(up(cells("glaze_argument.out", r, "row       B        eleven", 1, 8).split(",")[0]), *map(up, re.search(r"four digits 2\^(\S+);.* 2\^(\S+)", out("glaze_argument.out")).groups()))
pad = lambda r: up(re.search(r"is known: (\S+)", out("glaze_argument.out")).group(1) if r.bits == 10 else cells("glaze_argument.out", r, "", 0, 4))
step = cache(lambda t, n, name: key["grid_step"](t, n, name)["grid"])
grid = lambda r: 0 if r.n == r.t else up(re.search(r"Lambda_grid (\S+), true", out("glaze_key.out")).group(1)) if (r.fmt.name, r.t) == ("87", 5) else step(r.t, r.n, named(r))
price = {"3": -80.8, "3b, 65": -80.8, "3b, 87": -80.8, "3e, 65": -80.7, "3e, 87": -80.7}      # Lemma 11 (a) and Table 3f
spent = lambda r, c: r.honest[-1] * QA * 2.0 ** price[c] + comb(r.honest[-1], 2) * QA * r.sizes[0] * 2.0 ** MASK + 2.0 ** KEY
s1, s2, omega = (lambda r, j=j: g["info"][r][j] for j in range(3))

# name, source, value on a row, digits, the constants of the five columns, +1 for an upper bound and -1 for a lower one
TABLE = [
    ("log2 eps_A", "rime/variant_constants.out", lambda r, c: add(*(float(x) for x in re.findall(r"(?:not good|not balanced): (\S+),", part(r)))), 1, (-218, -218, -289, -218, -289), 1),
    ("cells in an interval", "glaze_z.out", lambda r, c: string(r, 2) - 0.5, 0, (65, 129, 129, 129, 129), 1),
    ("log2 ways to steer", "glaze_z.out", lambda r, c: string(r, 1), 2, (82, 82, 85, 82, 85), 1),
    ("log2 chance in eps_2", "glaze_z.out", lambda r, c: string(r, 3), 1, (-6000, -6000, -8000, -6000, -8000), 1),
    ("h_max", "rows", lambda r, c: r.honest[-1], 0, (7, 9, 9, 3, 3), 1),
    ("log2 eps_run / Q_h", "the count in Game 2", lambda r, c: hidden(r), 3, (-248, -246, -246, -248, -248), 1),
    ("largest mass on the first part", "glaze_layout.out", lambda r, c: largest(r, 1), 4, (1 / 9, 1 / 9, 0.4, 1 / 9, 0.4), 1),
    ("log2 guess of t_1", "glaze_layout.out", lambda r, c: largest(r, 2) - 0.5, 0, (-890, -890, -968, -890, -968), 1),
    ("density of v_H", "glaze_z.out", lambda r, c: density(r), 4, (2.3, 2.3, 2.36, 2.31, 2.44), 1),
    ("factor on a shell", "the bound above over C (1 - eps)", lambda r, c: dict(zip(COLUMNS, (2.3, 2.3, 2.36, 2.31, 2.44)))[c] / (C * (1 - ripple)), 5, (2.4, 2.4, 2.4, 2.4, 2.45), 1),
    ("log2 ratio of proposal and target", "glaze_z.out", lambda r, c: up(cells("glaze_z.out", r, "row       log2 of wrap", 7, 5).split(",")[0][1:]), 3, (7, 7, 8, 7, 15), 1),
    ("log2 failed honest proof", "glaze_argument.out", lambda r, c: failed(r), 2, (-165, -175, -185, -185, -185), 1),
    ("sides of the constraint on the pad, over P", "glaze_argument.out", lambda r, c: pad(r), 5, (0.03, 0.03, 0.04, 0.03, 0.04), 1),
    ("scale of a rest", "rows", lambda r, c: r.scale, 0, (420, 2520, 2520, 6, 6), 1),
    ("eta of the integers", "formula", lambda r, c: sqrt((log(2 * sum(r.sizes)) + 176 * log(2)) / pi), 4, (6.45, 6.45, 6.46, 6.45, 6.46), 1),
    ("sigma_1 / sigma_2", "rows", lambda r, c: s1(r) / s2(r), 4, (6.01, 5.83, 5.59, 5.79, 5.84), 1),
    ("omega sigma_1", "rows", lambda r, c: omega(r) * s1(r), 1, (6877, 6750, 6175, 6890, 6540), -1),
    ("log2 price of the rounding", "glaze_samplers.py", lambda r, c: log2(sum(r.sizes) * g["d_round"]), 2, (-97.9, -97.9, -97.4, -97.9, -97.4), 1),
    ("log2 chance of a second nonce", "formula", lambda r, c: again(r), 4, (-12, -12, -11.9, -12, -11.9), 1),
    ("log2 price of n_0", "glaze_nonce_sampler.out", lambda r, c: log2(n0[r]), 3, (-81.7, -81.7, -81.7, -82.0, -81.59), 1),
    ("log2 forward bound on eta_2", "glaze_samplers.py", lambda r, c: log2(g["errors"](r)[2]), 2, (-44.4, -44.4, -44.4, -44.2, -44.5), 1),
    ("log2 price of an attempt", "glaze_samplers.py", lambda r, c: attempt(r), 3, tuple(price.values()), 1),
    ("vectors of the key made exact", "glaze_key.py", lambda r, c: vectors(r)[0], 0, (134, 520, 520, 7, 7), 1),
    ("log2 of their price", "glaze_key.py", lambda r, c: vectors(r)[1], 3, (-81.9, -78.0, -80.1, -87.5, -88.8), 1),
    ("Lambda_s, nat", "Lemma 11 (a)", spent, 4, (0.016, 0.021, 0.021, 0.008, 0.008), 1),
    ("its cost in bits, with the power", "Lemma 11 (a)", lambda r, c: spent(r, c) / log(2) + 192 / A, 4, (0.035, 0.041, 0.041, 0.024, 0.024), 1),
    ("Lambda_grid", "glaze_key.py, and its part 4 as stored", lambda r, c: grid(r), 5, (2.0 ** -16.2, 2.0 ** -49.4, 1.38, 2.0 ** -16.2, 2.21), 1),
]
LEFT = {"3b, 65": "3", "3b, 87": "3b, 65", "3e, 65": "3b, 65", "3e, 87": "3b, 87"}
print("1. Constant (source) | worst value; constant on the rows of Table " + " | ".join(COLUMNS))
missed, loosened, idle = [], 0, []
for name, source, f, digits, bounds, sign in TABLE:
    worst, bound = {c: sign * max(sign * f(r, c) for r in rows) for c, rows in COLUMNS.items()}, dict(zip(COLUMNS, bounds))
    show = lambda x: "%.3g" % x if 0 < x < 1e-4 else "%.*f" % (digits, x)
    print("   %s (%s) | %s" % (name, source, " | ".join("%s; %.4g" % (show(worst[c]), bound[c]) for c in COLUMNS)))
    missed += ["%s, %s" % (name, c) for c in COLUMNS if sign * worst[c] > sign * bound[c]]
    looser = [(c, left) for c, left in LEFT.items() if sign * bound[c] > sign * bound[left]]
    loosened += bool(looser)
    idle += [name] * bool(looser and all(sign * worst[c] <= sign * bound[left] for c, left in looser))
check(not missed, "each value meets its constant" + "".join("; not " + x for x in missed))
check(not idle, "control: each of the %d constants that later columns loosen fails in at least one of them at its earlier value" % loosened + "".join("; not " + x for x in idle))
for fmt, bits in ((gr.F65, 384), (gr.F87, 512)):
    share = re.search(r"weight %d, spread at most \S+ share (\S+), standard error (\S+)" % fmt.tau, z).groups()
    print("   format %s: weight %d, bound %g, share %s +- %s (glaze_z.out); smoothing bound %d, at which rime/variant_constants.py computes eps_A; coefficients %d, %d, %d; inputs of %d and %d bytes; SelfTargetMSIS bound %s" % (
        fmt.name, fmt.tau, fmt.spread, *share, fmt.smooth, 256 * (fmt.k + fmt.l), 256 * fmt.k, 256 * fmt.l, bits // 8, 64 + 128 * fmt.k,
        re.search(r"SelfTargetMSIS (\d+)", next(x for x in rime if x.startswith(fmt.name))).group(1)))
whole = [r for r in gr.TABLE_3E if r.n == r.t]
print("   on 87: Lambda_grid on the key (1, 1) 2^%.2f; one piece at N = T costs 2^%.2f" % (max(log2(grid(r)) for r in gr.TABLE_3B if r.widths == gr.ONE), max(vectors(r)[1] for r in whole)))

print("2. The widest cell of the radius, 2^%.2f: column | log2 eta_1, eta_2 | at four times the cell | log2 of the exponent in the moment" % log2(g["worst_cell"]))
wide = lambda r, k: g["errors"](r, radius=2.0 ** -64 + k * float(g["worst_cell"]))[1:3]
seen = {c: [max(log2(wide(r, k)[j]) for r in rows) for k in (1, 4) for j in (0, 1)] for c, rows in COLUMNS.items()}
for c, rows in COLUMNS.items():
    print("   %s | %.2f, %.2f | %.2f, %.2f | %.1f" % (c, *seen[c], max(log2((A - 1) * sum(g["shifts"](*wide(r, 1)))) for r in rows)))
check(all(x[0] <= -61 and x[1] <= -42 for x in seen.values()) and (A - 1) * sum(g["shifts"](2.0 ** -61, 2.0 ** -42)) < 2.0 ** -60, "eta_1 <= 2^-61 and eta_2 <= 2^-42 on all rows, and at these values the exponent is under 2^-60")
check(all(x[0] > -65 and x[1] > -44 and (x[2] > -61 or x[3] > -42) for x in seen.values()), "control: in each column the bounds 2^-65 and 2^-44 for regular draws fail on this cell, and a cell four times as wide misses 2^-61 or 2^-42")

RESTS, PART, COS = 4000, 500, g["COS"]
TWIST = np.exp(1j * pi * np.arange(256) / 256)


def normals(rng, dev, size):
    x = np.arange(-ceil(13 * dev), ceil(13 * dev) + 1)
    w = np.exp(-x * x / (2.0 * dev * dev))
    return rng.choice(x, size, p=w / w.sum())


share = lambda r: g["rest"](r.t, r.n, *key["read"](key["ROWS"][r.t, r.n]), signers=r.signers) if r.n > r.t else 1


def drawn(r, part, variance=share):
    rng = np.random.default_rng([r.t, r.n, r.signers, r.dev2, part])
    return [normals(rng, r.scale * sqrt(variance(r)) * w / 1000, (PART, rows, 256)) / r.scale for w, rows in zip(r.widths, (r.fmt.l, r.fmt.k))]


def square(r, parts): return np.mean([(x * x).mean() / (w / 1000) ** 2 for x, w in zip(parts, r.widths)])


def kappas(r, parts):
    """log2 of the least kappa over the roots, for each rest."""
    gamma = sum((np.abs(np.fft.ifft(x * TWIST, axis=2) * 256) ** 2).sum(1) / float(v) for x, v in zip(parts, r.draw_variances))
    scale = r.derived[1] / 2.0 ** 64
    target = scale * np.sqrt(np.maximum(gamma / (1 - float(r.omega2)), 2.0 ** -20))
    k = np.rint(target @ COS / 256)
    k[:, 1:] = np.clip(k[:, 1:], -364, 364)
    k[:, 128] = 0
    k[:, 0] += np.ceil((target - k @ COS.T).max(1)) + 1
    return np.log2((k @ COS.T).min(1) / scale)


print("3. The least kappa at a root, on %d rests a row: row | median over the rests | the point that one rest in a hundred lies under, with an interval at 95%% | least" % RESTS)
least = {c: {r: np.sort(np.concatenate([kappas(r, drawn(r, j)) for j in range(RESTS // PART)])) for r in rows} for c, rows in COLUMNS.items()}
low = [RESTS // 100] + [int(x) for x in binom.ppf((0.025, 0.975), RESTS, 0.01)]
for c, found in least.items():
    for r, x in found.items():
        print("   %s, %s | %.2f | %.2f (%.2f to %.2f) | %.2f" % (c[:2].strip(","), r.name, np.median(x), *x[low], x[0]))
print("   column | medians from, to | lowest point at one in a hundred | least: " + "; ".join(
    "%s | %.1f, %.1f | %.1f | %.1f" % (c, min(map(np.median, f.values())), max(map(np.median, f.values())), min(x[low[0]] for x in f.values()), min(x[0] for x in f.values())) for c, f in least.items()))
eight = g["EIGHT"]
check(all(x[low[1]] > -9.9 for f in least.values() for x in f.values()) and np.median(kappas(eight, [x / 16 for x in drawn(eight, 0)])) < -9.9,
      "on each row these points lie above the floor 2^-10; control, most rests at a sixteenth of the length meet the floor")
for r in (eight, gr.TABLE_3B[2]):
    coins = random.Random(1)
    same = np.array([[round(coins.gauss(0, r.scale * sqrt(share(r)) * r.widths[j >= r.fmt.l] / 1000)) for _ in range(256)] for j in range(r.fmt.l + r.fmt.k)]) / r.scale
    ours, theirs = kappas(r, (same[None, :r.fmt.l], same[None, r.fmt.l:]))[0], log2(g["play"](r, 1, 0)[2])
    check(abs(ours - theirs) < 1e-6, "control: on the first rest that glaze_samplers.py plays at %s, both programs give %.3f and %.3f" % (r.name, ours, theirs))
stored = dict(re.findall(r"^  (\d.*? sign) \| [\d,]+; [\d,]+ \| ([\d.]+) \|", out("glaze_key_check.out") + out("glaze_small_keys.out"), re.M))
off = lambda variance: [abs(square(r, drawn(r, 0, variance)) / float(stored[r.name]) - 1) for rows in COLUMNS.values() for r in rows if r.n > r.t]
check(max(off(share)) < 0.005 and min(off(lambda r: 1)) > 0.1, "control: on the %d rows with N > T the draws meet the stored variance of a rest within %.2f%%, and draws at the variance of a piece miss it" % (len(off(share)), 100 * max(off(share))))

print("4. Sums")
P, eps = 240 * 2 ** 13 * gr.Q + 1, g["mpf"](2) ** -176
run, heavy = add(-130.7, 1 - 3 * log2(P), -169), add(32 * log2(0.28 * e / 32), log2(4 * QA) - 240, 5 + 2 ** 20 * log2(1 - 2.0 ** -12))      # the terms as the proof of Lemma 9 (d) names them
factor = float(g["mp"].log(((1 + eps) / (1 - eps)) ** 2 - 1, 2))
print("   the engine (2^-130.7, Lemma C), the check of the link and a long entry: 2^%.2f a run, 2^%.2f at 2^64 runs" % (run, run + 64))
print("   Lemma 9 (d): 32 heavy draws or more, the parts left out and 32 draws past 2^20 rounds: 2^%.2f; Lemma 11 (b): a factor 1 + 2^%.2f" % (heavy, factor))
check(run <= -129.7 and heavy <= -165.5 and factor <= -173.9 and add(-130.7, 1 - 2 * log2(P)) > -129.7, "under 2^-129.7, 2^-165.5 and 2^-173.9; control, two lanes in the check of the link pass 2^-129.7")
print("5. A pool of 16,384 attempts on the rows of Table 3, by the counts behind engine_carries_recount.py: row | MB sent | with carries | change")
fall = {}
for r in g["ROWS"]:
    whole, less = joined.pool(r.t, 16384, r.chain, 128, "mac")[0], carries.saved(r.t, *joined.layout(16384, r.chain, 128, "mac")[1:3])[0]
    fall[r.t, r.n] = less / 16384
    print("   %d of %d | %.1f | %.1f | %.1f%%" % (r.t, r.n, whole / 1e6, (whole - less) / 1e6, -100 * less / whole))
line = [float(x) for x in re.search(r"Glaze, pool \| 8 of 8 \|(?:[^|]*\|){5} -(\d+)%", out("engine_carries_recount.out")).groups() + re.search(r"sends (\d+) B and receives", out("glaze_modules.out")).groups()]
check(round(100 * fall[8, 8] / line[1]) == line[0] != round(100 * fall[20, 20] / line[1]), "control: at 8 of 8 the saving is the stored %d%% of the %d B of an attempt, and that of 20 of 20 is not" % tuple(line))
print("all checks hold" if all(ok) else "A CHECK FAILS")
sys.exit(0 if all(ok) else 1)
