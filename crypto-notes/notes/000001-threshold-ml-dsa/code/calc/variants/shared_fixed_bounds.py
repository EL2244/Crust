"""The bounds of proofs/pingo-fixed.md: sizes and margins of the relation, errors of the programs, and their price.

Run: python3 shared_fixed_bounds.py   (under a minute; it reads shared_fixed_nonce.out)
The lines for T above 17 serve forms on a wider prime, such as ideas/test-hidden/pingo-on-cores.md.
"""
import json
import re
from math import ceil, comb, exp, lcm, log, log2, pi, sqrt
from pathlib import Path

import _pingo
import _shared_keys as keys
from _shared_fixed import *

HERE, A, QA, STEP = Path(__file__).absolute().parent, 2**14, 2.0**72, float(LAM)
ROWS = json.loads((Path(_pingo.__file__).absolute().parent / "_pingo_rows.json").read_text())
lg = lambda x: f"2^{float(mp.log(x, 2)):.2f}"
TOP, B = float(ENDS[-1]), 0.17
theta = lambda b: 2.0**63 * (1 + (0.0226 * b + 1e-5) / STEP)
bi = B * float(UNIT)

print("A. A cheater's entries, for B up to 0.17")
masked = lambda m, t: _pingo.bits(m, t, t // 2, 43)
for t in (5, 7, 9, 13, 17, 19, 21, 25):
    r = lambda m: 2.0**(masked(m, t) - 1) + 17 * comb(t - 1, t // 2) * 2.0**(m + 43) + 2.0**32
    k, rank = max(49 * r(14), r(19)), r(31) + M + M * r(0)
    sides = [4 * 257 * r(9)**2 + 2**29 + 3 * r(9)**2, (16 * r(0))**2 * 2, 4 * rank * (rank + M) + r(31)**2 + 3 * r(16)**2 + 1, 8 * r(15)**2 + 3 * r(15)**2,
             4 * 257 * k * k + 8 * k + 2**43 + 3 * r(11)**2, r(57) + 257**2 * k * 2**24.01 * r(9), r(63) + 2.0**76 * (3 + r(0)) + r(15) * r(57),
             theta(B)**2 + 2 * r(63)**2 + r(32)**2 + r(33), 2 * (comb(t - 1, t // 2) + 2 * r(0))**2]
    print(f"   T = {t}: all terms of an equation sum to under {lg(max(sides))}; the rest z is under {lg(r(33))} and lets the gap pass its bound by {lg(r(33) / 2 / theta(0))}")
    assert t > 17 or max(sides) < 2.0**249 and r(33) / 2 / theta(0) < 2.0**30 and r(0) < 2**60.8 and masked(63, t) <= 119
lengths = range(1, 258)
least = lambda m: sqrt(m / 2 - sqrt(m) * 2.0**-29)  # a floor on the norm of v_t, from the rule on norms
cut = sum(8 * sqrt(m) * 2.0**-28 / least(m) for m in lengths)
second = lambda squares: (2**26 * sqrt(squares * sum(lengths)) + sum(sqrt(m) / 8 + m / 2 for m in lengths)) * 2.0**-60 + sum(lengths) * 2.0**-41
near_o = lambda squares: max(cut + second(squares), 2**-16.2) + 257 * 2.0**-25  # from O to the matrix of the relation
assert cut + second(37600) < 2**-16.2
extra = lambda b: ((TOP + 2**-12) * (257 * 2.0**-25 + 2**-16.2 + 2**-17.1) + 2**-12) * (1 + 2**-10) * b + 2.0**-31 * STEP
print(f"   O to O-circle {lg(cut + second(37600))}; the margin needs {extra(1):.6f} B over the tolerance and has 0.001 B")
assert all(extra(b) < 0.001 * b for b in (0.04, 0.17))

print("B. An honest proof")
u = 2.0**-80
pairs = sqrt(258) * u + sqrt(129) * 2.0**-95 + 2.0**-101.9 + 2.0**-101.5
length = sqrt(257) * u + 2.0**-94.7
hat = pairs * sqrt(2) * (1 + 2**-60) + length
turned = sum(sqrt(m) / 2 + (2 * 7.07 * sqrt(ceil(m / 2)) + 1e-6) * 2.0**-12 for m in lengths) * u
scaled = TOP * turned + sqrt(257) * u
bias, ask = sqrt(257) * 2.0**-32, 2.0**-60  # Lemma B asks 2^-60 of the length of the direction, of the rotation and of the score
print(f"   each tail at 7.47 has chance {lg(2 * exp(-2 * 7.47**2))}; the direction has length 1 within {lg(length)}, and g is the turned product within {lg(scaled)}")
assert max(length, scaled) < ask
norm = lambda s: 2**26 * 2.01 * ask + 2**14 * (1 + ask) * (7.47 + bias) + s * 257.001
print(f"   (R1): the value lies in [{2**17 + 64 - norm(1):.0f}, {2**17 + 64 + norm(0):.0f}], and 2^18 is {2**18}")
assert norm(1) < 2**17 + 64 and 4 * (2**17 + 64 + norm(0)) + 1 < 2**20
slope = lambda squares: (TOP + 2**-13) * (1 + near_o(squares)) * (7.47 + bias) / 2**13 + 2**-13 * (1 + near_o(squares)) * (1 + ask) + TOP * near_o(squares) * (1 + ask) + ask
flat = (TOP + 1e-9) / float(UNIT) + STEP * (2**-10 + float(DITHER) + ask)
print(f"   (R9): the gap is under the unit + {slope(37600):.6f} B + {flat:.2e}, against 0.0226 B + 1e-05; control, no test for void: {slope(7.07**2 * sum(ceil(m / 2) for m in lengths)):.6f} B")
assert slope(37600) < 0.0226 < slope(7.07**2 * sum(ceil(m / 2) for m in lengths)) and flat < 1e-5
radii = max(4 * x * (h - x) + 1 for low, h in zip([2**15 + 1] + HIGH, HIGH) for x in (low - 1, h // 2) if x >= low - 1)
ranks = max(4 * x * (s - 1 - x) + 1 for s, low in zip(START, START[1:]) for x in (low, (s - 1) // 2) if x >= low)
score = (TOP * B + B * B / 2) / STEP + 2
psi = bi * 2**24 * (1 + near_o(37600)) * (2**13 + 8)
units = {"a": (2**13 + 8)**2 / 4**9, "u": 1, "w": 1, "shell bits": 1, "radius": max(2**15, HIGH[-1] - 2**16)**2 / 4**15, "pad": 1, "product": psi**2 / 4**57,
         "halves": 13, "carry": 1, "(R1)": 2**20 / 4**9, "(R3), root": ranks / 4**31, "(R3), three": (4 * isqrt(ranks) + 4) / 4**16, "(R4)": radii / 4**15,
         "(R5), (R6)": (8 * bi + 2) / 4**11, "gap and y1": theta(B)**2 / 4**63, "y2": 2 * theta(B) / 4**32, "z": 8 * theta(B) / 4**33}
print("   sums of D^2 / 4^m: " + ", ".join(f"{k} {v:.2f}" for k, v in units.items()) + f"; in all {sum(units.values()):.1f}")
print(f"   a score is under {score:.0f} units, kappa under {lg(bi / 7)}, the pad under {lg(bi)}, Theta under {lg(theta(B))}")
assert sum(units.values()) < 305 and score < 2**13 and bi < 2**20 and bi / 7 < 2**18 and 4 * isqrt(ranks) + 4 < 2**34 and 8 * bi + 1 < 2**24

print("C. The latent")
m48 = lambda a, b: a * b + 2**47 >> 48


def twice_atanh(m):
    t = ((m - 2**48) << 48) // (m + 2**48)
    s, w, t2 = 0, t, m48(t, t)
    for i in range(16):
        s, w = s + w // (2 * i + 1), m48(w, t2)
    return 2 * s


assert max(twice_atanh(2**49 - d) for d in range(1, 4096)) <= 195103586505167  # the public logarithm, which errs by 2^-42.2, is never positive
ring = (2 * (2 + 2**0.5 + 1e-9) + (8 + 2**0.5) / 2) * 16 / 15 * 2.0**-104
d_hat = 129 * ring / (1 - ring) + 2.0**-127.9
for l in range(16):  # the constants lie inside the true shells, and no chance of acceptance passes 1
    goal = lambda p: CUT + (1 - CUT) * real(p)
    assert tail(mpf(HI[l]) / 2**112) >= goal(TAILS[l + 1]) > tail(mpf(HI[l] + 1) / 2**112)
    assert abs(tail(ENDS[l]) / mp.gammainc(mpf(257) / 2, ENDS[l]**2 / 2, mp.inf, regularized=True) - 1) < mpf(2)**-400
peak = lambda l, rate=32: (lambda r: (scale(l, rate) * r * mp.exp(mpf(5) / 4 - r * r / 512))**256)(min(max(mpf(16), mpf(LO[l]) / 2**112), mpf(HI[l]) / 2**112))
half = mpf(5) / 8 - mpf(64) / 1024
series = 2 / (1 - half) + 2**120 * half**29 / factorial(29) / (1 - half / 30) + 1
h_err = 2 * series + 1 + 2.0**-4 / min(scale(l) for l in range(16)) + 1 / (8 * min(scale(l) for l in range(16))) + 1
lost = 32 * (256 * h_err + 255) * mpf(2)**-120
move = mp.expm1(24 * mpf(2)**-112 * (1 + mpf(2)**-12))
ends = max(2 * 32 * mpf(1) / (HI[l] - LO[l]) for l in range(16)) + (1 - tail(mpf(8))) / MASS[0]
d_rho = (1 + move) / (1 - lost - move - ends) - 1
print(f"   direction: within {lg(hat)}, density under 1 + {lg(d_hat)}; rotation within {lg(turned)}")
print(f"   radius: largest chance of acceptance {float(max(map(peak, range(16)))):.3f} (control, a rate of 1/16: {float(max(peak(l, 16) for l in range(16))):.2f}); "
      f"roundings lose {lg(lost)}, the ends {lg(ends)}, density under 1 + {lg(d_rho)}")
dg = TOP * hat + scaled + 2.0**-111.9
print(f"   the series loses {float(series):.1f} units, the first h {float(h_err):.1f}, the last {float(256 * h_err + 255):.0f}; a value below 8 has chance {lg(1 - tail(mpf(8)))}")
print(f"   Glaze's direction (2^-75.8), rotation (2^-69.6) and a radius within 2^-64 + 2^-100 would give {lg(TOP * (2**-75.8 + 2**-69.57) + 2.0**-64 + 2.0**-100 + sqrt(257) * u)}")
print(f"   g within {lg(dg)}, where 2^-63 is asked; the ends of the shells at 12 bits: {HIGH}")
assert max(map(peak, range(16))) < 1 < max(peak(l, 16) for l in range(16)) and dg < 2.0**-63 and mpf(5) / 8 > ENDS[-1]**2 / 1024

print("D. The score, in units of the grid, for g within 2^-63")
top, low = LAM * mp.exp(LAM) / mp.expm1(LAM), LAM / mp.expm1(LAM)  # the density of the rounding point lies between these
coin = (16 * mpf(2)**-80 + LAM**9 / factorial(9) / mp.expm1(LAM) * 1.01) / low
eta = lambda g: bi * g / 2**14 + (TOP + 1e-9) * 2.0**-78 + 4 * u + coin
eps, box, s0 = mpf(2)**-10, mpf(2)**-87, mpf(2)**-36 / top
G = lambda s: s * s / 2 if s < 1 else 1 - max(2 - s, 0)**2 / 2
area = lambda s: s**3 / 6 if s < 1 else s - 1 + max(2 - s, 0)**3 / 6
edge = max(G(s / 1000 + 0.001)**2 / area(s / 1000) for s in range(1000, 4000))  # G^2 over its integral; it is 1.5 s below 1 and falls above 2


def price(e):
    grow = (1 + e / (s0 - e))**2
    beta = (e * top / low * grow * 3 / (s0 - e) + box) / (1 - box)
    chi = e * e * (2 * edge / eps * grow**2 * top**2 / low + 4 * top**2 / 0.99) * (1 + mpf(2)**-10) + 2**12 * box**2
    return beta, chi, (box + A / 2 * mp.exp(A * beta) * chi) * A / (A - 1)


beta, chi, d_score = price(mpf(2)**-57)
print(f"   error {lg(eta(2.0**-63))}, and {lg(eta(dg))} for our g; G^2 over its integral under {float(edge):.3f}; ratio under 1 + {lg(beta)}, mean square {lg(chi)}, price {lg(d_score)}; the constant of the dither is {lg(DITHER)}")
e = eta(2.0**-63)
print(f"   controls: with no second draw at the ends an integer of exact mass 0 can have mass {lg(e**3 / 6 / eps**2)}; with no dither {lg(e)}; an error of 2^-48 costs {lg(price(mpf(2)**-48)[2])}; a normal dither of deviation 2^-10 / 12 costs {lg((2 * A - 1) * 2.0**-114 * 144 / 2 / eps**2)}")
assert edge < 1.63 and e < 2.0**-57 and d_score < 2.0**-86.6

D, v1, most = 2.0**32, 2.0**32.1, 255 * 2.0**110  # the scale, the larger variance, and the bound on G after the tests of line 1
goal, w = 2**32 * sqrt(most / 2**120 * 1.1) * float(UNIT), sqrt(most / 2**120) * 13 * sqrt(2816) * 2.0**96
after = [most * 2.0**120, most * 1.1 * float(UNIT)**2, 128 * goal * 2.0**120, 4476**2 * 256 * (256 * (goal / 2**31)**2)**2, float(UNIT) * 2.0**192, 2.0**212.1, most * 2.0**116.1,
         128 * 2.0**236.1, 2.0**209, max(HI[l] - LO[l] for l in range(16)) * 2.0**128, float(HI[-1])**2, exp(9 / 8) * 2.0**240, 2.0**(41 + 35.5 + 80.1),
         D * v1 * sqrt(2.0**-10 * 1536) * 13 * 2.0**96, 2.0**116.1 * w + 2.0**(106.1 + 85 + 16), D * sqrt(2.0**-10 * v1) * (2.0**20.1 * w / 2**16 + 2.0**95), bi * 25 * 2.0**145]
print(f"   widths at a scale up to 2^32: {lg(1536 * 2.0**244)} before the tests of Shape, and at most {lg(max(after))} after them")
assert max(after) < 2.0**243.2
print("E. The nonce: row | ratio of the widths | omega | error of the centre | price of n0, centre | per attempt | Lambda_fix, nat | bits with the power")
keep_err = (16 * u + u + mp.exp(-mpf(7) / 8) * mpf(0.875)**22 / factorial(22) * 1.04) / mp.exp(-mpf(7) / 8 - mpf(1) / 2048)
missing = (1 - mpf(int(ROUND[-1])) / 2**128) * mp.exp(mpf(7) / 16) + 2 * mp.nsum(lambda v: mp.exp(-(v - mpf(1) / 2)**2 / 512), [225, mp.inf]) / N16
d_round = (A - 0.5) / (A - 1) * (A * (2 * mpf(2)**-62.7)**2 * 1.001 - mp.log(1 - missing))
count = lambda r, x: max(mp.log(r * (1 + y)**A / (1 - (1 - r) * (1 - r * y / (1 - r))**A)) / (A - 1) for y in (x, -x))  # a count of tries at the rate r (1 +- x) against r
counts = 2816 * count(mp.exp(mpf(-7) / 16), mpf(2)**-62.7 + 2 * missing)
print(f"   the coin of the rounding within a share {lg(keep_err)}, where 2^-62.7 is asked; the table lacks {lg(missing)}; 2,816 values cost {lg(2816 * d_round)} and their counts of tries {lg(counts)}")
print(f"   the count of tries for the radius costs {lg(count(mpf(1) / 32, d_rho))}; control, a rate that is off by the share 2^-40: {lg(count(mpf(1) / 32, mpf(2)**-40))}")
assert keep_err < 2**-62.7 and d_rho + count(mpf(1) / 32, d_rho) < 2**-93 and d_hat < 2**-86.8
sampled = {m[1]: 2.0**float(m[2]) for m in re.finditer(r"^(\w+ \d+ \d+ \d+) \|.*\| 2\^(-[\d.]+) \|", (HERE / "shared_fixed_nonce.out").read_text(), re.M)}
smooth, width = sqrt((log(2 * 2816) + 176 * log(2)) / pi), sqrt(2 * pi / (16.0**-2 + 1200.0**-2))


def centre_error(s1, omega, g, bits=96, show=False):
    k = sqrt(sqrt(127) / 44.76) * B  # kappa at a root is at most this
    rel = (128 * bi / 7 * 2.0**-120 + 2.0**-96) / float(UNIT / 2**10) * 1.01 + 2.0**-119 + k * 2.0**-96
    ratio = 2.0**20 * (511 + 128 * B * B / 49) * 2.0**-120 + 2.01 * rel + 2 * 2.0**-96
    root = ratio / omega + 2.0**-96
    spread = 255 * (2.0**-bits + 2.0**-101)
    reach = 13 * sqrt(2816)
    terms = [s1 * g, s1 * (TOP + 0.01) * (rel + k * spread), s1 * reach * (root + 2.01 * rel + k * k * (2.0**-95 + spread)), s1 * 2**10.01 * 32 * 2.0**-96,
             s1 * k * 16 * u, sqrt(2816) * 2.0**-64]
    return (terms + [rel, ratio, root, rel + k * spread, terms[2] / s1 / reach]) if show else sum(terms)


print("   g, inverse, phi, w, pull, last cut; at a root: inverse, ratio, root; after the way back: inverse, Gamma phi: " + ", ".join(map(lg, centre_error(2**16.02, 0.1, 2.0**-63, show=True))))
worst = 0
for name, (b, _, _, first, second_) in ROWS.items():
    a = int(name.split()[3])
    s1, s2 = sqrt(first**2 // a), sqrt(second_**2 // a - 5592406)
    omega = max(1200 / s2, sqrt(32) * 1183 / s1)
    e2 = centre_error(s1, omega, 2.0**-63)
    d2 = (2 * A - 1) * e2**2 / 512
    total = 2**-86.8 + 2**-93 + (sampled[name] + 2816 * d_round + counts + d2 + 2.0**-173.9 + 2.0**-108.9) / (1 - 2.0**-12) + d_score
    worst = max(worst, total)
    print(f"   {name} | {s1 / s2:.3f} | {omega:.3f} | {lg(e2)} | {lg(sampled[name])}, {lg(d2)} | {lg(total)} | {float(QA * a * total):.4f} | {float(QA * a * total) / log(2) + 192 / A:.3f}")
    assert s1 / s2 * smooth < width and b <= B and omega > 0.1 and s1 < 2**16.1 and centre_error(s1, omega, 0) < 2.0**-58
print(f"   worst {lg(worst)}; the widths allow a ratio up to {width / smooth:.3f}; control, 64 bits for the inverse of kappa and phi: the centre costs {lg((2 * A - 1) * centre_error(2**16, 0.1, 0, 64)**2 / 512)}")
assert worst < 2.0**-81.6 and (2**-81.8 + 2**-87.8 + 2**-97.9 + 2**-99 + 2**-108.9) / (1 - 2**-12) + 2**-86.8 + 2**-93 + 2**-86.7 < 2**-81.6


def words(row, first=128, second=32):
    """Each value that a build on words of 64, 128 and 256 bits forms from a rest within first D and second D, with the bits that it may take."""
    _, _, n, _, a, *_ = row
    g, (s, v, z, beta), (var, reserve, b) = n - a + 1, keys.RAMP[n, a], keys.widths(row)
    L = lcm(*range(1, min(g, a) + 1))
    D, count, dev = L << 10, lambda k: comb(a - 1, k - 1) * comb(n - a, g - k), lambda x: 13 * sqrt(keys.steps(x)[0])
    weight = {k: (Fraction(1, k) - x) * 2**20 for k, x in keys.left(n, a).items()}
    part = 1280 * first**2 / var[0], 1536 * second**2 / var[1]
    gamma = (256 * sum(part) + 2**-100) * 2.0**120
    goal = sqrt(gamma * (float(UNIT)**2 / (1 - reserve) + 1) / 2**56) + 1
    kappa, square = goal / 2**32 + 130, 255 * 2.0**36
    hint = [1280 * first * D * 13 * sqrt(var[0]), 1536 * second * D * 13 * sqrt(var[1])]
    pull = 2**10 * (TOP + 13 * sqrt(2816)) * 2.0**80 * 1.001
    return {"L times the weighted sum of estimates": (L * (dev(v) * sum(count(k) * w for k, w in weight.items()) + dev(z) * comb(n - 1, s - 1) * max(beta)), 63),
            "a share times D": (dev(v) * sum(count(k) * L / k for k in weight), 63), "a coefficient of the rest": (first * D, 31),
            "a part of F_0": (max(part) * 2.0**120, 120), "F_0": (sum(part) * 2.0**120, 127), "G": (gamma, 127), "a sum in Roots(F)": (gamma * 2.0**120 * 257 / 256, 255),
            "the square of goal": (goal**2, 127), "kappa before its test": (kappa, 63), "a sum in Back(goal)": (129 * goal * 2.0**120, 255), "kappa^2": (square, 63),
            "the left side of line 4": (4476**2 * 255 * square**2, 127), "the right side": ((100 * max(b * b, 49 * square))**2, 127),
            "X^T n0": (max(hint), 63), "D V": (D * max(var), 62), "its dividend": (max(hint) * 2.0**48, 124), "w": (sum(x / D / y for x, y in zip(hint, var)) * 2.0**96, 116),
            "phi": (2.0**116 / (1 + sqrt(reserve)), 116), "pull": (pull, 100), "the rest times 26 bits of pull": (256 * first * D * 2.0**26, 63),
            "the rest times pull": (D * sqrt(var[0]) * pull / 2**10, 127), "a factor times v_t": (2.0**121 * 1.001, 127), "<v_t, y>": ((2 * 7.07 * sqrt(129) * 2**28 + 1) * 2.0**81, 127),
            "<kc, g_0>": (b * TOP * 2.0**80, 127), "radius times psi": (HIGH[-1] * b * 2**24 * 1.001 * 8200, 127)}


print("F. Narrower words, on the ramp rows, for a rest within 128 D and 32 D and kappa within 2^18: the largest size; the bits allowed")
ramps = [r for r in keys.ROWS if r[0] == "ramp"]
sizes = [words(r) for r in ramps]
print("   " + ", ".join(f"{k} {lg(max(x[k][0] for x in sizes))}; {m}" for k, (_, m) in sizes[0].items()))
room = min(min(c * 2**10 / sqrt(x) for c, x in zip((128, 32), keys.rest_variance(r[2], r[4]))) for r in ramps)
over = [k for k, (x, m) in words(ramps[-1], 256).items() if x >= 2.0**m]
print(f"   the two ranges lie {room:.1f} deviations of a rest out or more; control, a range of 256 D at 17 of 25 passes its word in: {', '.join(over)}")
assert all(x < 2.0**m for s in sizes for x, m in s.values()) and room > 12 and over

print("G. Doubles that propose a public value, with e = 2^-53 for each operation")
e, t0, ln2 = 2.0**-53, (sqrt(2) - 1) / (sqrt(2) + 1), log(2)
square = 2 * (e + 2 * t0**19 / 19 / (1 - t0 * t0) + 8 * e * ln2 / 2 + 3 * e * 36.5 * ln2)  # the word, the cut series, its roundings, and the multiple of ln 2
turn = 2 * e * pi / 4 + (pi / 4)**16 / factorial(16) + 8 * e  # the angle, the cut series and its roundings
by_r, flat = (2 * 2**-42.2 + square) * (1 + 2.0**-22), 7.07 * (2**-44.78 + turn + 3 * e) + 1.5 * 2.0**-48
factor = max((m + 1) * e * 2.0**61 * 1.001 / w + 4 * e * 2.0**61 * 1.001 / w for m in lengths for w in [least(m) * 2**25 - sqrt(m) / 2])
print(f"   the square of a radius errs by {lg(square)}, cosine and sine by {lg(turn)}; doubles and program differ by {lg(by_r)} / r + {lg(flat)}, against 2^-40 (1 + 1 / r)")
print(f"   a factor of a reflection errs by {lg(factor)}, against 2^-11; control, singles in place of doubles: {lg(factor * 2**29)}")
assert max(by_r, flat) < 2.0**-41 and factor < 2.0**-12
