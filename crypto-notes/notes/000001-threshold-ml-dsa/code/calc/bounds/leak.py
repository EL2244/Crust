"""Numbers for ideas/walls/leaks-and-counts.md and proofs/lower-bounds/leak.md: how long a key lasts if responses are shown.

Run:  python3 leak.py              prints the tables and checks each printed figure
      python3 leak.py --controls   changes constants of the model; each check must then fail

ML-DSA-65: s1 has 1,280 coefficients and s2 has 1,536, each of size at most 4, and a challenge has 49 signs.
The cost of a lattice problem is taken from one published formula, the primal estimate of Alkim, Ducas, Poeppelmann and
Schwabe (Usenix Security 2016, section 6.3), with the blocks scaled to one deviation as in Bai and Galbraith (ACISP 2014).
"""
import sys
from math import comb, e, erfc, exp, log, log2, pi, sqrt

import numpy as np
from scipy.special import erfc as erfc_all

CONTROLS = "--controls" in sys.argv
Q, N1, N2 = 8380417, 1280, 1536
TAU, ETA, G1, G2, OMEGA, T0 = (39, 5, 2**19 + 60000, 300000, 50, 7000) if CONTROLS else (49, 4, 2**19, 261888, 55, 8192)
LNQ = log(Q) * (1.03 if CONTROLS else 1)
failed, count = [], 0


def check(name, holds):
    global count
    count += 1
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        failed.append(name)


# ---- 1. The rounded mean (Lean: averaging, insiders, anyNonce) ----
def below(v, s, b):
    return 8 * v + 16 * TAU * s * s + 2 * TAU * (b + TAU * s)


def fails(n, attempts, v, s, b):
    return 2 * n * exp(-TAU * attempts / below(v, s, b))


def half(n, v, s, b):
    """log2 of the attempts at which the proved chance of failure is 1/2."""
    return log2(log(4 * n) * below(v, s, b) / TAU)


print("1. Attempts until the rounded mean is right with chance 1/2 (proved bound, log2)")
STOCK = (2 * G1 * G1 + 1) / 6
LOW = G2 * G2 / 3
rows = [("s2, width 24,500, w open", N2, 24500**2, ETA, 2**18, 29.7), ("s2, width 10,500, w open", N2, 10500**2, ETA, 2**17, 27.2),
        ("s1, width 124,000, from z alone", N1, 124000**2, ETA, 2**21, 34.3),
        ("s2 - t0, uniform low bits, w hidden", N2, LOW, ETA + T0 // 2, G2, 35.0),
        ("s1, two uniform pieces of size gamma1/2", N1, G1 * G1 / 6, ETA, G1, 35.9),
        ("s2 - t0 in one pass, width 24,500", N2, 24500**2, ETA + T0 // 2, 2**18, 31.6),
        ("the same, 16 insiders of 17", N2, 24500**2 / 17, ETA + T0 // 2, 12 * 24500 / sqrt(17), 31.2),
        ("s1, stock uniform nonce", N1, STOCK, ETA, G1, 36.9)]
for name, n, v, s, b, printed in rows:
    check(f"{name}: 2^{half(n, v, s, b):.2f}, printed 2^{printed}", round(half(n, v, s, b), 1) == printed)
anyn = log2(log(4 * N1) * 8 * (G1 + 2 * TAU * ETA + 1) ** 2 / TAU)
check(f"s1, any nonces, clipped: 2^{anyn:.2f} / g^2, printed 2^38.5", round(anyn, 1) == 38.5)
slope = (G1 + TAU * ETA + 1) / ((Q - 1) / 2 - G1 - TAU * ETA - 1)
check(f"a cut that falls from K to 0 at q/2 has slope {slope:.4f}, printed at most 0.144, and 0.126", 0.143 < slope <= 0.144 and 0.144 / 1.144 < 0.126)
big = ETA + T0 // 2
first = log2(2 * N2) - 2**21 * 64**2 * TAU / (2 * (24500**2 + 2 * TAU * big**2) + 64 * TAU * (2**18 + TAU * big)) / log(2)
both = [log2(2**21 + 2 ** half(N2, 24500**2 / t, 65, b)) for t, b in ((1, 2**18), (17, 12 * 24500 / sqrt(17)))]
check(f"two passes: the first fails with chance 2^{first:.0f}, totals 2^{both[0]:.2f} and 2^{both[1]:.2f}; printed below 2^-80, 29.7, 25.7",
      first < -80 and [round(x, 1) for x in both] == [29.7, 25.7])
ins = {t: half(N2, 24500**2 / t, ETA, 12 * 24500 / sqrt(t)) for t in (3, 7, 17, 67)}
print("   insiders at width 24,500, pieces within 12 deviations: " + ", ".join(f"2^{ins[t]:.1f} at T = {t}" for t in ins))
check("28.1, 26.9, 25.6, 23.7 at T = 3, 7, 17, 67", [round(ins[t], 1) for t in ins] == [28.1, 26.9, 25.6, 23.7])
lean = [fails(N2, 2**30, 24500**2, ETA, 2**18), fails(N2, 2**31 / 100, 24500**2 / 100, ETA, 2**18),
        fails(N1, 2**37, STOCK, ETA, G1), 2 * N1 * exp(-TAU * 2**39 / (8 * (G1 + 2 * TAU * ETA + 1) ** 2))]
print("   the four corollaries: " + ", ".join(f"{x:.4f}" for x in lean))
check("0.057, 0.002, 0.262, 0.012, below 1/16, 1/256, 1/3, 1/64", [round(x, 3) for x in lean] == [0.057, 0.002, 0.262, 0.012])
wide = lambda s: 2 * (G1 + 3 * TAU * s + 1) ** 2
ends = [max(s for s in range(9000) if wide(s) <= 2**k) for k in (40, 41)]
check(f"wider keys, any nonces: 2^40 and 2^41 reach the sizes {ends}, printed 1,477 and 3,566", ends == [1477, 3566])
base = 16 if CONTROLS else 12.8  # the base draw of Nilas and Flurry; Whiteout's width 64 is five times it
sizes = [(5 * base, 1477, N1), (base * sqrt(50 * 17), 3500, N1), (base * sqrt(50 * 25), 3500, N1), (5 * base, 500, N2),
         (base * 17, 1800, N2), (base * sqrt(10 * 25), 1800, N2), (base * sqrt(17), 500, N2),
         (base * sqrt(10 * 9), 980, N2)]
worst = max(log2(n * erfc(s / d / sqrt(2))) for d, s, n in sizes)
check(f"Gaussian keys of Whiteout, Nilas and Flurry pass the printed sizes with chance at most 2^{worst:.1f}, printed below 2^-36", worst < -36)
one = log2(2 * (5943 + 64) ** 2 + 2 * ((12 if CONTROLS else 10) * 1800 + 64) ** 2)
check(f"insiders at width 5,943 against a whole key of size 1,800: 2^{one:.2f}, printed 2^29.4", round(one, 1) == 29.4)
nine = log2(2 * (5943 + 64) ** 2 + 2 * ((12 if CONTROLS else 10) * 980 + 64) ** 2)
check(f"insiders at width 5,943 who miss a part of size 980: 2^{nine:.2f}, printed under 2^28", nine < 28)
tail = log2(2**30 * N2 * 2) - (G1 / 2) ** 2 / (2 * 24500**2) / log(2)
check(f"a Gaussian nonce of width 24,500 passes 2^18 in 2^30 attempts with chance 2^{tail:.0f}, printed 2^-41", round(tail) == -41)
rank = log2(256 * sum(exp((i - 6) * LNQ) for i in range(5)))
check(f"A lacks full column rank at some root with chance 2^{rank:.0f}, printed 2^-38", round(rank) == -38)
minor = log2(256 * sum(exp((i - 5) * LNQ) for i in range(5)))
check(f"five chosen rows are singular at some root with chance 2^{minor:.0f}, printed 2^-15", round(minor) == -15)
rng = np.random.default_rng(2)
roots = np.exp(1j * pi * np.outer(np.arange(256), 2 * np.arange(128) + 1) / 256)
gram = np.zeros(128)
for _ in range(3000):  # a rule that keeps, of k challenges, the one least at the first root
    k = 128 if CONTROLS else 256
    places, signs = np.argsort(rng.random((k, 256)), axis=1)[:, :TAU], rng.choice([-1.0, 1.0], (k, TAU))
    j = np.argmin(np.abs((signs * roots[places, 0]).sum(axis=1)))
    gram += np.abs(signs[j] @ roots[places[j]]) ** 2 / TAU / 3000
check(f"a rule on 256 challenges raises kappa by {np.mean(1 / gram):.1f} and lowers the geometric mean to"
      f" {np.exp(np.mean(np.log(gram))):.2f}; printed 3.0 and 0.96",
      abs(np.mean(1 / gram) - 3.0) < 0.15 and abs(np.exp(np.mean(np.log(gram))) - 0.96) < 0.01)


def gaussian_half(width, polys):
    """log2 of the attempts at which a Gaussian error of deviation width/sqrt(tau Q) leaves 5 of 6 (or all 6) elements right."""
    lo, hi = 10.0, 45.0
    for _ in range(60):
        mid = (lo + hi) / 2
        p = (1 - erfc(0.5 * sqrt(TAU * 2**mid / 2) / width) * 8 / 9) ** 256  # a guess beyond 4 is cut back to 4
        lo, hi = (lo, mid) if p**6 + (6 * p**5 * (1 - p) if polys == 5 else 0) >= 0.5 else (mid, hi)
    return hi


model = {t: gaussian_half(10500 / sqrt(t), 5) for t in (1, 3, 7, 17, 67)}
print("   Gaussian model of the experiment (width 10,500, five elements of six right): "
      + ", ".join(f"2^{model[t]:.1f} at T = {t}" for t in model))
check("26.5, 24.9, 23.7, 22.4, 20.4 at T = 1, 3, 7, 17, 67", [round(model[t], 1) for t in model] == [26.5, 24.9, 23.7, 22.4, 20.4])
gap = half(N2, 24500**2, ETA, 2**18) - gaussian_half(20000 if CONTROLS else 24500, 6)
check(f"the proved count lies {gap:.1f} bit above the Gaussian model's median for all of s2, printed 0.5", round(gap, 1) == 0.5)

# ---- 2. What passes the verifier ----
print("\n2. Pass rates of Gaussian nonces")
z_ok = (1 - erfc((G1 - TAU * ETA) / (124000 * sqrt(2)))) ** N1
check(f"z of width 124,000 passes the norm bound with chance {z_ok:.3f}, printed 0.97", round(z_ok, 2) == 0.97)
ct0 = sqrt(TAU * T0 * T0 / 12)
check(f"c t0 has deviation {ct0:.0f}, printed 16,600", round(ct0, -2) == 16600)
STEP, SIZE = 1 / 512, 2**17
GRID = (np.arange(20000) + 0.5) / 20000


def hints_pass(width, candidates):
    """The chance of at most omega hints when the whole error z' - c t0 is Gaussian of this width, and the commitment with
    the least expected number of hints is taken among candidates with independent uniform low bits."""
    p = erfc_all(GRID * G2 / (width * sqrt(2))) / 2
    mass = np.bincount(np.rint(p / STEP).astype(int), minlength=SIZE) / len(p)
    values = np.arange(SIZE) * STEP
    total, last, before = 0.0, 0.0, None
    for tilt in np.arange(4.0, -1.55, -0.05):  # the sum of N2 chances near the mean that this tilt gives
        w = mass * np.exp(-tilt * values * (mass > 0))
        norm = w.sum()
        mean, second = (w * values).sum() / norm, (w * values**2).sum() / norm
        spread = np.fft.irfft(np.fft.rfft(w / norm) ** N2, SIZE)
        cut = int(N2 * mean / STEP)
        lower = tilt >= 0
        part = slice(0, cut + 1) if lower else slice(cut + 1, SIZE)
        side = float((np.clip(spread[part], 0, None) * np.exp(np.minimum(tilt * values[part] + N2 * log(norm), 0))).sum())
        least = 1 - exp(candidates * log(max(1 - side if lower else side, 1e-300)))
        h, b = N2 * mean, second / mean  # a binomial count with the same mean and variance
        n = round(h / b)
        now = sum(comb(n, k) * (h / n) ** k * (1 - h / n) ** (n - k) for k in range(OMEGA + 1))
        total += (least - last) * (now if before is None else (before + now) / 2)  # both ends of the slice
        last, before = least, now
    return total


plain = hints_pass(sqrt(10500**2 + ct0**2), 1)
check(f"width 10,500 beside c t0 passes the hint limit with chance {plain:.3f}, printed 0.92", round(plain, 2) == 0.92)
check(f"both bounds: {plain * z_ok:.3f}, within 0.01 of the 89% that leak-demo measured", abs(plain * z_ok - 0.89) < 0.01)
table = {(w, k): hints_pass(w, 2**k) for w in (19600, 24500, 27000, sqrt(24500**2 + ct0**2)) for k in (0, 13, 21)}
for w in sorted({w for w, _ in table}):
    print(f"   whole error {w:.0f}: " + ", ".join(f"{table[w, k]:.2f} with 2^{k} candidates" for k in (0, 13, 21)))
wide = max(w for w, _ in table)
check("a nonce of width 24,500 beside c t0 passes with 0.04, 0.59, 0.83 at 1, 2^13, 2^21 candidates",
      [round(table[wide, k], 2) for k in (0, 13, 21)] == [0.04, 0.59, 0.83])
reach = max((w for w in range(27000, 29500, 500) if hints_pass(w, 2**21) >= 0.92), default=27000)
check(f"2^21 candidates keep a pass rate of 0.92 up to a whole error of {reach}, a nonce of {sqrt(reach**2 - ct0**2):.0f}"
      " beside c t0; printed 28,000 and 23,000", round(reach, -3) == 28000 and round(sqrt(reach**2 - ct0**2), -3) == 23000)
rng = np.random.default_rng(1)
hits, width = 0, wide
for _ in range(3000):
    low = rng.uniform(-G2, G2, (32, N2))
    best = low[np.argmin(erfc_all((G2 - np.abs(low)) / (width * sqrt(2))).sum(axis=1))]
    hits += (np.abs(best + rng.normal(0, width, N2)) > G2).sum() <= OMEGA
check(f"sampled, 32 candidates: {hits / 3000:.2f} against the model's {hints_pass(wide, 32):.2f}, printed 0.22",
      abs(hits / 3000 - 0.22) < 0.025 and round(hints_pass(wide, 32), 2) == 0.22)


# ---- 3. The close-estimate curve ----
def room(b, r1, r2):
    """The primal estimate's margin at block size b. The attacker keeps n1 coordinates of deviation r1 and n2 of deviation
    r2, all of one block and part of the other, and scales both to deviation 1."""
    slope = log((pi * b) ** (1 / b) * b / (2 * pi * e)) / (2 * (b - 1))
    kept = [(N1, m) for m in range(200, N2 + 1)] + [(n, N2) for n in range(0, N1)]
    return max((2 * b - d - 1) * slope + ((d - 1 - N1) * LNQ - n1 * log(r1) - n2 * log(r2) - log(min(r1, r2))) / d
               for n1, n2 in kept for d in [n1 + n2 + 1]) - log(b) / 2


print("\n3. The close-estimate curve")
KEY = sqrt(ETA * (ETA + 1) / 3)
level = next(b for b in range(400, 900) if room(b, KEY, KEY) >= 0)
check(f"a stock key needs block size {level}; the Dilithium specification prints 624", level == 624)


def on_ray(ratio):
    """The point (r1, r2) of the curve with r1 / r2 = ratio."""
    lo, hi = 0.05, 200.0
    for _ in range(40):
        mid = sqrt(lo * hi)
        lo, hi = (mid, hi) if room(624, ratio * mid, mid) >= 0 else (lo, mid)
    return ratio * lo, lo


def r1_at(r2):
    lo, hi = 0.05, 200.0
    for _ in range(40):
        mid = sqrt(lo * hi)
        lo, hi = (mid, hi) if room(624, mid, r2) >= 0 else (lo, mid)
    return lo


curve = [(r2, r1_at(r2)) for r2 in (1, 1.41, 2, 2.58, 4, 8, 16)]
print("   (r2, r1): " + ", ".join(f"({a}, {b:.2f})" for a, b in curve))
PRINTED = [11.35, 6.37, 3.74, 2.61, 1.65, 0.84, 0.46]
check("the printed points", all(abs(b / p - 1) < 0.01 for (_, b), p in zip(curve, PRINTED)))
fine = [(r2, r1_at(r2)) for r2 in (2 ** (i / 8) for i in range(-4, 41))]
slopes = [(log(b[1]) - log(a[1])) / (log(b[0]) - log(a[0])) for a, b in zip(fine, fine[1:])]
check(f"slopes in logarithms rise from {slopes[0]:.2f} to {slopes[-1]:.2f}, printed -2.0 to -0.7",
      all(y > x - 1e-6 for x, y in zip(slopes, slopes[1:])) and (round(slopes[0], 2), round(slopes[-1], 2)) == (-2.01, -0.74))
for s1, s2, printed in [(124000, 24500, 0.0204), (124000, 10500, 0.0346)]:
    b0 = min(sqrt(TAU * (N1 * r1 * r1 / s1**2 + N2 * r2 * r2 / s2**2)) for r2, r1 in fine)
    check(f"b0 at ({s1}, {s2}) is {b0:.4f}, printed {printed}", round(b0, 4) == printed)


def estimate(v1, v2):
    """log2 of the attempts at which mean squares (v1, v2)/(tau Q), raised by 4/3 for a chance of 1/4, meet the curve."""
    r1, r2 = on_ray(sqrt(v1 / v2))
    return log2(4 / 3 * v2 / (TAU * r2 * r2)), r1, r2


print("\n4. Attempts until the key is as cheap as a fresh one, with chance 1/4 (heuristic, log2)")
c = 2 * TAU * ETA**2
cases = [("w open, 124,000 and 24,500", 124000**2 + c, 24500**2 + c, 23.1), ("w open, 124,000 and 10,500", 124000**2 + c, 10500**2 + c, 21.6),
         ("the same first pair, 16 insiders of 17", 124000**2 / 17 + c, 24500**2 / 17 + c, 19.0),
         ("w hidden, 124,000 and uniform low bits", 124000**2 + c, LOW + 2 * TAU * (ETA + T0 // 2) ** 2, 26.2),
         ("w hidden, 16 insiders of 17", 124000**2 / 17 + c, LOW + 2 * TAU * (ETA + T0 // 2) ** 2, 24.2)]
for name, v1, v2, printed in cases:
    x, r1, r2 = estimate(v1, v2)
    check(f"{name}: 2^{x:.2f} at (r2, r1) = ({r2:.2f}, {r1:.2f}), printed 2^{printed}", round(x, 1) == printed)

print("\n5. Answer or abort: the bounds of MSIS")
b1, b2 = 2 * (G1 - TAU * ETA - 1), 4 * G2 + 2
wider = (b1 + 2 * TAU * ETA, b2 + 2 * TAU * (ETA + T0 // 2))
check(f"{b1}, {b2}; with a stock key {wider[0]}, {wider[1]} = {wider[1] / Q:.3f} q",
      (b1, b2) + wider == (1048182, 1047554, 1048574, 1449354) and round(wider[1] / Q, 3) == 0.173)

D = 2300
j0 = 256 - int(128 * log(256 * D * D) / LNQ)
none = log2(sum(comb(256, j) * 2.0 ** (j * (11 * log(2 * D + 1) - 6 * LNQ) / log(2)) for j in range(j0, 200)))
check(f"a kernel vector of size at most {D} exists with chance 2^{none:.1f} (from {j0} roots on), printed 2^-131 and 88",
      -132 < none < -131 and j0 == 88)

print("\n6. Refresh: epochs until a mobile adversary rounds to the key with chance 1/2 (shares within 7 deviations)")
epochs = {(t, r): (8 * r * r + 4 * 7 * r) * log(4 * N2) / (1 - 1 / t) ** 2 * TAU / 49 for t in (2, 5) for r in (3, 10, 100)}
print("   " + ", ".join(f"{epochs[k]:.0f} at T = {k[0]}, deviation {k[1]}" for k in epochs))
check("5,400; 38,000; 2.9 million at T = 2, and 2,100; 15,000; 1.1 million at T = 5",
      [float(f"{x:.1e}") for x in epochs.values()] == [5.4e3, 3.8e4, 2.9e6, 2.1e3, 1.5e4, 1.1e6])
even = on_ray(1)[0]
cheap = 4 / 3 * (10 * 5 / 4 / even) ** 2
check(f"on the heuristic, shares of deviation 10 at T = 5 last {cheap:.0f} epochs, printed 31", round(cheap) == 31)

print("\n7. Reused tokens: the verifier's bound on z, and least squares on both responses")
BZ = (G1 - TAU * 4) / 124000  # the bound gamma_1 - beta in deviations of 124,000
drop = 1 - (1 - erfc_all(BZ / sqrt(2))) ** N1  # correlated pairs drop less often than independent ones (Sidak's inequality)
gain = {x: (1 - x * x) / 2 for x in (0.5, 0.9)}  # information 2 chi^2 / (1 - chi^2) per pair against chi^2
check(f"the bound on z drops {100 * drop:.1f}% of responses and at most {100 * (1 - (1 - drop) ** 2):.1f}% of pairs, printed 3.0 and 5.9; "
      f"least squares on both responses needs {gain[0.5]:.3f} and {gain[0.9]:.3f} times as many pairs, printed 0.38 and 0.095",
      (round(100 * drop, 1), round(100 * (1 - (1 - drop) ** 2), 1)) == (3.0, 5.9) and (round(gain[0.5], 2), round(gain[0.9], 3)) == (0.38, 0.095))


def z1_bias(a, d, chi, n=20000):
    """Mean of z1 less a, on one coordinate, given that both responses lie in the box (Gaussian of part (c))."""
    z = np.linspace(-BZ, BZ, n + 1)
    s = sqrt(1 - chi * chi)
    m = d + chi * (z - a)
    f = np.exp(-(z - a) ** 2 / 2) * (0.5 * erfc_all((m - BZ) / (s * sqrt(2))) - 0.5 * erfc_all((m + BZ) / (s * sqrt(2))))
    return float(np.trapezoid(f * z, z) / np.trapezoid(f, z)) - a


small = 196 / 124000  # the largest coordinate of c s, in deviations
ls = [(-z1_bias(small * x, 0, x) / (small * x), -z1_bias(0, small * x, x) / (small * x)) for x in np.linspace(0.01, 0.99, 99)]
l1, l2 = max(u for u, _ in ls), max(v for _, v in ls)
print(f"   l1 = {l1:.2e}, l2 = {l2:.2e}; cross term at most {l2 * 196:.3f}; margin {0.5 - l2 * 196 - 4 * l1:.3f}")
margin = 0.5 - l2 * 196 - 4 * l1
check("l1 at most 4.5e-4 and l2 at most 3.3e-4, the cross term at most 0.065 and the margin at least 0.434",
      4.4e-4 <= l1 <= 4.5e-4 and 3e-4 <= l2 <= 3.3e-4 and 0.06 <= l2 * 196 <= 0.065 and 0.434 <= margin <= 0.44)
check(f"with that margin the count grows by the factor {(0.5 / margin) ** 2:.2f}, at most a third", 1.3 <= (0.5 / margin) ** 2 <= 4 / 3)

# ---- 8. A public accept rule on flooded responses (Proposition 10) ----
print("\n8. A public accept rule that keeps a share 1 - theta of the information passes at most exp(-(n/2)(-theta - ln(1 - theta)))")
n_flood, theta = (1536 if CONTROLS else 1280), 0.1
cap = exp(-(n_flood / 2) * (-theta - log(1 - theta)))
print(f"   n = {n_flood}, theta = {theta}: pass rate at most {cap:.4f}")
check("a tenth of the information hidden over the 1,280 coefficients of z: at most 3.3% pass", 0.032 <= cap < 0.033)

print(f"\n{count - len(failed)} of {count} checks hold")
sys.exit(0 if len(failed) == (count if CONTROLS else 0) else 1)
