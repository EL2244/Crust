"""Numbers for proofs/lower-bounds/reject-counts.md: counts at free widths, the bytes of an attempt, boxes under public windows.

Run:  python3 reject-counts.py              prints the counts and checks them against the file
      python3 reject-counts.py --controls   widens the verifier's box, allows a larger error and a likelier residue; each check must then fail

Every count is a lower bound, rounded down in the file. The counts for a cap that stops at Q passes are in reject-gap-priced.py.
"""
import heapq
import sys
from fractions import Fraction
from math import comb, exp, factorial, floor, log, log2, pi, sqrt

import numpy as np
from scipy.stats import binom

from _gap_bounds import cuts, psi_squared
from _gap_weights import WEIGHTS as SHAPES, bound as theorem_14, weight
from _refusals import BOX, N1, N2, Q, TAU, box, crossing, discount, hints, on_line, shift, tangent, widest

CONTROLS = "--controls" in sys.argv
B, EPS, RESIDUE, NARROW = (600000, 2.0 ** -52, 2.0 ** -9, 200) if CONTROLS else (BOX, 2.0 ** -64, 2.0 ** -14, 330)
KS = np.array(cuts(4.5))
V, L = (KS + 1 / KS) * sqrt(2 * pi) * np.exp(KS * KS / 2), KS + KS / (KS * KS + 2)
PSI = np.array([sqrt(psi_squared(float(k))) for k in KS])
FINE = np.arange(6, 9.5, 0.005)                                  # finer cut-offs for the bounds that need no psi
VF, LF = (FINE + 1 / FINE) * sqrt(2 * pi) * np.exp(FINE * FINE / 2), FINE + FINE / (FINE * FINE + 2)
failed, count, at_17 = [], 0, {}


def check(name, x, printed, room=1.03):
    global count
    count += 1
    holds = printed <= x < room * printed
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        failed.append(name)


def free(t, first, second, eps=EPS, budget=0, q=2.0 ** 64):
    """ln(1/p) by the theorem of reject-gauss.md, or by Theorem 13 of reject-gap.md with a budget of hints over q responses."""
    b = (np.sqrt(discount() * t) * shift(first, second)).max()
    x = sqrt(eps) * (1 + np.sqrt(V)) + sqrt(budget / (4 * q)) * (1 + PSI)
    return (t * (np.minimum(2, L * b) + 2 * np.log(np.maximum(1 - x, 1e-300)))).max()


def plain(t, first, second):
    """ln(1/p) for local tests in honest play (reject-gauss.md) and for protocols that only send messages (reject-talk.md)."""
    b = (np.sqrt(discount() * t) * shift(first, second)).max()
    x = sqrt(EPS) * (1 + np.sqrt(VF))
    return (t * (np.minimum(2, LF * b) + np.log(np.maximum(1 - x, 1e-300))) + np.log(np.maximum(1 - t * x, 1e-300))).max()


def checked(t, first, second):
    """ln(1/p) by the theorem of reject-checked.md."""
    x = sqrt(t * EPS) * (1 + np.sqrt(V))
    return max((np.minimum(2 * j, KS * (1 + j / (KS * KS + j)) ** (1 / j) * (np.sqrt(discount(j, t)) * shift(first, second)).max() * t)
                + 2 * np.log(np.maximum(1 - x, 1e-300))).max() for j in range(2, 9))


def meet(falling, rising, low, high):
    """A point s where min(falling(s), rising(s)) is nearly largest, and that minimum: it bounds max(falling, rising) everywhere."""
    for _ in range(22):
        mid = (low + high) / 2
        low, high = (mid, high) if falling(mid) > rising(mid) else (low, mid)
    return min(falling(low), rising(low)), low


print("1. Any first deviations, second deviations of geometric mean at most 24,500 (Theorem 4, part 1)")
rows = [("free inputs", lambda t, s: free(t, s, 24500), (39, 520, 10000)),
        ("local tests or messages alone", lambda t, s: plain(t, s, 24500), (39, 520, 10000)),
        ("checked inputs", lambda t, s: checked(t, s, 24500), (3.6, 6.3, 11)),
        ("priced leak, hints and 133 nats", lambda t, s: free(t, s, 24500, 133 * EPS, N1 + N2), (28, 300, 4600)),
        ("priced leak, hints alone", lambda t, s: free(t, s, 24500, EPS, N1 + N2), (32, 370, 6200)),
        ("the same at Q = 2^40", lambda t, s: free(t, s, 24500, EPS * 2.0 ** 24, N1 + N2, 2.0 ** 40), (9.3, 47, 300))]
for name, bound, printed in rows:
    found = [meet(lambda s: bound(t, s), lambda s: box(s, B), 100000, 300000) for t in (9, 13, 17)]
    print(f"   {name:33s} " + ", ".join(f"{exp(v):.4g} (at {s:.0f})" for v, s in found))
    at_17[name, 1] = exp(found[2][0])
    for t, (v, _), p in zip((9, 13, 17), found, printed):
        check(f"{name}, T = {t}: {p:g}", exp(v), p, 1.05)

print("   a simulator that reads t, T = 17, any hard pair for each party, one first deviation, each second deviation at most 24,500")
for theta, adv, s, printed in ((0.1, 2.0 ** -64, 184780, 340), (0.5, 2.0 ** -128, 193555, 6000)):
    shapes = [weight(*z, theta) for z in SHAPES[theta]]

    def reads(r2, r1):
        """Theorem 14 of reject-gap.md at the pair (r2, r1) and deviations s and 24,500, with the shares of the shift as weights."""
        one, two = N1 * TAU * r1 ** 2 / s ** 2, N2 * TAU * r2 ** 2 / 24500 ** 2
        w1, w2 = one / (one + two), two / (one + two)
        gamma = (1 - 2 * TAU * w1 / N1) ** w1 * (1 - 2 * TAU * w2 / N2) ** w2
        return max(theorem_14(w, 17, adv, EPS, sqrt(one + two), gamma, (r1 ** 2 / s ** 2, r2 ** 2 / 24500 ** 2)) for w in shapes)
    low, high = 1 / 1.41, 2.58
    ends = min(reads(0, on_line(low)), reads(high, 0))
    cells = [(reads(low, on_line(high)), low, high)]            # the hard pairs with rho2 in [a, b] lie above (a, on_line(b))
    for _ in range(600):                                        # halve the cell with the least bound
        _, a, b = heapq.heappop(cells)
        for x, y in ((a, sqrt(a * b)), (sqrt(a * b), b)):
            heapq.heappush(cells, (reads(x, on_line(y)), x, y))
    v, a, b = cells[0]
    print(f"   ({theta}, 2^{log2(adv):.0f}) at {s}: refusals {exp(box(s, B)):.5g}, cells {exp(v):.5g} (pair {a:.3f}, {on_line(b):.3f}), ends {exp(ends):.4g}")
    check(f"reads t, ({theta}, 2^{log2(adv):.0f}): {printed}", exp(min(box(s, B), v, ends)), printed, 1.05)

print("2. All eleven deviations free, no steering (Theorem 4, part 2)")
edges = [0.0] + sorted({*np.arange(100000, 230001, 500.0), *np.arange(154000, 168000, 20.0)})
assert CONTROLS or box(edges[-1]) > log(10 ** 6)
with_t0 = [tangent(m, c) for m, c in ((78, 30500), (80, 31000), (81, 31250), (82, 31500))]
without = [tangent(m, c, False) for m, c in ((78, 33500), (80, 34000), (82, 35000))]
for name, bound, lines, printed in (("free inputs", free, with_t0, 5000), ("local tests or messages alone", plain, with_t0, 4900),
                                    ("priced leak, hints alone", lambda t, b, s: free(t, b, s, EPS, N1 + N2), with_t0, 3300),
                                    ("priced leak, hints and 133 nats", lambda t, b, s: free(t, b, s, 133 * EPS, N1 + N2), with_t0, 2600),
                                    ("free inputs, no credit for c t0", free, without, 3000)):
    v, s, a = min(meet(lambda s: bound(17, b, s), lambda s: (box(a, B) if a else 0.0) + hints(s, lines), 5000, 200000) + (a,)
                  for a, b in zip(edges, edges[1:]))
    print(f"   T = 17, {name}: {exp(v):.4g} (near {a:.0f}, {s:.0f})")
    at_17[name, 2] = exp(v)
    check(f"all deviations free, {name}: {printed}", exp(v), printed, 1.04)
print(f"   a polynomial of the second block wider than 220,000 alone refuses all but one attempt in {exp(widest()):.0f}")

rng, sigma = np.random.default_rng(1), 31340.0                   # Lemma 3 against samples of t0, at one width and two challenges
spread = np.zeros(256)
spread[rng.choice(256, TAU, replace=False)] = rng.choice((-1.0, 1.0), TAU)
twist = np.exp(1j * pi * np.arange(256) / 256)
for name, c in (("a random challenge", spread), ("49 neighbouring ones", np.r_[np.ones(TAU), np.zeros(256 - TAU)])):
    t0 = rng.integers(-4095, 4097, (4000, 6, 256))
    v = (np.fft.ifft(np.fft.fft(t0 * twist) * np.fft.fft(c * twist)) / twist).real
    sampled = -log(binom.cdf(55, N2, crossing(sigma, v).sum(axis=(1, 2)) / N2).mean())
    print(f"   ln(1/chance of at most 55 hints) at 31,340, {name}: {sampled:.2f} on samples, {hints(sigma, with_t0):.3f} by Lemma 3")
    check(f"the samples lie above Lemma 3, {name}", sampled - (1 if CONTROLS else 0), hints(sigma, with_t0), 1.06)

print("3. The bytes of an attempt (Theorem 5)")
share = float((15 * Fraction(523776) ** 2 + 523777 ** 2) / Fraction(Q) ** 2)
bits = lambda polys, residue: N2 * log2(1 / share) - 256 * log2(1 + (Q + 1) * residue ** polys / share ** 6)
residue = lambda width: 1 / (width * sqrt(2 * pi)) + 1 / Q
h2 = lambda x: -x * log2(x) - (1 - x) * log2(1 - x)
for polys, chance in ((5, RESIDUE), (4, RESIDUE / 4)):
    print(f"   {polys} polynomials, residues of chance 2^{log2(chance):.0f}: {6144 - bits(polys, chance):.3g} bits under 6,144")
    check(f"{polys} polynomials: 767 B", bits(polys, chance) / 8, 767, 1.002)
for missed, printed in ((55, 718), (80, 701)):
    check(f"{missed} places missed in the mean: {printed} B", (bits(4, RESIDUE / 4) - N2 * (h2(missed / N2) + missed / N2)) / 8, printed, 1.002)
check("width 7,000 gives a residue a chance under the bound", RESIDUE / residue(7000), 1, 1.1)
print(f"   5 polynomials of width {NARROW}: {bits(5, residue(NARROW)):.1f} bits")
check("width 330: 6,029 bits", bits(5, residue(NARROW)), 6029, 1.001)
check("width 330 in a run: 750 B over p", (bits(5, residue(NARROW)) - 10) * (1 - 2 ** -10) ** 2 / 8, 750, 1.002)
check("width 7,000 in a run, under a choice among 2^21 offsets: 750 B over p", (bits(5, RESIDUE) - 52) * (1 - 2 ** -10) ** 2 / 8, 750, 1.02)
at_17["free inputs", 0], at_17["local tests or messages alone", 0] = exp(free(17, 124000, 24500)), exp(plain(17, 124000, 24500))
for key, printed in ((("free inputs", 0), 45), (("local tests or messages alone", 0), 45), (("free inputs", 1), 7.7),
                     (("local tests or messages alone", 1), 7.7), (("free inputs", 2), 3.75), (("local tests or messages alone", 2), 3.7),
                     (("priced leak, hints alone", 1), 4.7), (("priced leak, hints and 133 nats", 1), 3.47),
                     (("priced leak, hints alone", 2), 2.5), (("priced leak, hints and 133 nats", 2), 1.9)):
    size = at_17[key] * 750 / 1e6
    check(f"{key[0]}, {('reference widths', 'part 1', 'part 2')[key[1]]}: {size:.4g} MB, printed {printed}", size, printed, 1.05)

print("4. Boxes under exact simulation at T = 13, any widths (Theorem 3 (5) of reject.md)")
for eta, printed in ((1, 96000), (4, 8.9e17)):
    def log_phi(m, t=13):
        s = Fraction(t, 2) + Fraction(B - 1 + t, 2 * m)                     # the chance that t uniform values on (-m, m] sum within B + t
        inside = 1 if s >= t else 2 * sum((-1) ** k * comb(t, k) * (s - k) ** t for k in range(floor(s) + 1)) / factorial(t) - 1
        return t * log(m / (m + TAU * eta)), log(float(inside))
    grid = list(range(20000, 400001, 20))
    values = [log_phi(m) for m in grid]
    top = max([values[0][0], values[-1][1]] + [b[0] + a[1] for a, b in zip(values, values[1:])])     # the first factor rises in m, the second does not
    print(f"   size {eta}: {exp(-N1 * top):.4g}")
    check(f"13 boxes, size {eta}: {printed:g}", exp(-N1 * top), printed, 1.03)

print(f"\n{count - len(failed)} of {count} checks hold")
sys.exit(0 if len(failed) == (count if CONTROLS else 0) else 1)
