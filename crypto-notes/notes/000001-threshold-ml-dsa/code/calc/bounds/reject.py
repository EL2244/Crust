"""Numbers for ideas/walls/local-nonces.md and proofs/lower-bounds/reject.md: what local nonce pieces cost in attempts.

Run:  python3 reject.py              prints the tables and checks each printed figure
      python3 reject.py --controls   changes constants of the model; each check must then fail

ML-DSA-65: z has 1,280 coefficients, a challenge has 49 signs, and the verifier asks |z| <= B = 524,091.
Sums of uniform integers are counted exactly, by inclusion and exclusion.
"""
import random
import re
import sys
from fractions import Fraction
from itertools import product, takewhile
from math import comb, e, erfc, exp, factorial, lcm, log, log2, pi, sqrt
from pathlib import Path

CONTROLS = "--controls" in sys.argv
SPECS = Path(__file__).resolve().parents[3] / "specs"
N1, N2 = 1280, 1536
TAU, B = (48, 526091) if CONTROLS else (49, 524091)
EPS = 2.0 ** (-56 if CONTROLS else -64)
failed, count = [], 0


def check(name, holds):
    global count
    count += 1
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        failed.append(name)


def near(x, printed, digits):
    """x, rounded to the given number of significant digits, is the printed figure."""
    return float(f"{x:.{digits - 1}e}") == float(f"{printed:.{digits - 1}e}")


# ---- 1. Boxes, exact key-free simulation (Lean: boxExact, boxSquare, boxAnyWidths, fipsIsBest) ----
def at_most(s, ms):
    """Tuples with entry j in 0..ms[j]-1 and sum at most s."""
    t = len(ms)
    if len(set(ms)) == 1:
        return sum((-1) ** k * comb(t, k) * comb(s - k * ms[0] + t, t) for k in range(t + 1) if s - k * ms[0] >= 0)
    total = 0
    for mask in range(1 << t):
        r = s - sum(ms[j] for j in range(t) if mask >> j & 1)
        if r >= 0:
            total += (-1) ** bin(mask).count("1") * comb(r + t, t)
    return total


def log_factor(xs, betas):
    """ln boxFactor for half-widths a_j = x_j + beta_j: inner interval -x_j+1..x_j, and the sum within B."""
    shift, ms = sum(x - 1 for x in xs), [2 * x for x in xs]
    return log(at_most(B + shift, ms) - at_most(-B + shift - 1, ms)) - sum(log(2 * (x + b)) for x, b in zip(xs, betas))


def best_equal(t, beta):
    lo, hi, f = 1, 2 * B, lambda x: log_factor([x] * t, [beta] * t)
    while hi - lo > 40:
        a, b = lo + (hi - lo) // 3, hi - (hi - lo) // 3
        lo, hi = (a, hi) if f(a) < f(b) else (lo, b)
    return max(((f(x), x) for x in range(lo, hi + 1)))


def square(betas):
    return N1 * sum(sqrt(b) for b in betas) ** 2 / (B + sum(betas))


print("1. Boxes, exact simulation, the test on z alone: attempts")
fips = exp(N1 * log_factor([524288 - 4 * TAU], [4 * TAU]))
check("FIPS 204 passes its test on z with chance 0.619", near(fips, 0.619, 3))
print("   T | eta 4: widths add up, best widths, exp(T^1.5/4) | eta 1: widths add up, best widths")
box = {}
for t in [1, 2, 3, 4, 5, 9, 13, 17]:
    (l4, x4), (l1, _) = best_equal(t, 4 * TAU), best_equal(t, TAU)
    box[t] = (exp(square([4 * TAU] * t)), exp(-N1 * l4), exp(square([TAU] * t)), exp(-N1 * l1), l4, x4)
    print(f"  {t:2d} | {box[t][0]:9.3g} {box[t][1]:9.3g} {exp(min(t ** 1.5 / 4, 17.5)):9.3g} | {box[t][2]:9.3g} {box[t][3]:9.3g}")
check("the exponent for widths that add up is 0.48 T^2", near(N1 * 4 * TAU / B, 0.48, 2))
for t, printed in [(2, 6.8), (3, 74), (5, 1.5e5), (9, 6.1e16)]:
    check(f"widths add up, T = {t}: {printed:g}", near(box[t][0], printed, 2))
for t, printed in [(2, 6.8), (3, 68), (4, 1200), (5, 27000), (9, 4.8e10), (17, 1.0e26)]:
    check(f"best widths, T = {t}: {printed:g}", near(box[t][1], printed, 2))
for t, printed in [(5, 15), (9, 830), (17, 2.0e7)]:
    check(f"best widths with ternary parts, T = {t}: {printed:g}", near(box[t][3], printed, 2))
lean = {2: (6.7, 1.6), 3: (67, 2.9), 5: (26500, 14.5), 9: (4.7e10, 820), 17: (1e26, 2e7)}      # lean/LowerBounds/Reject/Counts/Statement.lean
over = [box[t][i] / n - 1 for t, pair in lean.items() for i, n in zip((1, 3), pair)]
check(f"the best equal widths lie {100 * min(over):.1f} to {100 * max(over):.1f}% over the counts in Lean, so within 3%", 0 <= min(over) and max(over) <= 0.03)
check("the exact exponent is 3.4 to 3.6 times T^1.5/4 for T from 5 to 17",
      all(3.4 <= round(log(box[t][1]) / (t ** 1.5 / 4) * (1.1 if CONTROLS else 1), 1) <= 3.6 for t in [5, 9, 13, 17]))
digits = exp(square([3 * TAU, TAU]))
check("a stock key split into base-3 digits, T = 2: 2.44 attempts", near(digits, 2.44, 3))
rng, better = random.Random(7), 0
for t in [3, 5]:
    for k in range(150):
        spread = 0.02 if k % 2 else 0.25
        xs = [int(box[t][5] * (1 + rng.uniform(-spread, spread))) for _ in range(t)]
        better += log_factor(xs, [4 * TAU] * t) > box[t][4] + (-1e-5 if CONTROLS else 1e-12)
check("300 unequal widths at T = 3 and 5 do not beat equal ones", better == 0)


def continuous(t, beta, bound):
    """The best ln factor for equal real widths, by the Irwin-Hall formula."""
    def f(x):
        cdf = lambda s: sum((-1) ** k * comb(t, k) * (s - k) ** t for k in range(t + 1) if s > k) / factorial(t)
        r = Fraction(bound) / (2 * Fraction(x))
        return t * log(x / (x + beta)) + log(cdf(Fraction(t, 2) + r) - cdf(Fraction(t, 2) - r))
    lo, hi = 1.0, 2.0 * bound
    for _ in range(70):
        a, b = lo + (hi - lo) / 3, hi - (hi - lo) / 3
        lo, hi = (a, hi) if f(a) < f(b) else (lo, b)
    return f(lo)


check("the bound for all widths (real, at B + T) is within 1% of the best equal integer widths",
      all(1 <= box[t][i] * exp(N1 * continuous(t, eta * TAU, B + t * (999 if CONTROLS else 1))) < 1.01
          for t in [2, 3, 5, 9, 17] for i, eta in [(1, 4), (3, 1)]))
second = exp(-N2 * log(1 - 4 * TAU / (sqrt(3) * 24500 + 4 * TAU)))
check("a box of deviation 24,500 on the second block costs one party 1,200 attempts", near(second, 1200, 2))

print("\n2. Boxes at statistical distance 2^-64 a response (Lean: boxQuantile, freeInputs)")
ways = [1]
for _ in range(TAU):
    ways = [sum(ways[i - k] for k in range(9) if 0 <= i - k < len(ways)) for i in range(len(ways) + 8)]
tail = lambda b: sum(ways[4 * TAU + b:]) / 9 ** TAU           # chance that one coefficient of c s reaches b
errb = {}
for t in [2, 3, 5]:
    a = (B + 4 * TAU * t) / t
    cost = lambda b: t * (-N1 * log(1 - b / a) + log(1 - (1 + 1 / tail(b)) * 2 * EPS))
    b = max((b for b in range(1, 4 * TAU) if (1 + 1 / tail(b)) * 2 * EPS < 1), key=cost)
    errb[t] = (b, exp(cost(b)))
    print(f"   T = {t}: shift {b} (tail 2^{log2(tail(b)):.1f}), at least {exp(cost(b)):.3g} attempts")
check("the shift to hide falls from 196 to about 140", all(135 <= errb[t][0] <= 145 for t in errb))
for t, printed in [(2, 3.9), (3, 21), (5, 5500)]:
    check(f"T = {t} still needs at least {printed:g} attempts", printed <= errb[t][1] < 1.05 * printed)

print("\n3. Gaussian pieces, error 2^-64 a response")
phi = lambda x: exp(-x * x / 2) / sqrt(2 * pi)
upper = lambda x: erfc(x / sqrt(2)) / 2
curve = [(1, 11.2), (1.41, 6.3), (2, 3.7), (2.58, 2.57), (4, 1.63), (8, 0.83), (16, 0.455)]
length = lambda r2, r1: TAU * (N1 * r1 ** 2 / 124000 ** 2 + N2 * r2 ** 2 / 24500 ** 2)
pts = [(exp(log(p[0]) * (1 - u / 50) + log(q[0]) * u / 50), exp(log(p[1]) * (1 - u / 50) + log(q[1]) * u / 50))
       for p, q in zip(curve, curve[1:]) for u in range(51)]
b0 = sqrt(min(length(*p) for p in pts))
check("b0 = 0.0203, at the point (1.41, 6.3)", near(b0, 0.0203, 3) and abs(b0 ** 2 - length(1.41, 6.3)) < 1e-12)
share = [TAU * 256 * 6.3 ** 2 / 124000 ** 2 / b0 ** 2, TAU * 256 * 1.41 ** 2 / 24500 ** 2 / b0 ** 2]
discount = (1 - 2 * TAU * share[0] / 256) ** (5 * share[0]) * (1 - 2 * TAU * share[1] / 256) ** (6 * share[1])


def free(t, cut=8.0, eps=EPS, b0=b0, discount=discount):
    """ln(1/p) for free inputs, by the closed form of Lean's LowerBounds.Reject.Gauss.lowerBound."""
    gain = sqrt(eps) * (1 + sqrt((cut + 1 / cut) * sqrt(2 * pi) * exp(cut * cut / 2)))
    return t * ((cut + cut / (cut * cut + 2)) * sqrt(discount * t) * b0 + 2 * log(max(1 - gain, 1e-9)))


def clipped(t):
    """ln(1/p) of clipped local tests at Hellinger error EPS, when every shift has its mean length."""
    b, lo, hi = b0 * sqrt(t), 5.0, 10.0
    err = lambda k: upper(k) - 2 * exp(b * k / 2 + b * b / 8) * upper(k + b / 2) + exp(b * k + b * b / 2) * upper(k + b)
    for _ in range(80):
        m = (lo + hi) / 2
        lo, hi = (m, hi) if err(m) > EPS else (lo, m)
    return t * (hi * b + b * b / 2)



def checked(t):
    """ln(1/p) for checked inputs, by the closed form of Lean's LowerBounds.Reject.Checked.lowerBound, at the best order and cut."""
    best = 0.0
    for m in range(2, 9):
        d = [1 - 2 * m * TAU * w / (256 * t) for w in share]
        for cut in [x / 20 for x in range(140, 170)] if min(d) > 0 else []:
            gain = sqrt(t * EPS) * (1 + sqrt((cut + 1 / cut) * sqrt(2 * pi) * exp(cut * cut / 2)))
            depth = cut * (1 + m / (cut * cut + m)) ** (1 / m)
            kappa = min(2 * m, depth * sqrt(d[0] ** (5 * share[0]) * d[1] ** (6 * share[1])) * t * b0)
            best = max(best, kappa + 2 * log(1 - gain)) if gain < 1 else best
    return best


def reached(t, parties):
    """A clipped test over the given number of parties: the least level with error at most EPS, by Chernoff's bound.

    It models each party's squared shift by a Gamma law with 26 degrees of freedom and the same mean, whose moment
    generating function lies above that of the worst challenge on both blocks, so the counts hold for every challenge."""
    bb = t * b0 ** 2
    return min((-log(EPS) - 13 * parties * log(1 - r * (r + 1) * bb / 26)) / r
               for r in [x / 4 for x in range(4, 4000)] if r * (r + 1) * bb < 26)


def lam_tail(b):
    """-ln Pr[Z <= x] where E[Z | Z <= x] = -b: the least loss that moves a Gaussian's mean by b."""
    lo, hi = -5.0, 9.0
    for _ in range(200):
        m = (lo + hi) / 2
        lo, hi = (m, hi) if phi(m) / (1 - upper(m)) > b else (lo, m)
    return -log(1 - upper(lo))


def attack(t, candidates):
    loss = 0.0
    for _ in range(60):
        loss = t * lam_tail(b0 * sqrt(2 / e * exp(-(loss + log(candidates)) / 128) * t))
    return loss


print("   T | free inputs: at least, clipped tests | checked inputs: at least, enough at every order | attack: Gaussian, any pieces")
g = {}
for t in [2, 3, 5, 7, 9, 11, 13, 15, 17, 25]:
    g[t] = [exp(free(t)), exp(clipped(t)), exp(checked(t)),
            exp(reached(t, t)), exp(attack(t, 2 ** 21)), 1 + (t * b0) ** 2]
    print(f"  {t:2d} | {g[t][0]:10.5g} {g[t][1]:10.3g} | {g[t][2]:7.3g} {g[t][3]:7.3g} | {g[t][4]:6.3g} {g[t][5]:6.3g}")
for t, printed in [(9, 66), (13, 1500), (17, 60000)]:
    check(f"free inputs, T = {t}: at least {printed}", printed <= g[t][0] < printed * 1.03)
cuts = [x / 50 for x in range(340, 420)]
for t, printed in [(9, 45), (13, 790), (17, 22000)]:
    many = exp(max(free(t, k, 256 * EPS) for k in cuts if k < 7.9))
    check(f"256 challenges for one nonce, T = {t}: at least {printed} challenges", printed <= many < 1.05 * printed)


def at_widths(width1, width2):
    """b0 and the discount at other deviations of the whole nonce on the two blocks."""
    size = lambda r2, r1: (TAU * N1 * r1 ** 2 / width1 ** 2, TAU * N2 * r2 ** 2 / width2 ** 2)
    one, two = min((size(*q) for q in pts), key=sum)
    w1, w2 = one / (one + two), two / (one + two)
    return sqrt(one + two), (1 - 2 * TAU * w1 / 5 / 256) ** w1 * (1 - 2 * TAU * w2 / 6 / 256) ** w2


def parts(t, width):
    """ln(1/p) of the bound at another first width, and ln(1/p) of the verifier's check on z alone."""
    shift, disc = at_widths(width, 24500)
    return max(free(t, k, EPS, shift, disc) for k in cuts[30:75]), -N1 * log(1 - 2 * upper(B / width))


# A test may fold in the verifier's check, so the bound at a width is only the larger of the two parts.
# Counting the refusals as independent of the test multiplies them instead.
wide = min(exp(sum(parts(17, w))) for w in range(120000, 160000, 1000))
fold = {t: min(exp(max(parts(t, w))) for w in range(120000, 300000, 2000)) for t in [9, 13, 17]}
print("   best first width, T = 9, 13, 17: " + ", ".join(f"{fold[t]:.3g}" for t in fold) + f"; with refusals counted apart at T = 17: {wide:.3g}")
check("T = 17 at the best first width, refusals counted apart from the test: about 46,000", near(wide, 46000, 2))
check("T = 17 at the best first width, a test that folds in the check: about 10,000", 9000 < fold[17] < 11000)
pebble = [exp(max(free(t, k / 100, EPS, *at_widths(s1 * sqrt(t / (2 * pi)), s2 * sqrt(t / (2 * pi)))) for k in range(300, 1000)))
          for t, s1, s2 in [(2, 200000, 30000), (3, 165000, 20000), (3, 165000, 30000)]]  # Table 3 of the paper, then its Table 2(b)
print(f"   at Pebble's widths for ML-DSA-65, T = 2 and 3: {pebble[0]:.3g} and {pebble[1]:.3g}; T = 3 at the wider second nonce: {pebble[2]:.3g}")
check("at Pebble's widths, T = 2 and 3: about 1.8 and 3.3", near(pebble[0], 1.8, 2) and near(pebble[1], 3.3, 2))
check("at the widths of its Table 2(b), T = 3: about 2.5", near(pebble[2], 2.5, 2))
for t, printed in [(9, 75), (13, 1900), (17, 84000)]:
    check(f"clipped local tests, T = {t}: about {printed}", near(g[t][1], printed, 2))
for t, lo, hi in [(9, 4, 6.6), (13, 7.5, 15), (17, 15, 33)]:
    check(f"checked inputs, T = {t}: between {lo} and {hi}", lo <= g[t][2] < 1.1 * lo and 0.93 * hi < g[t][3] <= hi)
for t, printed in [(9, 1.199), (13, 1.383), (17, 1.642)]:
    check(f"attack on Gaussian pieces, T = {t}: {printed}", near(g[t][4], printed, 4))
check("the same at T = 17 with no choice among challenges: 1.699", near(exp(attack(17, 1)), 1.699, 4))
check("attack on any uncorrelated pieces, T = 17: 1.119", near(g[17][5], 1.119, 4))
check("slopes at T = 17: 7.75 for proofs, 0.349 for the attack",
      near(log(g[17][0]) / (17 ** 1.5 * b0), 7.75, 3) and near(log(g[17][4]) / (17 ** 1.5 * b0), 0.349, 3))
for t, printed in [(9, 0.049), (13, 1.1), (17, 45)]:
    check(f"at 750 B per attempt, T = {t}: at least {printed} MB", printed <= g[t][0] * 750 / 1e6 < 1.06 * printed)



def aligned(t, turns):
    """Level of a test on summed scores when m corrupt score vectors line up, over the level for honest ones."""
    bits = -log2(EPS)
    return max(sqrt((t - m + m * m) * (bits - (m - 1) * log2(turns) + log2(comb(t - 1, m)) * (turns > 1 and m > 1)) / (t * bits))
               for m in range(1, t) if bits > (m - 1) * log2(turns))


print("   score vectors bound before the challenge: level over that of checked inputs, with no turn and with 512 turns")
for t, plain, turned in [(9, 2.7, 1.3), (17, 3.9, 1.2)]:
    print(f"   T = {t}: {aligned(t, 1):.2f}, {aligned(t, 512):.2f}")
    check(f"T = {t}: {plain} and {turned}", near(aligned(t, 1), plain, 2) and near(aligned(t, 64 if CONTROLS else 512), turned, 2))

print("\n   Higher moments (heuristic): the least leak of a test of slope kappa that tests of low degree see")


def triple(i, j, m):
    s = i + j + m
    if s % 2 or max(i, j, m) > s // 2:
        return 0.0
    return sqrt(factorial(i) * factorial(j) * factorial(m)) / (factorial(s // 2 - i) * factorial(s // 2 - j) * factorial(s // 2 - m))


def least_leak(kappa, theta, k):
    """log2 of a lower bound on sum_m gamma_m^2 theta^m / b^2, from the square of a polynomial of degree k."""
    table = [[[triple(i, j, m) for j in range(k + 1)] for i in range(k + 1)] for m in range(2 * k + 1)]

    def value(c):
        q = [sum(c[i] * c[j] * table[m][i][j] for i in range(k + 1) for j in range(k + 1)) for m in range(2 * k + 1)]
        top = -(kappa * q[0] + q[1])
        return 2 * log(top) - log(sum(q[m] ** 2 * theta ** -m for m in range(1, 2 * k + 1))) if top > 0 else -1e9

    c = [1.0] * (k + 1)
    for _ in range(3000):                                  # start at the lowest node of Gauss-Hermite quadrature
        d = [(sqrt(i) * c[i - 1] if i else 0) + (sqrt(i + 1) * c[i + 1] if i < k else 0) for i in range(k + 1)]
        c = [6 * x - y for x, y in zip(c, d)]
        c = [x / sqrt(sum(y * y for y in c)) for x in c]
    best, step, r = value(c), 0.1, random.Random(1)
    for _ in range(1500):
        c2 = [x + step * abs(x) * r.gauss(0, 1) * (r.random() < 0.5) for x in c]
        v = value(c2)
        best, c, step = (v, c2, min(step * 1.2, 0.5)) if v > best else (best, c, max(step * 0.97, 1e-4))
    return best / log(2)


# Statistics of degree D read Q responses at theta = sqrt(D / dimension), and see polynomials of degree up to D.
D, QBITS = 16, 44 if CONTROLS else 64
theta = sqrt(D / (N1 + N2))
seen = {kappa: QBITS + log2(17 * b0 ** 2) + least_leak(kappa, theta, D // 2) - log2(theta ** 2 * (N1 + N2))
        for kappa in [2, 3, 3.5, 4]}
print(f"   log2 of signal over threshold at 2^{QBITS} responses, T = 17, degree {D}: " + ", ".join(f"{seen[x]:.1f} at slope {x}" for x in seen))
check("at degree 16 a slope of 3 is seen and a slope of 4 is not", seen[3] > 0 > seen[4])

print("\n4. Why inputs must be free: two parties, n key parts; key part u halves the chance of the response u")
n = 40
mass = lambda u, z: Fraction(1, 2 * n) if u == z else (1 - Fraction(1, 2 * n)) / (n - 1)
level = Fraction(3, 5) if CONTROLS else Fraction(1, 2)
cls = [(0, 0, Fraction(1, n)), (0, 1, Fraction(n - 1, n))]        # (u, z, share of such pairs)
cut = level / n ** 2                                              # the joint test cuts the joint mass at this value
p = sum(w1 * w2 * n * n * min(mass(u1, z1) * mass(u2, z2), cut) for (u1, z1, w1), (u2, z2, w2) in product(cls, cls))
err = sum(w1 * w2 * n * n * max(cut - mass(u1, z1) * mass(u2, z2), 0) for (u1, z1, w1), (u2, z2, w2) in product(cls, cls))
local = (Fraction(1, 2) / (1 - (1 + n) * err / p)) ** 2 if (1 + n) * err < p else 1
print(f"   joint test on honest inputs passes {float(p):.4f} at error {float(err / p):.2e}; the bound for free inputs is {float(local):.4f}")
check("on checked inputs a joint test passes 0.50, above the bound 0.26 for free inputs", near(float(p), 0.50, 2) and near(float(local), 0.26, 2))

print("\n5. Refusals do not name cheaters")


def blocking(rates):
    """Force one party to refuse, drawn by its refusal rate; the others refuse alone at corrected rates."""
    total = sum(rates)
    pick = [r / total for r in rates]
    keep = [(1 - r) / (1 - q) for r, q in zip(rates, pick)]
    return all(0 <= k <= 1 for k in keep) and all((1 - q) * k == 1 - r for r, q, k in zip(rates, pick, keep))


check("refusal rates 1/3, 1/3, 1/3 allow flags with honest rates and no pass",
      blocking([Fraction(3, 10) if CONTROLS else Fraction(1, 3)] * 3))
rates = {t: (1 - (1.1 if CONTROLS else 1) / t) ** t for t in [2, 3, 5, 17]}
print("   largest joint pass rate that allows it: " + ", ".join(f"{rates[t]:.2f} at T = {t}" for t in rates))
check("0.25, 0.30, 0.33, 0.36 at T = 2, 3, 5, 17", [round(rates[t], 2) for t in rates] == [0.25, 0.30, 0.33, 0.36])


def pass_rates(head, v, m):
    """1/M for the rows under this head in specs/rime-variants.md, from the columns V and lnMZ."""
    lines = (SPECS / "rime-variants.md").read_text().split(head, 1)[1].splitlines()[1:]
    rows = [[int(x) for x in l.split("|")[0].split()] for l in takewhile(lambda l: l[:1].isdigit(), lines)]
    return {(r[0], r[1]): exp(-r[m] / (64 * lcm(*range(1, min(r[0], r[1] - r[0] + 1) + 1)) ** 2 * r[v])) for r in rows}


table = [l.split("|") for l in (SPECS / "rime.md").read_text().splitlines() if re.match(r"\| \d of \d \|.* \d\.\d+ \|$", l)]
suites = {"1, 2": {(int(r[1].split()[0]), int(r[1].split()[2])): 1 / float(r[-2]) for r in table},
          "3, 4": pass_rates("suites 3, 4:", 4, 6), "2, N > 5": pass_rates("suite 2:", 3, 5), "4, N > 5": pass_rates("\nsuite 4", 3, 5),
          "5": pass_rates("suite 5:", 5, 7), "6": pass_rates("suite 6:", 5, 7)}
odd = {s: [k for k, a in rows.items() if (k[0] * (1 - a) >= (0.9 if CONTROLS else 1)) != (k[0] >= 3)] for s, rows in suites.items()}
print("   rows of Rime where the condition is not T >= 3: " + "; ".join(f"suite {s}: " + ", ".join(f"{t} of {n}" for t, n in k) for s, k in odd.items() if k))
check("stock rows with N <= 5 meet it from T = 3 on, so does 2 of 8, and suites 5 and 6 miss it at 3 of 3",
      all(suites.values()) and odd["1, 2"] == odd["3, 4"] == odd["4, N > 5"] == [] and odd["2, N > 5"] == [(2, 8)] and odd["5"] == [(3, 3)] and len(odd["6"]) > 1 and (3, 3) in odd["6"])
stock = [(k, a) for s in list(suites)[:4] for k, a in suites[s].items()]
check("stock rows pass at most 0.665 for T >= 3, and at least 0.53 for T = 2 and N <= 5",
      max(a for k, a in stock if k[0] >= 3) <= (0.6 if CONTROLS else 0.665) and min(a for k, a in stock if k[0] == 2 and k[1] <= 5) >= 0.53)


print("\n6. Stronger steering, a partly joint nonce, Rime's rows, and boxes with an error and the check")
# (a) Stronger steering. leak.py finds that 2^21 candidates keep the hint check at 0.92 up to a whole error of 28,000.
# A second nonce has that width only if c t0 is left out; beside a stock t0 it has about 23,000.
SECOND = 28000


def parts_at(t, width, width2):
    """As parts(), at another second width."""
    shift, disc = at_widths(width, width2)
    return max(free(t, k, EPS, shift, disc) for k in cuts[30:75]), -N1 * log(1 - 2 * upper(B / width))


steer = {t: min(exp(max(parts_at(t, w, SECOND))) for w in range(120000, 300000, 2000)) for t in [9, 13, 17]}
steer_apart = min(exp(sum(parts_at(17, w, SECOND))) for w in range(120000, 160000, 1000))
print(f"   second width {SECOND}: a test that folds in the check, T = 9, 13, 17: " +
      ", ".join(f"{steer[t]:.3g}" for t in steer) + f"; refusals counted apart at T = 17: {steer_apart:.3g}")
check("a second width of 28,000, T = 17: about 5,000, and 19,000 with refusals counted apart",
      5000 <= steer[17] < 5300 and 19000 <= steer_apart < 20000)
check("the same at T = 9 and 13: about 29 and 320", near(steer[9], 29, 2) and near(steer[13], 320, 2))

# (b) A partly joint nonce. Let r of the six polynomials of y' be jointly secret. The bound then counts the shift on the
# local polynomials alone, over key parts that are hard by the primal estimate of leak.py (block size 624). On the joint
# polynomials the key part has the stock deviation, or any deviation, in which case the attack drops those equations.
# In the last row the joint part is narrow, and the hints that it saves go to the local polynomials: hints grow about
# linearly with the whole error, which holds c t0 on every polynomial.
LNQ, CT0 = log(8380417), sqrt(TAU * 2 ** 26 / 12)


def room(b, groups):
    """The margin of the primal estimate for groups (count, deviation); the attacker drops the widest coordinates first."""
    slope = log((pi * b) ** (1 / b) * b / (2 * pi * e)) / (2 * (b - 1))
    groups = sorted(groups, key=lambda x: -x[1])
    kept, logs, low, best = sum(n for n, _ in groups), sum(n * log(r) for n, r in groups), log(groups[-1][1]), -1e9
    for n, r in groups:
        for _ in range(n // 8):
            if kept > N1:
                best = max(best, (2 * b - kept - 2) * slope + ((kept - N1) * LNQ - logs - low) / (kept + 1))
            kept, logs = kept - 8, logs - 8 * log(r)
    return best - log(b) / 2


def joint_shift(r, on_joint, width2=24500):
    """The shortest shift on the local polynomials over hard key parts."""
    rows, best = (6 - r) * 256, 1e9
    for r2 in (2 ** (i / 24) for i in range(-48, 49)) if rows else [1.0]:
        groups = lambda r1: [(N1, r1)] + [(rows, r2)] * (rows > 0) + [(256 * r, on_joint)] * (r > 0 and on_joint > 0)
        lo, hi = 1e-3, 200.0
        for _ in range(24):
            mid = sqrt(lo * hi)
            lo, hi = (mid, hi) if room(600 if CONTROLS and r else 624, groups(mid)) >= 0 else (lo, mid)
        best = min(best, sqrt(TAU * (N1 * lo ** 2 / 124000 ** 2 + rows * r2 ** 2 / width2 ** 2)))
    return best


moved = lambda r: sqrt(((6 * sqrt(24500 ** 2 + CT0 ** 2) - r * CT0) / (6 - r)) ** 2 - CT0 ** 2)
base = joint_shift(0, 0)
joint = {"stock deviation": [joint_shift(r, sqrt(20 / 3)) / base for r in (1, 2, 3, 6)],
         "any deviation": [joint_shift(r, 0) / base for r in (1, 2, 3, 6)],
         "any deviation, hints moved": [joint_shift(r, 0, moved(r)) / base for r in (1, 2, 3)]}
print(f"   shortest hard shift with 1, 2, 3 and 6 joint polynomials of y', over {base:.4f}, by the key part on them:")
for name, row in joint.items():
    print(f"      {name}: " + ", ".join(f"{x:.3f}" for x in row))
for name, printed in [("stock deviation", [0.89, 0.77, 0.64, 0.26]), ("any deviation", [0.81, 0.61, 0.36, 0.0]),
                      ("any deviation, hints moved", [0.76, 0.54, 0.30])]:
    check(f"joint polynomials, {name}: {printed}", all(abs(x - y) < 0.008 for x, y in zip(joint[name], printed)))

# (c) Rime's rows for ML-DSA-65 (code/calc/rime: rows.out, variant_constants.out, shares.out). One signer's nonce piece has
# variances 32 V and V on the two blocks, and it accepts with the ratio of two densities over M. The hidden part is one
# piece, of variances v1 and v2, and the share that the test hides is m pieces long in squares. Rime's proof charges g
# for each attempt of an honest signer at order 4,096, which is an error of M g / 4,095 for each accepted response.
# The last entry is the measured rate at which an attempt that all accept gives a signature (_table.py,
# _variant_rates.txt). The stock row at 7 of 7 is priced in rows.out for accept bits first, and no suite specifies it.
# The open form takes V and Z ln M, for Z = 64 V, from suite 9 of specs/rime-variants.md, and g from open_names.out.
STOCK = (20 / 3, 20 / 3)
RIME = [("stock", 2, 2, 222.8e6, STOCK, 1, 1.5944, -57.2, .941), ("stock", 3, 3, 161.2e6, STOCK, 1, 1.7459, -58.5, .888),
        ("stock", 5, 5, 107.2e6, STOCK, 1, 2.0245, -61.3, .764), ("stock", 7, 7, 82.8e6, STOCK, 1, 2.2794, -63.3, .622),
        ("stock", 3, 5, 170.7e6, STOCK, 2.11, 2.2670, -59.6, .835),
        ("gauss", 3, 3, 151.4e6, (14270 / 256, 557 / 256), 1, 1.4946, -57.9, .950),
        ("gauss", 5, 5, 101.2e6, (14306 / 256, 581 / 256), 1, 1.6617, -60.0, .839),
        ("gauss", 3, 5, 161.8e6, (16377 / 256, 599 / 256), 2.11, 1.8543, -58.6, .882),
        ("open", 3, 3, 151.4e6, (14270 / 256, 557 / 256), 1, exp(3881300000 / 64 / 151.4e6), -57.47, None),
        ("open", 5, 5, 101.2e6, (14306 / 256, 581 / 256), 1, exp(3283000000 / 64 / 101.2e6), -59.75, None),
        ("estimates", 5, 9, 106.8e6, (7.17 ** 2, 1.47 ** 2), 1.96, 2.0338, -60.7, .774),
        ("estimates", 7, 10, 83.2e6, (7.17 ** 2, 1.47 ** 2), 1.94, 2.2586, -62.4, .619)]
POLYS, FILTER, ORDER = (5, 6), 20000 if CONTROLS else 2048, 2 if CONTROLS else 4096


def spread(share, power=1.0):
    """The discount Gamma of the Gaussian files at block weights 'share'."""
    return exp(power * sum(w * log(1 - 2 * TAU * w / k / 256) for w, k in zip(share, POLYS)))


def tilt_bound(t, width, eps):
    """ln(1/p) by Theorem 2 of reject-discrete.md (Lean: Discrete.TiltBound), for key parts uniform on [-4, 4]."""
    sq, best = [256 * TAU * 20 / 3 / s ** 2 for s in width], 0.0
    for first in [x / 200 for x in range(1, 20)]:
        share = (first, 1 - first)
        w, gam = [x / k for x, k in zip(share, POLYS)], spread(share)
        shift = exp(sum(x / 2 * log(q / y) for x, q, y in zip(share, sq, w)))
        for k in [x / 50 for x in range(200, 360)]:
            x, kappa = sqrt(eps) * (1 + exp(k * k / 2)), min(2 / 3, k * gam * sqrt(t) * shift)
            keeps = (exp(-kappa + 9 / 32 * kappa * (1 / gam - 1) + 3 * t * sum(n / s ** 2 for n, s in zip(POLYS, width)))
                     + 4.67 * 0.205 * k ** 3 / 256 * sum(n * y * y * sqrt(27 / 8 * t * q / y) for n, q, y in zip(POLYS, sq, w))
                     + exp(0.87 * t * sum(n * q for n, q in zip(POLYS, sq))) - 1)
            best = max(best, t * (2 * log(1 - x) - log(keeps))) if x < 1 else best
    return best


def centre_bound(t, width, var, eps):
    """ln(1/p) by Theorem 1 of reject-discrete.md (Lean: Discrete.LowerBound), for discrete Gaussian key parts."""
    best = 0.0
    for s in [x / 100 for x in range(55, 90)]:
        terms = [256 * n * TAU * (v - s * s) / d ** 2 for n, v, d in zip(POLYS, var, width)]
        share, r = [x / sum(terms) for x in terms], exp(-2 * pi * pi * s * s)
        drift = 13 * r * s * s * sqrt((N1 + N2) / (min(var) - s * s))
        extra = t * (1.7 * 256 * TAU * s * s + 7) * sum(n / d ** 2 for n, d in zip(POLYS, width))
        for k in [x / 50 for x in range(300, 480)]:
            x = sqrt(eps) * (1 + sqrt((k + 1 / k) * sqrt(2 * pi) * exp(k * k / 2 + 2.1 * (N1 + N2) * r)))
            kappa = min(1.5, (k + k / (k * k + 2)) * (1 - drift / k) * sqrt(spread(share) * t * sum(terms)))
            best = max(best, t * (kappa - extra + 2 * log(1 - x))) if x < 1 else best
    return best


def cut_error(v, var, pieces, m):
    """log2 of the Hellinger error of the cut at 1/M, in the mean over keys with no key check, for every challenge that
    passes the filter. The values |c|^2 at the 256 roots have mean tau and mean squared gap at most 2 FILTER, so none
    exceeds top, and -ln(1 - y) <= y + C y^2 up to it bounds the moment of reject-gauss.md, "How tight is it?"."""
    top, best = TAU + sqrt(256 * FILTER), 0.0
    for s in range(2, 400):
        a = [(s * s + s) * pieces * x / d for x, d in zip(var, (32 * v, v))]
        if max(a) * top >= 1:
            break
        moment = sum(n * 128 * (y * TAU + (-log(1 - y * top) - y * top) / top ** 2 * (TAU ** 2 + 2 * FILTER))
                     for n, y in zip(POLYS, a))
        z = moment - s * log(m)
        best = min(best, z - 2 * log(e * s) - log(1 - exp(z))) if z < -0.1 else best
    return best / log(2)


print("   Rime | T of N | hidden shift | log2 error: charged, of the test | bound: integers, real Gaussians | M^T, with refusals"
      " | ratio of exponents")
rime = {}
for form, t, n, v, var, pieces, m, lg, c in RIME:
    width, eps = (sqrt(32 * v * t), sqrt(v * t)), m * 2 ** lg / (ORDER - 1)
    terms = [256 * k * TAU * x / d for k, x, d in zip(POLYS, var, (32 * v, v))]
    nu, share = sqrt(sum(terms)), [x / sum(terms) for x in terms]
    real = max(free(t, k / 50, eps, nu / sqrt(t), spread(share)) for k in range(300, 480))
    whole = tilt_bound(t, width, eps) if form == "stock" else centre_bound(t, width, var, eps) if form in ("gauss", "open") else None
    # At T < N the bound is a mean over the shared pieces in the data, on which the others' refusals may depend, so it
    # is counted against the honest rate M^-T in place of 1/M.
    own = cut_error(v, var, pieces, m) + (t - 1) * log2(m) * (n > t) if form != "estimates" else 0.0
    rime[form, t, n] = (nu, log2(eps), own, whole and exp(whole), exp(real), m ** t, t * log(m) / real)
    print(f"   {form:9} | {t} of {n} | {nu:.4f} | {log2(eps):.1f}, {own:.1f} | {whole and round(exp(whole), 2)}, {exp(real):.3g} |"
          f" {m ** t:.3g}, {c and round(m ** t / c, 1)} | {t * log(m) / real:.2f}")
down = lambda x, printed: printed <= x < printed * 1.07
for key, whole, real, own in [(("stock", 2, 2), 1.6, 2.1, 2.5), (("stock", 3, 3), 2.3, 3.8, 5.3), (("stock", 5, 5), 6.0, 17, 34),
                              (("stock", 7, 7), 17, 100, 320), (("stock", 3, 5), 2.3, 3.7, 12),
                              (("gauss", 3, 3), 2.5, 2.7, 3.3), (("gauss", 5, 5), 7.3, 8.7, 13), (("gauss", 3, 5), 2.6, 2.8, 6.4),
                              (("open", 3, 3), 2.5, 2.7, 3.3), (("open", 5, 5), 7.3, 8.6, 13),
                              (("estimates", 5, 9), None, 7.7, 35), (("estimates", 7, 10), None, 27, 300)]:
    r = rime[key]
    check(f"Rime, {key[0]}, {key[1]} of {key[2]}: bounds {whole} and {real} beside {own} attempts",
          (whole is None or down(r[3], whole)) and down(r[4], real) and near(r[5], own, 2))
check("Rime's hidden shifts and charged errors, as printed",
      [(round(r[0], 3), round(r[1], 1)) for r in rime.values()] ==
      [(0.048, -68.5), (0.057, -69.7), (0.069, -72.3), (0.079, -74.1), (0.055, -70.4), (0.042, -69.3), (0.053, -71.3),
       (0.043, -69.7), (0.042, -68.9), (0.053, -71.0), (0.050, -71.7), (0.056, -73.2)])
check("the open form at 5 of 5: under 8.7 for real Gaussians", rime["open", 5, 5][4] < 8.7 <= rime["gauss", 5, 5][4])
check("with no key check Rime's test errs by at most 2^-78, below what its proof charges, in each row with no estimates",
      all(r[2] < min(-78, r[1]) for key, r in rime.items() if key[0] != "estimates"))
check("against the bounds on the integers the factor at T = N is 1.9 to 2.0 for stock and 1.3 for Gaussian pieces",
      all(round(log(r[5]) / log(r[3]), 1) in ((1.9, 2.0) if key[0] == "stock" else (1.3,))
          for key, r in rime.items() if key[1] == key[2]))
check("at T = N Rime's exponent is 1.17 to 1.24 times that of the bound for real Gaussians, and at T < N 1.7 to 1.9 times",
      all(1.165 <= r[6] <= 1.245 if key[1] == key[2] else 1.7 <= r[6] <= 1.9 for key, r in rime.items()))


# (d) Boxes with an error and the verifier's check (Lean: LowerBounds.Reject.Check and Counts). For a shift b that key parts of mass pi
# reach, and an L1 error eps for each accepted response, p (1 - 2 eps T (1 + 1/pi)) is at most the exact formula at
# shift b. Equal real widths at the bound B + T are best for each b (Theorem 3 (5)), so this holds for all widths.
def box_error(t, b):
    return exp(-N1 * continuous(t, b, B + t)) * (1 - 2 * (2 * EPS) * t * (1 + 1 / tail(b)))


print("   boxes at statistical distance 2^-64 with the verifier's check, any widths: T | at shift 141 | at the best shift")
for t, printed in [(2, 3.8), (3, 20), (5, 1600), (9, 6.5e7), (17, 1.6e19)]:
    most, b = max((box_error(t, b), b) for b in range(120, 150))
    print(f"   {t:2d} | {box_error(t, 141):.3g} | {most:.3g} at {b}")
    check(f"boxes with an error and the check, T = {t}: at least {printed:g}", down(box_error(t, 141), printed))
check("a stock key part reaches the shift 141 with chance above 2e-17", 2e-17 < tail(141) < 2.1e-17)

print(f"\n{count - len(failed)} of {count} checks hold")
sys.exit(0 if len(failed) == (count if CONTROLS else 0) else 1)
