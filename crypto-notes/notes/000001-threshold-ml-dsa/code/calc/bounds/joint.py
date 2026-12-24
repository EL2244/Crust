"""Numbers for proofs/lower-bounds/joint.md, short-shares.md and linear-votes.md, and for ideas/walls/joint-nonces.md.

Run:  python3 joint.py              prints the tables and checks each printed figure
      python3 joint.py --controls   changes one constant or one hypothesis in each check; each must then fail

Small cases are enumerated with exact fractions. Part 8 uses numpy, and mpmath to confirm its largest terms.
"""
import random
import sys
from collections import Counter, defaultdict
from fractions import Fraction as Fr
from itertools import combinations, product
from math import ceil, comb, e, erfc, exp, factorial, floor, log, log2, pi, sqrt

import mpmath
import numpy as np

CONTROLS = "--controls" in sys.argv
Q, N1, N12, TAU, G1, BETA = 8380417, 1280, 2816, 49, 2**19, 196
G2 = (Q - 1) // 32
CELLS = [(2, 3), (3, 5), (7, 10), (17, 25), (67, 100)]
failed, count = [], 0


def alt(real, control):
    return control if CONTROLS else real


def check(name, holds):
    global count
    count += 1
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        failed.append(name)


def cond_var(points):
    """E Var(y | view) for equally likely points (view, y)."""
    classes = defaultdict(list)
    for view, y in points:
        classes[view].append(Fr(y))
    return sum(sum(y * y for y in ys) - sum(ys) ** 2 / len(ys) for ys in classes.values()) / len(points)


def hidden(f, space):
    """Variance of f, and the variance that each input hides, for uniform inputs."""
    pts = [(x, f(x)) for x in space]
    t = len(pts[0][0])
    return cond_var([(0, y) for _, y in pts]), [cond_var([(x[:h] + x[h + 1:], y) for x, y in pts]) for h in range(t)]


def esym(x, j):
    return comb(sum(x), j)  # elementary symmetric polynomial of bits


print("1. Widths against q / 2^D (Lean: stockWidth)")


def degree(w, modulus):
    return max(d for d in range(64) if 2**d * w < modulus)


q1 = alt(Q, Q + 9000)
widths = [("nonce range of the standard", 2 * G1 - 1), ("range of accepted responses", 2 * (G1 - BETA - 1)),
          ("widest range covered at degree 3", (q1 - 1) // 8)]
for name, w in widths:
    print(f"   {name}: W = {w:,}, 8 W - q = {8 * w - q1:,}, covered up to degree {degree(w, q1)}")
check("W = 1,048,575 is covered up to degree 2", (widths[0][1], degree(widths[0][1], q1)) == (1048575, 2))
check("W = 1,048,182 is covered up to degree 2", (widths[1][1], degree(widths[1][1], q1)) == (1048182, 2))
check("W = 1,047,552 is the widest at degree 3, 99.9% of the range",
      widths[2][1] == 1047552 and round(100 * widths[2][1] / widths[0][1], 1) == 99.9)
check("modulo a 44-bit prime the standard range is covered up to degree 23",
      {degree(2 * G1 - 1, p) for p in (2 ** alt(43, 42) + 1, 2**44 - 2**24)} == {23})
sigma = alt(124000, 150000)
eps = erfc(G1 / sigma / sqrt(2))
extra = 4 * eps * (2 * G1) ** 2 / sigma**2
print(f"   Gaussian nonce, sigma = {sigma:,}: leaves the range with chance {eps:.1e}; 4 eps W^2 / sigma^2 = {extra:.4f}")
check("the clipped form adds 0.007 of the variance to 1/T (eps = 2.4e-05)", round(extra, 3) == 0.007 and f"{eps:.1e}" == "2.4e-05")

print("\n2. Hidden variances by enumeration (Lean: order, degree, parityHidden, uniformSum, openedSquare, pairwise)")
rng = random.Random(1)
space = list(product(range(2), range(3), range(2)))
table = {x: rng.randrange(-9, 10) for x in space}


def average(f, i):
    size = (2, 3, 2)[i]
    return {x: sum(Fr(f[x[:i] + (a,) + x[i + 1:]]) for a in range(size)) / size for x in space}


def part(u):
    f = table
    for i in range(3):
        g = average(f, i)
        f = {x: f[x] - g[x] for x in space} if i in u else g
    return f


weighted = sum(len(u) ** alt(1, 2) * sum(v * v for v in part(u).values()) / len(space)
               for k in range(4) for u in combinations(range(3), k))
check("order lemma on a random function: hidden variances sum to the sum of |U| E f_U^2",
      sum(hidden(table.get, space)[1]) == weighted)
signs = lambda t: list(product((-1, 1), repeat=t))
sums = {t: hidden(lambda x: sum(x) + alt(0, x[0] * x[1]), signs(t)) for t in range(2, 7)}
check("a sum of T signs: each party hides exactly Var / T, T = 2 to 6", all(v == var / t for t, (var, vs) in sums.items() for v in vs))
pairs = {t: hidden(lambda x: sum(a * b for a, b in combinations(x, 2)) + alt(0, x[0]), signs(t)) for t in range(2, 7)}
check("the sum of all products of two signs: each party hides exactly 2 Var / T",
      all(v == 2 * var / t for t, (var, vs) in pairs.items() for v in vs))
for d in range(1, 5):
    poly = lambda b: sum((-2) ** (j - 1) * esym(b, j) for j in range(1, d + 1))
    good = all((sum(b) % 2 - poly(b)) % 2 ** (d + alt(0, 1)) == 0 for t in range(1, 9) for b in product((0, 1), repeat=t))
    var, vs = hidden(lambda b: sum(b) % 2, list(product((0, 1), repeat=d + 2)))
    check(f"parity is a polynomial of degree {d} modulo {2 ** d}, and {d + 2} bits hide {d + 2} Var in all",
          good and sum(vs) == (d + 2) * var == Fr(d + 2, 4))
var, vs = hidden(lambda x: sum(x) % 17 // 8, list(product(range(alt(17, 4)), repeat=3)))
check("the top part of a uniform sum modulo 17 is hidden in full by each of 3 parties", var > 0 and all(v == var for v in vs))
p = 7
root = {a * a % p: min(a, p - a) for a in range(p)}
sign = lambda a: 0 if a == 0 else 1 if a == root[a * a % p] else -1
opened = lambda a: a * a % p if not CONTROLS else a
cube = list(product(range(p), repeat=3))
vs = [cond_var([((opened(sum(x) % p), x[:h] + x[h + 1:]), sign(sum(x) % p)) for x in cube]) for h in range(3)]
linear = all((sign(sum(x) % p) - sum(a * pow(root[sum(x) ** 2 % p], p - 2, p) for a in x)) % p == 0 for x in cube)
check("an opened square modulo 7: the sign is a sum of pieces, and each of 3 parties hides 6/7", linear and vs == [Fr(6, 7)] * 3)
ole = [(a, b, u) for a in (-1, 1) for b in (-1, 1) for u in range(alt(11, 1))]
vs = [cond_var([((b, (a * b - u) % 11), a * b) for a, b, u in ole]), cond_var([((a, u), a * b) for a, b, u in ole])]
check("one OLE modulo 11 on two signs: the hidden variances sum to 2 Var", vs == [1, 1])

print("\n3. Calls and helpers (Lean: calls, callsBox, stockCalls, helpers, acceptedCalls, acceptedHelpers)")
w = alt(2 * G1 - 1, 2**10)
s0 = alt(24500, 3)
one_sided = lambda n, w, lam: -n * log2(1 + 1 / (w + 1) - 2 ** (-lam / n)) - lam  # all calls of a pair charged to one side
print("   the standard's nonce, one pair: deficit | bits | for each coordinate | OLEs | bits for each of 17 signers")
pair = {}
for lam in (0, 1, 10, 64, 256):
    k = one_sided(N1 + alt(0, 100), w, lam)
    pair[lam] = (floor(k + 1e-6), round(k / N1, 1), ceil(k / log2(Q)), 16 * floor(k + 1e-6))
    print(f"   {lam:39} | {pair[lam][0]:,} | {pair[lam][1]} | {pair[lam][2]:,} | {pair[lam][3]:,}")
check("bits: 25,600, 13,885, 9,631, 6,176, 3,519", [v[0] for v in pair.values()] == [25600, 13885, 9631, 6176, 3519])
check("for each coordinate: 20.0, 10.8, 7.5, 4.8, 2.7", [v[1] for v in pair.values()] == [20.0, 10.8, 7.5, 4.8, 2.7])
check("OLEs over F_q: 1,114, 604, 419, 269, 154", [v[2] for v in pair.values()] == [1114, 604, 419, 269, 154])
check("Lean's 9,590 at 10 bits lies below the exact value, and 16 pairs need 154,096", 9590 <= pair[10][0] and pair[10][3] == 154096)
both = lambda n, w, lam: 2 * n * log2(2 * (w + 1) / (w + 2)) - 2 * lam  # each call charged to its receiver
check("OTs of long strings, both ways: more than 2559.99 less twice the deficit", 2559.99 < both(N1, w, 0) < 2560)
check("one jointly secret bit needs one bit of calls", abs(one_sided(1, alt(1, 2), 0) - 1) < 1e-12)


def entropy_given(points):
    """H(y | view) in bits for equally likely points (view, y)."""
    classes = defaultdict(Counter)
    for view, y in points:
        classes[view][y] += 1
    return -sum(c * log2(c / sum(ys.values())) for ys in classes.values() for c in ys.values()) / len(points)


q3, w3 = 17, 4
runs = [(a, r, c, ((a + c >= w3) - r) % q3) for a in range(w3) for r in range(q3) for c in range(w3)]
value = lambda a, r, c, m: (a + -w3 * r + c - w3 * m) % q3
h_send = entropy_given([((c, m), value(a, r, c, m)) for a, r, c, m in runs])
h_recv = entropy_given([((a, r), value(a, r, c, m)) for a, r, c, m in runs])
check("a one-of-4 OT modulo 17 shares a uniform value on 4 points and meets the box form: 4 + 1 = W + 2",
      {value(*x) for x in runs} == set(range(w3)) and abs(2**h_send + 2 ** (h_recv - alt(2, 0)) - (w3 - 1 + 2)) < 1e-9)


def mean_pair(rho, t, s):
    """Bit OTs for the mean pair: solve 1 + x + ... + x^(t-1) = rho (1 + t / (12 s^2)) for x = 2^(-2 nu / n)."""
    lo, hi = 0.0, 1.0
    for _ in range(200):
        x = (lo + hi) / 2
        lo, hi = (x, hi) if sum(x**h for h in range(t)) < rho * (1 + t / (12 * s * s)) else (lo, x)
    return round(-N1 / 2 * log2(hi))


losses = (1.01, 1.1, 2, 4, 8, 16)
loss = {t: [mean_pair(rho, t + alt(0, 1), s0) for rho in losses] for t in (2, 17)}
loss["large"] = [round(N1 / 2 * log2(rho / (rho - alt(1, 0.5)))) for rho in losses]
print("   Gaussian nonce, bit OTs for the mean pair at loss rho = " + ", ".join(map(str, losses)))
for t, row in loss.items():
    print(f"   T = {t}: " + ", ".join(f"{v:,}" for v in row))
check("T = 2: 4,252, 2,126, 0, 0, 0, 0", loss[2] == [4252, 2126, 0, 0, 0, 0])
check("T = 17: 4,261, 2,214, 640, 263, 104, 7", loss[17] == [4261, 2214, 640, 263, 104, 7])
check("large T: 4,261, 2,214, 640, 266, 123, 60", loss["large"] == [4261, 2214, 640, 266, 123, 60])
check("with no loss at sigma = 24,500 a pair needs 15.9 bits for each coordinate", round(mean_pair(1, 2, s0) / N1, 1) == 15.9)
check("the constant log2(e) / 2 is 0.72", round(log2(e) / alt(2, 3), 2) == 0.72)
q7, sign_runs = 7, []
for x in product((0, 1), repeat=3):
    for r01, r02, r12 in product(range(q7), repeat=3):  # the masks of the three calls that share the XOR of x modulo 7
        o01 = (x[0] * x[1] - r01) % q7
        u0, u1 = x[0] - 2 * r01, x[1] - 2 * o01
        o02, o12 = (u0 * x[2] - r02) % q7, (u1 * x[2] - r12) % q7
        shares = (u0 - 2 * r02, u1 - 2 * r12, x[2] - 2 * (o02 + o12))
        seen = ((x[0], r01, r02), (x[1], o01, r12), (x[2], o02, o12))
        for public in product(range(-1, 3), repeat=2):  # party 0 draws it and sends it to all
            y = tuple(a + (x[0] ^ x[1] ^ x[2]) * (1 - 2 * a) for a in public)
            assert all((a + sum(shares) * (1 - 2 * a) - b) % q7 == 0 for a, b in zip(public, y))
            sign_runs.append((seen, (public, alt(0, x[0])), y))
others = lambda h: [((seen[:h] + seen[h + 1:], public), y) for seen, public, y in sign_runs]
whole = cond_var([(0, y[0]) for _, _, y in sign_runs])
check("one hidden bit on a public vector: one call a pair hides the whole variance of each coordinate, and 1 bit of entropy in all",
      all(cond_var([(v, y[k]) for v, y in others(h)]) == whole == Fr(5, 4) for h in range(3) for k in range(2))
      and all(abs(entropy_given(others(h)) - 1) < 1e-9 for h in range(3)))
dealt = (N1 / 2 * (log2(17) - log2(1 + 17 / (12 * s0 * s0))), N1 * log2(17 * (w + 1) / (w + 17)))
check("a dealt nonce at T = 17 costs 2,616 stored bits if Gaussian and 5,232 if uniform", tuple(map(round, dealt)) == (2616, 5232))
shown = 6 * 256 * log2(alt(16, 1.2))
check("w1 has 6,144 bits, and at such a deficit the box form asks for no call", shown == 6144 and one_sided(N1, 2 * G1 - 1, shown) < 0)
check("the box form asks for calls up to a deficit of one bit a coordinate",
      one_sided(N1, 2 * G1 - 1, N1 - 1) > 0 > one_sided(N1, 2 * G1 - 1, N1 + alt(1, -1)))
check("a lone helper moves 2.4 kB at a deficit of 10 bits", round(alt(2, 3) * pair[10][0] / 8000, 1) == 2.4)
side, s1, p1 = 2 * (G1 - BETA) - 1, 2 * G1 + 1 + alt(4, 40) * BETA, 0.19
accepted = [log2(side / (s1 - side * (p1 / (2 * d)) ** (1 / N1))) - log2(2 * d / p1) / N1 for d in (5, 2**20, 2**64)]
print("   from accepted responses, p = 0.19, D = 5, 2^20, 2^64: " + ", ".join(f"{v:.1f}" for v in accepted) + " bits for each coordinate")
check("at least 7.8, 6.1 and 4.7 bits (rounded down)", [floor(10 * v) / 10 for v in accepted] == [7.8, 6.1, 4.7])
m, r = 4, 6
mass = np.exp(-np.arange(-100, 101.0) ** 2 / (2 * 25.0))
mass /= mass.sum()
entropy = -float(np.sum(mass * np.log2(mass)))
bound = 0.5 * log2(2 * pi * e * (float(np.sum(mass * np.arange(-100, 101.0) ** 2)) + alt(1, -1) / 12))
print(f"   discrete Gaussian of variance 25: entropy {entropy:.4f} bits, bound {bound:.4f}")
check("the Gaussian form is met with no call, within 0.003 bits a coordinate at variance 25", 0 < bound - entropy < 0.003)
f5 = range(5)
views = defaultdict(Counter)
for a1, b1, c1, a2, b2 in product(f5, repeat=5):
    c2 = ((a1 + a2) * (b1 + b2) - c1) % 5
    u1, u2 = (c1 - a1 * b1 - a2 * b1) % 5, (c2 - a2 * b2) % 5
    assert (u1 + u2 - a1 * b2) % 5 == 0
    views[1, a1, b1, c1, a2, alt(0, c2)][b2] += 1
    views[2, a2, b2, c2][a1] += 1
check("a triple modulo 5 with a2 sent is a random OLE that hides b2 and a1", all(len(set(c.values())) == 1 and len(c) == 5 for c in views.values()))

print("\n4. Responses on Shamir shares, and slack (Lean: openCommitment, slackTest, slackVar)")
rank = 256 * sum(float(Q) ** (i - alt(6, 5)) for i in range(5))
print(f"   A lacks full column rank at some factor with chance 2^{log2(rank):.1f}")
check("2^-38", round(log2(rank)) == -38)
check("contributions that do not wrap show a shift by 1 with advantage above 2^-23", 1 / alt(Q, 2 * Q) > 2.0**-23)
two = signs(2)
s_of = lambda x: x[0] + x[1] * alt(1, 2)
var = cond_var([(0, s_of(x)) for x in two])
eps = 1 - min(cond_var([(x[i], s_of(x)) for x in two]) for i in (0, 1)) / var
check("two independent signs meet the variance form: Var s = eps (sd A + sd B)^2", var == eps * (1 + alt(1, 2)) ** 2)
hints = {(t, n): sum(Fr(comb(t - 1, t - m) * comb(n - t + 1, m), m ** alt(1, 0)) for m in range(1, t + 1)) for t, n in CELLS[:2]}
print("   hints from published high parts, in units of one honest low part: " + ", ".join(f"{float(v):.2f} at {t} of {n}" for (t, n), v in hints.items()))
check("2.5 at 2 of 3 and 6.33 at 3 of 5", list(hints.values()) == [Fr(5, 2), Fr(19, 3)])


def even_split(t, n):
    """Replicated sharing, each piece split evenly among its holders in the signer set 0..t-1: the variance of what
    party 0 contributes, in pieces."""
    return sum(Fr(1, (t - len([i for i in j if i < t])) ** 2) for j in combinations(range(1, n), t - 1))


check("this is N - T + 1 times the factor of replicated sharing with even splits (1.25, 2.11, and at 7 of 10)", all(
    sum(Fr(comb(t - 1, t - m) * comb(n - t + 1, m), m) for m in range(1, t + 1)) == (n - t + alt(1, 2)) * even_split(t, n)
    for t, n in CELLS[:3]) and [round(float(even_split(t, n)), 2) for t, n in CELLS[:2]] == [1.25, 2.11])

print("\n5. Whole pieces (Lean: pieces)")
d5 = alt(1, 0)
pieces = [(comb(n, t - d5), comb(n - 1, t - d5)) for t, n in CELLS]
for (t, n), (a, b) in zip(CELLS, pieces):
    print(f"   {t} of {n}: {a:,} pieces, {b:,} for each party")
check("3 and 2, 10 and 6, 210 and 84, 2,042,975 and 735,471", pieces[:4] == [(3, 2), (10, 6), (210, 84), (2042975, 735471)])
check("5.8e+26 and 2.0e+26 at 67 of 100", [f"{x:.1e}" for x in pieces[4]] == ["5.8e+26", "2.0e+26"])
ramp = {}
for f in (1, 2, 4, 8, 33):
    low = Fr(comb(3 * f + 1, f), comb(2 * f + alt(0, 1), f))
    ramp[f] = (ceil(low), floor(low * (1 + log(comb(2 * f, f)))) + 1)
    print(f"   {2 * f + 1} of {3 * f + 1}, f = {f}: at least {ramp[f][0]:,}, and {ramp[f][1]:,} suffice")
check("at least 2, 4, 11, 85; 880 suffice at 17 of 25", [ramp[f][0] for f in (1, 2, 4, 8)] == [2, 4, 11, 85] and ramp[8][1] == 880)
check("4.1e+07 at 67 of 100", f"{ramp[33][0]:.1e}" == "4.1e+07")
grow = lambda f: Fr(comb(3 * f + 1, f), comb(alt(2, 3) * f, f))
check("the ramp bound grows by 27/16 for each step of f", abs(float(grow(2001) / grow(2000)) - 27 / 16) < 1e-3)


def least_cover(n, k, f):
    """The least number of k-sets that cover all f-sets of n points."""
    blocks = [frozenset(combinations(b, f)) for b in combinations(range(n), k)]
    return next(s for s in range(1, len(blocks) + 1)
                if any(len(blocks[0].union(*c)) == comb(n, f) for c in combinations(blocks[1:], s - 1)))


least = [least_cover(n, t - alt(1, 0), f) for n, t, f in [(4, 3, 1), (5, 3, 2), (7, 5, 2)]]
check("by search, the least counts are 2 (3 of 4, f = 1), 10 (3 of 5, f = 2) and 5 (5 of 7, f = 2)", least == [2, 10, 5])
cliques = lambda n, m: (n % m) * comb(n // m + 1, 2) + (m - n % m) * comb(n // m, 2)
check("to bear one loss of memory: 4, 27 and 102 pieces", [cliques(n, n - t + alt(0, 1)) for t, n in [(3, 5), (17, 25), (67, 100)]] == [4, 27, 102])

print("\n6. One share each (Lean: oneShare)")
factor = lambda t, n: Fr(t * (n - t + alt(1, 0)), n)


def det(m):
    m, d = [r[:] for r in m], Fr(1)
    for i in range(len(m)):
        d *= m[i][i]
        for r in m[i + 1:]:
            k = r[i] / m[i][i]
            r[:] = [x - k * y for x, y in zip(r, m[i])]
    return d


gram = lambda k, t: [[Fr(1) if i == j else Fr(-1, t) for j in range(k)] for i in range(k)]
check("the regular simplex meets the bound at N = T + 1, T = 2 to 9",
      all(det(gram(t - 1, t)) / det(gram(t, t)) == factor(t, t + 1) for t in range(2, 10)))


def roots_ratio_at(t, x):
    """The same ratio for the party at 1 against the complex points x."""
    c = [mpmath.mpc(1)]
    for a in x:
        c = [u - a * v for u, v in zip([0] + c, c + [0])]
    return t * sum(abs(u) ** 2 for u in c) / abs(sum(c)) ** 2


def roots_ratio(t, n, others):
    """Contribution over hidden variance for Shamir at the n-th roots of unity, with independent coefficients of one
    variance: the party at 1 against the given others."""
    x = [mpmath.expjpi(mpmath.mpf(2 * j) / n) for j in others]
    c = [mpmath.mpc(1)]
    for a in x:
        c = [u - a * v for u, v in zip([0] + c, c + [0])]
    return t * sum(abs(u) ** 2 for u in c) / abs(sum(c)) ** 2


mpmath.mp.dps = 400
arc = lambda t: [j for j in range(-((t - 1) // 2), t - (t - 1) // 2) if j]
ratios = [roots_ratio(t, alt(n, n + 1), arc(t)) for t, n in CELLS]
for (t, n), r in zip(CELLS, ratios):
    print(f"   {t} of {n}: bound {float(factor(t, n)):.2f}; Shamir at the N-th roots of unity, an arc round the party: 2^{float(mpmath.log(r, 2)):.3f}")
check("bounds 1.33, 1.80, 2.80, 6.12, 22.78", [round(float(factor(t, n)), 2) for t, n in CELLS] == [1.33, 1.8, 2.8, 6.12, 22.78])
check("roots of unity, rounded down: 2^0.4, 2^1.9, 2^6.6, 2^27.9, 2^141.3",
      [int(mpmath.floor(10 * mpmath.log(r, 2))) for r in ratios] == [4, 19, 66, 279, 1413])
powers = [roots_ratio_at(t, [mpmath.expjpi(mpmath.mpf(j) / alt(256, 128)) for j in arc(t)]) for t, n in CELLS]
dyadic = [roots_ratio_at(t, [mpmath.expjpi(mpmath.mpf(2 * j) / 2 ** (ceil(log2(n)) + alt(0, 1))) for j in arc(t)]) for t, n in CELLS]
print("   at the worst embedding, points 1, X, X^2, ...: " + ", ".join(f"2^{float(mpmath.log(r, 2)):.1f}" for r in powers))
print("   consecutive 2^i-th roots of unity: " + ", ".join(f"2^{float(mpmath.log(r, 2)):.1f}" for r in dyadic))
check("powers of X: 2^14.7, 2^29.6, 2^78.5, 2^175.2, 2^480.5",
      [round(float(mpmath.log(r, 2)), 1) for r in powers] == [14.7, 29.6, 78.5, 175.2, 480.5])
check("2^i-th roots: 2^1.0, 2^5.1, 2^17.2, 2^42.8, 2^201.1", [round(float(mpmath.log(r, 2)), 1) for r in dyadic] == [1.0, 5.1, 17.2, 42.8, 201.1])
check("the arc is the worst set at 3 of 5 and 7 of 10", all(
    abs(max(roots_ratio(t, n, j) for j in combinations(range(1, n), t - 1)) - r) < 1e-30 for (t, n), r in list(zip(CELLS, ratios))[1:3]))

print("\n7. Slack (1 - X)^e for Shamir points in Z[X]/(X^256 + 1) (Albrecht and Lai, Theorem 1 and Lemma 2)")
even = lambda k: abs(k) & -abs(k)
slack = []
for t, n in CELLS:
    need = sum(min(ceil(n / 2**i) - 1, t - 1) for i in range(1, 10) if n > 2**i)
    have = max(sum(sorted((even(a - b) for b in range(n) if b != a), reverse=True)[:t - alt(1, 0)]) for a in range(n))
    with0 = max(sum(sorted((even(a - b) for b in range(n - 1) if b != a), reverse=True)[:t - 1]) for a in range(n - 1))
    i = next(i for i in range(12) if 2**i + 1 >= n)
    thm = ceil(log2(t)) * 2 ** i // 2 if i else 0
    slack.append((need, have, with0, max(thm, 1)))
    print(f"   {t} of {n}: any points need e >= {need}; 1, X, ..., X^(N-1) need {have}; 0, 1, X, ..., X^(N-2) need {with0}; their Theorem 1 gives {max(thm, 1)}")
check("(1, 2, 1, 1), (3, 6, 3, 4), (7, 18, 18, 24), (22, 60, 53, 80), (95, 339, 339, 448)",
      slack == [(1, 2, 1, 1), (3, 6, 3, 4), (7, 18, 18, 24), (22, 60, 53, 80), (95, 339, 339, 448)])
check("so 1 - X^64 is slack enough at 17 of 25, and 2 (1 - X^128) at 67 of 100", slack[3][1] <= alt(64, 32) and slack[4][1] <= 256 + 128)
serves = {t: 2 ** max(i for i in range(1, 12) if ceil(log2(t)) * 2 ** (i - 1) <= 256) + 1 for t in (2, 4, alt(16, 17), 256)}
check("slack 2 serves 513, 257, 129 and 65 parties up to T = 2, 4, 16 and 256", list(serves.values()) == [513, 257, 129, 65])


def exists_over(p, t, n):
    """Is there a linear T of N sharing over F_p with one share each? Rows lie in F_p^T, and the secret is entry 0."""
    vecs = list(product(range(p), repeat=t))
    spans = lambda rows: any(tuple(sum(k * r[i] for k, r in zip(ks, rows)) % p for i in range(t)) == (1,) + (0,) * (t - 1)
                             for ks in product(range(p), repeat=len(rows)))
    return any(all(spans(s) for s in combinations(rows, t)) and not any(spans(s) for s in combinations(rows, t - 1))
               for rows in combinations(vecs, n))


check("by search, no 2 of 3 sharing with one share each exists over F_2", not exists_over(alt(2, 3), 2, 3))

print("\n8. Linear votes (Lean: slots, pool, material, noBlame, blame)")
slots = lambda n, t, g: (n - g) // (t - g + alt(0, 1))
print("   completions r(g): " + ", ".join(f"{slots(n, t, g)} at g = {g}, {t} of {n}" for t, n, g in
                                          [(17, 25, 8), (17, 25, 9), (17, 25, 16), (67, 100, 33), (67, 100, 34), (67, 100, 66)]))
check("1, 2, 9 at 17 of 25", [slots(25, 17, g) for g in (8, 9, 16)] == [1, 2, 9])
check("1, 2, 34 at 67 of 100", [slots(100, 67, g) for g in (33, 34, 66)] == [1, 2, 34])
check("with one vector a slot, split votes give the key in 2 slots at g = 8, 17 of 25 and g = 33, 67 of 100",
      [ceil((t - g) / (n - t - alt(0, 5))) for t, n, g in [(17, 25, 8), (67, 100, 33)]] == [2, 2])
p, rng = 101, random.Random(2)
poly = lambda: [rng.randrange(p) for _ in range(5)]
at = lambda f, x: sum(a * x**k for k, a in enumerate(f)) % p
through = lambda pts, x: sum(y * np.prod([(x - b) * pow(a - b, -1, p) % p for b in pts if b != a], dtype=object) for a, y in pts.items()) % p
key = poly()
known = {x: at(key, x) for x in (1, 2)}
for done, rest in [((3, 4, 5), (6, 7)), ((5, 6, 7), (3, 4))][:alt(2, 1)]:
    nonce, c1, c2 = poly(), 17, 40
    votes = {x: (at(nonce, x) + c1 * at(key, x)) % p for x in (1, 2) + done}
    known.update({x: (through(votes, x) - at(nonce, x) - c2 * at(key, x)) * pow(c1 - c2, -1, p) % p for x in rest})
check("5 of 7 modulo 101: two slots with split votes give a leader with 2 shares the key", len(known) >= 5 and through(known, 0) == key[0])
cover = [ceil((n - t + alt(2, 4)) / 2) for t, n in CELLS]
check("cheaters that no judge can name: 2, 2, 3, 5, 18", cover == [2, 2, 3, 5, 18])
check("at T = 2f + 1 of N = 3f + 1 blame fails from f = 2", min(f for f in range(1, 50) if 3 * f + 1 + alt(2, 3) <= 4 * f + 1) == 2)
p, n, d = 11, 7, 4
ya, yb = alt({1, 2}, {1}), {3, 4}
shift = lambda x: x * (x - 5) * (x - 6) * (x - 7) % p
value = lambda b, x: (3 + sum(c * x ** (k + 1) for k, c in enumerate(b))) % p
run_a = Counter(tuple((value(b, x) + (shift(x) if x in ya else 0)) % p for x in range(1, n + 1)) for b in product(range(p), repeat=d))
run_b = Counter(tuple((value(b, x) - (shift(x) if x in yb else 0)) % p for x in range(1, n + 1)) for b in product(range(p), repeat=d))
check("5 of 7 modulo 11: parties 1, 2 cheating and parties 3, 4 cheating show the same votes", run_a == run_b)

tau, zeta, gen = alt(TAU, 39), 1753, 10
cosets = (Q - 1) // 512
assert pow(zeta, 256, Q) == Q - 1 and all(pow(gen, (Q - 1) // r, Q) != 1 for r in (2, 3, 11, 31))
reps = np.array([pow(gen, j, Q) for j in range(cosets)], dtype=np.int64)
sym = np.zeros((tau + 1, cosets), dtype=np.longdouble)
sym[0] = 1
period = np.zeros(cosets, dtype=np.longdouble)
for i in range(256):
    c = np.cos(2 * np.pi * (reps * pow(zeta, i, Q) % Q).astype(np.longdouble) / Q)
    sym[1:] += c * sym[:-1]
    period += 2 * c
phi = (sym[tau] / np.longdouble(comb(256, tau))).astype(float)
total = 512 * float(np.abs(phi).sum())
corr = np.fft.irfft(np.conj(np.fft.rfft(phi)) * np.fft.rfft(period.astype(float)), cosets)
top = max(float(corr.max()), 512 * float(phi.sum()))
print(f"   challenge modulo a prime factor: the nonzero frequencies sum to 2^{log2(total):.2f}; largest mass (1 + 2^{log2(top):.1f}) / q")
check("2^-92.19, so no value has mass above (1 + 2^-92) / q", round(log2(total), 2) == -92.19)
check("the largest mass is (1 + 2^-100.2) / q", round(log2(top), 1) == -100.2)


def phi_exact(t):
    s = [mpmath.mpf(1)] + [mpmath.mpf(0)] * TAU
    for i in range(256):
        c = mpmath.cospi(mpmath.mpf(2 * (t * pow(zeta, i, Q) % Q)) / Q)
        for k in range(TAU, 0, -1):
            s[k] += c * s[k - 1]
    return s[TAU] / comb(256, TAU)


check("the five largest terms agree with 400-digit arithmetic to six digits",
      all(abs(phi_exact(int(reps[j])) / phi[j] - 1) < 1e-6 for j in np.argsort(-np.abs(phi))[:5]))
check("256 eps = 2^-15.0 and 1,280 eps = 1.5e-04", round(log2(alt(256, 128) / Q), 1) == -15.0 and f"{1280 / Q:.1e}" == "1.5e-04")

print("   least squares")
tau = alt(TAU, 60)
check("(b) spectrum: 128 exp(-2 (0.02)^2 Q / tau^2) < 2^-25 at Q = 2^26", 128 * exp(-8e-4 * 2**26 / tau**2) < 2.0**-25)
check("(b) rounding: 3072 exp(-0.98 * 72 / 8) < 0.46", 3072 * exp(-0.98 * alt(72, 70) / 8) < 0.46)
check("(b) 2^29.7 answers at sigma = 24,500", round(log2(72 * 24500**2 / tau), 1) == 29.7)
check("(c) spectrum: 256 exp(-2^-19 Q / tau^2) < 2^-31 at Q = 2^35", 256 * exp(-(2.0**16) / tau**2) < 2.0**-31)
check("(c) 1.016 * 0.492 < 1/2, with 1 + 16 * 2^-9.99 < 1.016", 1.016 * alt(0.492, 0.493) < 0.5 and 1 + 16 * 2**-9.99 < 1.016)
check("(c) energy: 1536 exp(-2e-4 Q / 16^4) < 2^-140 at Q = 2^35", 1536 * exp(-2e-4 * 2**35 / alt(16, 17) ** 4) < 2.0**-140)
check("(c) rounding: 3072 exp(-75 * 0.492^2 / 2.02) < 0.39", 3072 * exp(-alt(75, 72) * 0.492**2 / 2.02) < 0.39)
check("(c) 2^35.0 answers for uniform low bits", round(log2(75 * G2**2 / 3 / tau), 1) == 35.0)
check("tau (eta + 2^12) and gamma2 lie below q / 4", TAU * (4 + 2 ** alt(12, 16)) < Q / 4 and G2 < Q / 4)

print("9. Local pieces under any test (Lean: noKeyFree, noKeyFreeExact)")
side = 2 * (G1 - BETA) - 1
check("the box is a fraction 2^-3838.9 of the group", round(alt(N1, 1024) * log2(side / Q), 1) == -3838.9)
roots = floor(128 * log2(alt(TAU, 60)) / log2(Q))
check("a challenge vanishes at 31 roots at most, so 1,125 coordinates count", (roots, 5 * (256 - roots)) == (31, 1125))
walks = 2 ** alt(41, 38)
mass = 1 + 2 * sum((mpmath.sinpi(mpmath.mpf(9 * j) / Q) / (9 * mpmath.sinpi(mpmath.mpf(j) / Q))) ** (2 * walks)
                   for j in range(1, 40)) + Q * exp(-10 / 3 * (2 * pi * 40 / Q) ** 2 * 2 * walks)
bound = N1 * log2(side) + 1125 * (log2(mass) - log2(Q))
print(f"   m = 2^{log2(walks):.0f}: q times the collision chance of a coefficient is {float(mass):.6f}, box term 2^{bound:.1f}")
check("at m = 2^41 the box term is below 2^-273", mass < 1 + 5.3e-4 and bound < -273)
check("an error of 2^-47 a response forces a pass rate below 2^-272",
      18 * 2**41 * 2.0 ** -alt(47, 45) < 1 and -273 - log2(max(1 - 18 * 2**41 * 2.0 ** -alt(47, 45), 1e-9)) < -272)
small, box = 7, {0, 1}
views = {s: Counter((x, (x + y + s) % small) for x, y in product(range(small), repeat=2) if (x + y + s) % small in box)
         for s in range(alt(small, 1))}
unit_walks = 2 ** alt(35, 33)
unit_col = 1 / mpmath.sqrt(2 * mpmath.pi * 2 * unit_walks * 20 / 3)
unit_term = N1 * (log2(side) + float(mpmath.log(unit_col, 2)))
check("for a unit challenge m = 2^35 gives a box term of 2^-889 (normal approximation)", round(unit_term) == -889)


def box_term(m):
    """log2 of the bound on the box term from 1,125 coordinates, and of the box term of a unit challenge, at m responses."""
    ring = 1 + 2 * sum((mpmath.sinpi(mpmath.mpf(9 * j) / Q) / (9 * mpmath.sinpi(mpmath.mpf(j) / Q))) ** (2 * m) for j in range(1, 40))
    return N1 * log2(side) + 1125 * (log2(ring) - log2(Q)), N1 * (log2(side) - log2(2 * pi * 2 * m * 20 / 3) / 2)


check("the two terms fall below 1 between m = 2^39.2 and 2^39.3, and between 2^33.6 and 2^33.7",
      box_term(round(2 ** alt(39.2, 39.4)))[0] > 0 > box_term(round(2**39.3))[0] and box_term(2**33.6)[1] > 0 > box_term(2**33.7)[1])
check("read as an absolute error, 2^-47 at m = 2^41 gives only p <= 0.29, rounded up", ceil(100 * 18 * 2**41 * 2.0 ** -alt(47, 46)) == 29)
check("uniform pieces modulo 7 give one view for all 7 shifts, at pass rate 2/7",
      len(views) == small and len({tuple(sorted(v.items())) for v in views.values()}) == 1
      and Fr(sum(views[0].values()), small**2) == Fr(len(box), small))

print("10. After the opening of w1 (Lean: caught)")
n2, sides = N1 + 1536, [(N1, 2 * G1), (1536, 2 * G2)]
left = 20 * N1 - 1536 * log2(alt(16, 44))
theta = exp(-(log(2 * 2 ** alt(10, 64)) + sum(k * log((w + 1) / w) for k, w in sides)) / n2)
small = -n2 * log2(1 - theta)
print(f"   bits left {left:,.0f}; 1 - theta = {1 - theta:.5f}; a small box is 2^-{small:,.0f} of the whole")
check("w1 leaves 19,456 bits", round(left) == 19456)
check("at C = 2^10, 1 - theta = 0.0027 and a small box is 2^-24,020 of the whole", round(1 - theta, 4) == 0.0027 and round(small, -1) == 24020)
check("so it holds 2^-4,560 lattice points on average", round(small - left, -1) == 4560)
check("a uniform nonce with half the variance lacks 640 bits, and a pair still needs 1,627 calls",
      floor(-N1 * log2(1 + 2**-20 - 2 ** (-alt(640, 600) / N1)) - 640) == 1627)
check("long strings: more than 2,539 calls at 10 bits", floor(2 * N1 * log2(2 / (1 + 2**-20)) - 2 * alt(10, 20)) == 2539)

print("11. Degree 3, just past the wrap (Lean: nearWrap, stockDegreeThree)")


def all_colours(d, v):
    return sum((-1) ** j * comb(d + 1, j) * Fr(d + 1 - j, d + 1) ** v for j in range(d + 2))


over, strip = 8 * (2 * G1 - 1) - Q, alt(1023, 600)
share = Fr(Q * Q * strip * (strip + 1), 2 * G1) / (16 * strip - over) / Fr((2 * G1) ** 2 - 1, 12)
worst = {t: max((v - 3) / all_colours(3, v) for v in range(4, t + 1)) for t in (17, 67)}
print(f"   overshoot {over:,}; factor {float(share):.4f}; C = " + ", ".join(f"{float(c):.2f} at T = {t}" for t, c in worst.items()))
check("the parts that meet all four colours carry at most 0.094 of the variance", round(float(share), 3) == 0.094)
check("the weakest party hides at most 0.26 at T = 17 and 0.14 at T = 67",
      [ceil(100 * (3 + c * share) / t) for t, c in worst.items()] == [26, 14])
check("four colours on five parties all show with chance 240/1024, by enumeration",
      all_colours(3, alt(5, 6)) == Fr(sum(len(set(c)) == 4 for c in product(range(4), repeat=5)), 4**5))

print("12. Further checks for joint.md")
mpmath.mp.dps = 50
clip_sigma = alt(124000, 125000)
clip_eps = mpmath.erfc(mpmath.mpf((Q - 1) // 2) / 2 / clip_sigma / mpmath.sqrt(2))
clip_term = 4 * clip_eps * ((Q - 1) // 2) ** 2 / mpmath.mpf(clip_sigma) ** 2
print(f"   clip at (q - 1) / 2, sigma = {clip_sigma:,}: eps = {mpmath.nstr(clip_eps, 2)}, added term {mpmath.nstr(clip_term, 2)}")
check("eps = 4.8e-64 and the added term is 2.2e-60", mpmath.nstr(clip_eps, 2) == "4.8e-64" and mpmath.nstr(clip_term, 2) == "2.2e-60")
top = (Q - 1) // 8 + alt(0, 1)
centred = lambda v: v - Q if v > Q // 2 else v
parity3 = lambda k: centred(top * (k - 2 * comb(k, 2) + 4 * comb(k, 3)) % Q)
span = lambda t: max(parity3(k) for k in range(t + 1)) - min(parity3(k) for k in range(t + 1))
last = max(t for t in range(4, 40) if all(span(u) <= 2**20 - 1 for u in range(4, t + 1)))
mean17 = sum(comb(17, k) * parity3(k) for k in range(18)) / 2**17
var17 = sum(comb(17, k) * (parity3(k) - mean17) ** 2 for k in range(18)) / 2**17
hid17 = sum(comb(16, k) * ((parity3(k + 1) - parity3(k)) / 2) ** 2 for k in range(17)) / 2**16
print(f"   integer parity of degree 3: inside the standard's width up to T = {last}; each of 17 hides {hid17 / var17:.10f} of it")
check("up to T = 25, and each of 17 parties hides all but 3e-9", last == 25 and 2e-9 < 1 - hid17 / var17 < 4e-9)
lam = 0.31
many = 0.19 * sum(exp(-lam) * lam**j / factorial(j) for j in range(alt(8, 9), 60))
check("a pass explained by eight or more further challenges has chance 2^-31.6", round(log2(many), 1) == -31.6)
q5 = 5


def fold(leak=False):
    runs = []
    for x1, x2, x3 in product((0, 1), repeat=3):
        for r, r1, r2 in product(range(q5), repeat=3):
            r2 = 0 if leak else r2
            u = (r + x1 * x2) % q5
            s1, s2 = (x1 + 2 * r) % q5, (x2 - 2 * u) % q5
            u1, u2 = (r1 + s1 * x3) % q5, (r2 + s2 * x3) % q5
            y = ((s1 + 2 * r1) + (s2 + 2 * r2) + (x3 - 2 * u1 - 2 * u2)) % q5
            assert y == x1 ^ x2 ^ x3
            runs.append((((x1, r, r1), (x2, r2, u), (x3, u1, u2)), y))
    return [entropy_given([(v[:h] + v[h + 1:], y) for v, y in runs]) for h in range(3)]


check("three parties fold XOR shares into a sum modulo 5 with one correlated OT per pair: each coalition lacks 1 bit",
      all(abs(v - 1) < 1e-12 for v in fold(alt(False, True))))
m11 = 11
for t in (3,):
    pts = []
    for xs in product((-1, 1), repeat=t):
        for us in product(range(alt(m11, 1)), repeat=comb(t, 2)):
            views = [[xs[i]] for i in range(t)]
            for (i, j), u in zip(combinations(range(t), 2), us):
                views[i].append(u)
                views[j].append((xs[i] * xs[j] - u) % m11)
            pts.append((tuple(map(tuple, views)), sum(a * b for a, b in combinations(xs, 2))))
    var_all = cond_var([(0, y) for _, y in pts])
    hid_all = [cond_var([(v[:h] + v[h + 1:], y) for v, y in pts]) for h in range(t)]
check("all products of two signs, one OLE modulo 11 each, 3 parties: the hidden variances sum to 2 Var", sum(hid_all) == 2 * var_all)
pieces4 = list(product(range(alt(7, 14)), range(7), range(7), range(7)))
h4 = [entropy_given([(x[:h] + x[h + 1:], sum(x)) for x in pieces4]) for h in range(4)]
check("four uniform pieces of width 6 meet the box form with no call: the sum of 2^H is 28 = W + m, by enumeration",
      abs(sum(2**v for v in h4) - 28) < 1e-9)

print(f"\n{count - len(failed)} of {count} checks hold")
sys.exit(0 if len(failed) == (count if CONTROLS else 0) else 1)
