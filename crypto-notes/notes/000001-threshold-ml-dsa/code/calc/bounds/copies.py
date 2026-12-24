"""Numbers for proofs/lower-bounds/copies.md and the notes on counts, copies and prepared nonces.

Run:  python3 copies.py              prints the tables and checks each printed figure
      python3 copies.py --controls   changes constants of the model; each check must then fail
"""
import random
import sys
from fractions import Fraction
from itertools import combinations
from math import ceil, comb, erfc, exp, log, log2

import numpy as np

CONTROLS = "--controls" in sys.argv
Q, TAU = 8380417, (40 if CONTROLS else 49)
SIZES = [(3, 5), (17, 25), (67, 100)]
failed, count = [], 0


def check(name, holds):
    global count
    count += 1
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        failed.append(name)


def ctl(true, wrong):
    return wrong if CONTROLS else true


# ---- 1. One nonce, two challenges (Lean: nonceInt, nonceShort, nonceShare) ----
print("1. One nonce under two challenges")
rng = random.Random(1)


def challenge():
    c = [0] * 256
    for i in rng.sample(range(256), 49):
        c[i] = rng.choice((-1, 1))
    return np.array(c, dtype=np.int64)


def matrix(a):
    """Multiplication by a in Z[X]/(X^256 + 1)."""
    k, e = np.indices((256, 256))
    return np.where(e <= k, 1, -1) * a[(k - e) % 256]


def recover(size):
    c, d = challenge(), challenge()
    s = np.array([rng.randint(-size, size) for _ in range(256)], dtype=np.int64)
    y = np.array([rng.randrange(Q) for _ in range(256)], dtype=np.int64)
    gap = ((y + matrix(c) @ s) % Q - (y + matrix(d) @ s) % Q + Q // 2) % Q - Q // 2
    return bool((np.rint(np.linalg.solve(matrix(c - d).astype(float), gap.astype(float))) == s).all())


check("20 pairs of responses modulo q give secrets of size 4 and 42,757",
      all(recover(ctl(size, Q // 2)) for size in (4, 42757) for _ in range(10)))
check("the largest size with no exception is 42,757", (Q - 1) // 2 // (2 * TAU) == 42757)
roots = int(128 * log(4 * TAU) / log(Q))
print(f"   c - c' vanishes at {roots} roots of X^256 + 1 modulo q at most")
check("at most 42 roots, so 214 of 256 slots are always fixed", (roots, 256 - roots) == (42, 214))

# The value c(r) at a root r has the Fourier coefficient e_tau(cos(2 pi j r^i / q))/C(256, tau) at j. It depends on j
# only modulo the powers of r, which leaves (q - 1)/512 classes; 10 generates the units modulo q.
classes = (Q - 1) // 512
j = np.array([pow(10, k, Q) for k in range(classes)], dtype=np.int64)
W = ctl(49, 3)
e = np.zeros((W + 1, classes))
e[0] = 1
for i in range(256):
    x = np.cos(2 * np.pi * (j * pow(1753, i, Q) % Q) / Q)
    e[1:] = e[1:] + x * e[:-1]
phi = e[W] / comb(256, W)
two, one = 256 * (1 + 512 * float((phi ** 2).sum())), 256 * (1 + 512 * float(np.abs(phi).sum()))
print(f"   c - c' is not a unit with chance at most {two:.1f}/q for two fresh challenges, {one:.1f}/q if one is fixed")
check("256.0/q = 2^-15.0 in both cases", (round(two, 1), round(one, 1), round(log2(one / Q), 1)) == (256.0, 256.0, -15.0))

# ---- 2. The shared budget (Lean: sureBudget, shareAt17Of25, marks, windows, pieces) ----
print("\n2. One budget for all honest parties")


def bound(ell, tau, n, v, s, b):
    return 2 * ell * 256 * exp(-tau * n / (8 * v + 16 * tau * s * s + 2 * tau * (b + tau * s)))


eps = bound(6, TAU, 2 ** 26, 6000 ** 2, 68, 48000)
print(f"   2^26 responses at 17 of 25 fail with chance {eps:.3f}; a ninth is {ceil(2 ** 26 / 9):,}")
check("failure 0.047, below 1/16, and 7,456,541 per party", round(eps, 3) == 0.047 and ceil(2 ** 26 / 9) == 7456541)
check("Gaussian pieces pass 48,000 in 2^26 attempts with chance below 1e-4",
      2 ** 26 * 1536 * erfc(ctl(48000, 42000) / 5942 / 2 ** 0.5) < 1e-4)
check("at size 1,024 the failure is below 1/16 after 2^28 responses and above 1 after 2^26",
      bound(6, TAU, 2 ** ctl(28, 27), 6000 ** 2, 1024, 48000) < 1 / 16 and bound(6, TAU, 2 ** 26, 6000 ** 2, 1024, 48000) > 1)
check("at size 1,024 and 2^28 responses the failure stays below 1/16 under a test that accepts 99%, and uncut pieces add under 3e-4",
      bound(6, TAU, 2 ** 28, (6000 ** 2 + ctl(0.02, 0.4) * TAU * 1024 ** 2) / 0.99, 1024, 48000) < 1 / 16 and
      2 ** 28 * 1536 * erfc(48000 / 5942 / 2 ** 0.5) < 3e-4)
wide = [12.8 * (17 * 17) ** 0.5, 12.8 * (25 * 10) ** 0.5]
check("s2 of Nilas at 17 and Flurry at 25 has deviation 218 and 202, and passes the size 1,024 for under 1% of keys",
      [round(d) for d in wide] == [218, 202] and all(1536 * erfc(ctl(1024.5, 900) / d / 2 ** 0.5) < 0.01 for d in wide))
check("pieces of a nonce of width 24,500 have width 5,942 at T = 17", round(24500 / ctl(17, 16) ** 0.5) == 5942)


def rows(t, n, s):
    """Sessions of s parties, in units of the ceiling: the bound for any rule, and for rules that read sizes alone."""
    m, h = n - t + ctl(1, 2), s - t + 1
    return Fraction(t * h, s * (m // h)), Fraction(t * h * h, s * m)


print("   T of N      T live   middle (any rule; sizes alone)   all live   ratio")
table = []
for (t, n), mid in zip(SIZES, (4, 21, 84)):
    low, (a, b), top = rows(t, n, t)[0], rows(t, n, mid), rows(t, n, n)[0]
    table.append((low, round(float(a), 2), round(float(b), 2), round(float(top), 2), float(top / low)))
    print(f"   {t} of {n}".ljust(15) + f"{low}".ljust(9) + f"{mid}: {float(a):.2f}; {float(b):.2f}".ljust(33)
          + f"{float(top):.2f}".ljust(11) + f"{float(top / low):.1f}")
check("shares 1/3, 1/9, 1/34", [r[0] for r in table] == [Fraction(1, 3), Fraction(1, 9), Fraction(1, 34)])
check("middle sizes 1.5, 4.05, 14.36 for any rule and 1.0, 2.25, 7.6 by sizes",
      [r[1:3] for r in table] == [(1.5, 1.0), (4.05, 2.25), (14.36, 7.6)])
check("all live 1.8, 6.12, 22.78, which is 5.4, 55 and 775 times the share",
      [(r[3], round(r[4], 1 if r[4] < 10 else None)) for r in table] == [(1.8, 5.4), (6.12, 55), (22.78, 775)])
worst = max(a / b for t, n in SIZES for a, b in (rows(t, n, s) for s in range(t, n + 1)))
check("rules that read sizes lose less than a factor 2", 1.8 < worst < 1.9)

kinds = [(s, c) for s in (3, 4, 5) for c in (0, 1, 2) if s - c <= 3]
price = ctl(Fraction(4, 3), Fraction(5, 4))
check("no copies at 3 of 5: six kinds of session weigh at most their price, 11b/3 against 9b",
      len(kinds) == 6 and all(Fraction(s, s - c) <= price * c + Fraction(s - c, 3) for s, c in kinds)
      and 2 * price + 1 == Fraction(11, 3))
check("one group may grant a whole reserve from 4, 21, 84 helpers",
      [next(r for r in range(t, n + 9) if 2 * (r - t + 1) > n - t + ctl(1, 3)) for t, n in SIZES] == [4, 21, 84])


def windows(n, h, x):
    return all(sum(p in {(w * h + k) % n for k in range(h)} for w in range(n * x // h + ctl(0, 1))) <= x for p in range(n))


check("windows ask no process more than X times, n up to 12", all(windows(n, h, x) for n in range(1, 13)
                                                                  for h in range(1, n + 1) for x in range(1, 6)))


def cliques(n, m):
    return sum(comb(n // m + (i < n % m), 2) for i in range(m))


def turan(n, m):
    """The least number of pairs such that each set of m + 1 points contains one, by search."""
    pairs = list(combinations(range(n), 2))
    sets = [set(combinations(s, 2)) for s in combinations(range(n), m + 1)]
    return next(k for k in range(len(pairs) + 1) if any(all(s.intersection(f) for s in sets) for f in combinations(pairs, k)))


check("Turan's count of pairs equals a search, n up to 7",
      all(turan(n, m) == cliques(n, m + ctl(0, 1)) for n in range(3, 8) for m in range(2, n)))
pieces = [(cliques(n, n - t), ceil(Fraction(t, n - 2) * comb(n, 3) / comb(n - t, 2)), comb(n, t - ctl(1, 2))) for t, n in SIZES]
print("   pieces for 1, 2 (at least) and N - T lost memories: " + "; ".join(f"{a}, {b}, {c:.7g}" for a, b, c in pieces))
check("4, 10, 10; 27, 61, 2,042,975; 102, 210, 5.8e26",
      pieces[:2] == [(4, 10, 10), (27, 61, 2042975)] and pieces[2][:2] == (102, 210) and f"{pieces[2][2]:.1e}" == "5.8e+26")

# ---- 3. The tie and the count (Lean: allQuorums, clocked, unclockedUpper, unclockedLower, named) ----
print("\n3. Batches that silent parties block, at N = 3a + 1 with 2a corrupt")


def shrink(g, m):
    best, below, weighted = 0, 0, 0
    for r in range(g + 1):
        best = max(best, r * m - (r * below - weighted))
        below, weighted = below + comb(g, r), weighted + r * comb(g, r)
    return -(-best // g)


def lower(a):
    m, v = shrink(a + 1, 2 ** ctl(a, a - 1)), 0
    while m > 0:
        m, v = shrink(a + 1, m), v + 1
    return v


def halvings(g, d, u):
    v = 0
    while g // (u + 1) >= d:
        g, v = g // (u + 1), v + 1
    return v


rows3 = [(halvings(a + ctl(1, 9), 1, 1), lower(a), (a + 1) // 2, a) for a in (8, 12, 33)]
for n, r in zip((25, 37, 100), rows3):
    print(f"   N = {n}: bounded delays {r[0]}, unbounded {r[1]} to {r[2]}, named party {r[3]}")
check("3, 3, 5 with bounded delays", [r[0] for r in rows3] == [3, 3, 5])
check("4, 6 and 13 to 17 with unbounded delays", [r[1:3] for r in rows3] == [(4, 4), (6, 6), (13, 17)])
check("repeated division equals the logarithm, g up to 200, u up to 3",
      all((u + 1) ** v * d <= g < (u + 1) ** (v + 1) * d for g in range(1, 201) for d in range(1, g + 1) for u in (1, 2, 3)
          for v in [halvings(g + ctl(0, 1), d, u)]))
low = {a: lower(a) for a in range(1, 401)}
exact = [a for a in low if low[a] == (a + 1) // 2]
print(f"   the two bounds meet at a = {exact}")
check("they meet at a = 1 to 8, 10 and 12", exact == [1, 2, 3, 4, 5, 6, 7, 8, 10, 12])
steps, upper = 200000, ctl(0.5, 0.4)
c = upper - sum(log(1 - x) / log(x) for x in ((k + 0.5) * upper / steps for k in range(steps))) * upper / steps
print(f"   the limit of the lower bound is c a with c = {c:.4f}")
check("c = 0.3508", round(c, 4) == 0.3508)
check("the steps reach floor(c (a + 1) - 1) and 0.35 (a + 1) - 1, a up to 400",
      all(low[a] >= int(c * (a + 1) - 1) and low[a] >= ctl(0.35, 0.38) * (a + 1) - 1 for a in low))
check("a count of 0 takes material for 9, 13, 34 uses",
      [next(u for u in range(1, 99) if halvings(a + ctl(1, 2), 1, u) == 0) for a in (8, 12, 33)] == [9, 13, 34])
loss = [log2(comb(3 * a + 1, ctl(2 * a, 2 * a - 1))) for a in (8, 33)]
empty = next(3 * a + 1 for a in range(1, 99) if comb(3 * a + 1, 2 * a) * 26 >= 2 ** ctl(128, 120))
print(f"   guessing the coalition costs {loss[0]:.0f} and {loss[1]:.0f} bits; at 2^-128 the bound is empty from N = {empty}")
check("21 and 89 bits", [round(x) for x in loss] == [21, 89])
check("empty from N = 139", empty == 139)
holding = lambda n, f: sum(comb(n, j) for j in range(f, n + 1))  # sets that hold some coalition of f parties
check("a fixed coalition tests 2^9 and 2^34 sets in a batch", [3 * a + 1 - ctl(2 * a, 2 * a - 1) for a in (8, 33)] == [9, 34])
check("the adaptive attacker makes 2^30 and 2^123 look-ups among 2^22 and 2^90 sets",
      [round(log2(comb(3 * a + 1, 2 * a)) + a + 1) for a in (8, 33)] == [30, 123] and
      [round(log2(holding(3 * a + 1, ctl(2 * a, a)))) for a in (8, 33)] == [22, 90])
once = ((2 * (2 ** 19 - 196) - 1) / 2 ** 20) ** 1280 * ((2 * (261888 - 196) - 1) / 523776) ** ctl(1536, 1024)
check("the square of the pass rate of both norm tests is 1/26", round(once ** -2) == 26)
passes = once * 0.996  # with the limit on hints, whose sampled pass rate is 0.996 (aggregate.out)
check("a(a - 1)/2 rejections in a row have chance 0.2% at a = 8 and 2^-165 at a = 33",
      (round(100 * (1 - passes) ** 28, 1), round(528 * log2(1 - passes))) == (0.2, -165))
# Two challenges shift one coefficient by u and u'. Both tests pass on the overlap of two intervals, which is shorter by
# |u - u'|. We take the coefficients as independent, the low bits as uniform, and u - u' as a sum of 98 key coefficients.
dist = {0: 1.0}
for _ in range(98):
    new = {}
    for x, p in dist.items():
        for k in range(-4, 5):
            new[x + k] = new.get(x + k, 0) + p / 9
    dist = new
gap = ctl(sum(abs(x) * p for x, p in dist.items()), 200.0)
twice = ((2 * (2 ** 19 - 196) - 1 - gap) / 2 ** 20) ** 1280 * ((2 * (261888 - 196) - 1 - gap) / 523776) ** 1536
print(f"   one nonce passes both norm tests under two challenges with chance 1/{1 / twice:.1f}")
check("1/5.6", round(1 / twice, 1) == 5.6)
blind = max(m for m in range(1, 18) if sum(Fraction(r, ctl(34, 24) - m + r) for r in range(1, m + 1)) < 1)
check("a scheduler that reads nothing blocks 7 batches at N = 100 with positive chance", blind == 7)


def secret(n, f, j, slow, eps=Fraction(1, 2 ** 20)):
    """The chances to block j batches of a secret rule, with bounded delays or with unbounded ones (slow), at T = f + 1."""
    g = n - f
    if slow:
        return 1 - sum(Fraction(r, g - j + r) for r in range(1, j + 1)) - j * g * eps / 2
    return 1 - sum(Fraction((g >> k) - (g >> k + 1), f + (g >> k)) for k in range(j)) - j * (f + 1) * eps / 2


chances = [secret(25, ctl(16, 12), 3, 0), secret(100, 66, 5, 0), secret(25, 16, 3, 1), secret(100, 66, 7, 1)]
print("   secret rules are blocked with chance " + ", ".join(f"{float(x):.3f}" for x in chances))
check("0.64, 0.62, 0.27 and 0.12", [int(100 * x) for x in chances] == [64, 62, 27, 12])

# ---- 4. Cold starts ----
print("\n4. Cold starts")
check("a prepared attempt bears 1, 4, 16 restarts and silences", [(n - t) // ctl(2, 1) for t, n in SIZES] == [1, 4, 16])
check("an honest majority serves 3 of 5 alone", [2 * t <= n + ctl(1, 9) for t, n in SIZES] == [True, False, False])
check("half of all coalitions hold half of each set, N up to 9",
      all(2 * sum(comb(s, i) * comb(n - s, f - i) for i in range(f + 1) if 2 * i >= s) >= comb(n, f)
          for n in range(1, 10) for f in range((n + ctl(1, -1)) // 2, n + 1) for s in range(n + 1)))
sig, key = ctl((3309, 1952), (4627, 2592))
check("T signatures of ML-DSA-65 take 10, 56, 222 kB and N keys 10, 49, 195 kB",
      [(round(t * sig / 1000), round(n * key / 1000)) for t, n in SIZES] == [(10, 10), (56, 49), (222, 195)])

print(f"\n{count - len(failed)} of {count} checks hold")
sys.exit(0 if len(failed) == (count if CONTROLS else 0) else 1)
