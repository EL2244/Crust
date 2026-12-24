"""Constants and terms of proofs/stateless-four-adaptive-quantum.md.

Run: python3 four_keys_quantum_terms.py
"""
from decimal import ROUND_CEILING, ROUND_FLOOR, Decimal, getcontext
from fractions import Fraction
from itertools import product
from math import asin, comb, factorial, lgamma, log, log2, sin, sqrt
from random import Random

Q_ML = 8380417
PRODUCTS = 2 * 5635
LQ16 = 16 * log2(Q_ML)


print("The witness of a check")
c = 1
while 2 ** c < PRODUCTS:
    c += 1
dealers = 4
entries = {
    "contributions": 3 + 3 * 2,  # three of the corrupt dealer, two of each honest one
    "tables": dealers,
    "list and kd0": 2,
    "views": 3,
    "context": 1,
    "links": 1 + (c + 1),
}
W, NU = sum(entries.values()), dealers
print(f"  levels c = {c}; entries {entries}; w = {W}; nu = {NU}; w nu + 2 = {W * NU + 2}")
assert (c, W, NU) == (14, 35, 4)

print("The load of Coin")
mean = 512 - LQ16
exponent = 2.0 ** (mean - 128) / 3  # eta^2 mu / 3 in nats, eta = 2^-64
left = (exponent - LQ16 * log(2)) / log(2)
print(f"  log2 q^16 = {LQ16:.2f}; mean load 2^{mean:.2f}; some element passes (1 + 2^-64) times it with chance 2^-{int(left)}")
assert left > 256
print(f"  control, links of 48 bytes: mean load 2^{384 - LQ16:.2f}, and the same slack must give no bound: {2.0 ** (384 - LQ16 - 128) / 3 < LQ16 * log(2)}")
EPS = log2(PRODUCTS) - LQ16 + log2(1 + 2.0 ** -64)
print(f"  share of lucky values: 11270 (1 + 2^-64) / q^16 = 2^{EPS:.2f}")
mass = 5635 * log2(3 / Q_ML)
print(f"  largest mass of 5635 cubes: 2^{mass:.0f}")
assert mass < -512
print(f"  two of 2^256 seeds with one expansion of 128 bytes, random function: 2^{2 * 256 - 1 - 1024}; a uniform string is an expansion: 2^{256 - 1024}")


# The terms take 150 digits, so that a value just above a tenth of a bit is rounded up, and 355/113 > pi.
getcontext().prec = 150
TWO, PI, rt = Decimal(2), Decimal(355) / 113, Decimal.sqrt
DELTA, SHORT = TWO ** -512, TWO ** -256
EPS_CH = (1 + TWO ** -64) * PRODUCTS / Decimal(Q_ML) ** 16
EPS_P = (1 + TWO ** -100) * 64 / (TWO ** 256 - TWO ** 16)


def bits(v, how=ROUND_CEILING):
    return (v.ln() / TWO.ln()).quantize(Decimal("0.1"), rounding=how)


def chain(q, d, n, eps, wnu, nu):
    s = q + n
    a = 2 * rt(d * q) * (rt(eps) + rt((wnu + 2) * s * DELTA)) + n * rt((nu + 1) * s * DELTA)
    return (a + rt(n * eps + 2 * a * rt(n * eps))) ** 2


def small(q, d, n, j):
    """The root term of Small range with depth for 2^(512 - j) values."""
    return 2 * PI * rt(3 * (2 * q + n) * TWO ** j * DELTA) * (2 * rt(d * q) + n)


def signing(q, d, n, m):
    """The parts of B(y) = outer + (x + sqrt(inner + y))^2 of Theorem Q1, for m signers and Q_s = 2^64."""
    s, s2, dq, qs = q + n, 2 * q + n, d * q, TWO ** 64
    luck = (rt(chain(q, d, n, EPS_P, 23 * 7, 7) + 2 * m * s * DELTA) + rt(m * s * DELTA)) ** 2
    xl = rt(5 * s * n * DELTA) + 2 * rt(dq * n * DELTA)
    phi = (rt((4 * q + 2 * n) * SHORT + 3 * s * n * DELTA) + xl) ** 2
    x = 2 * rt(d * phi) + xl + 4 * rt(s * n * DELTA) + 6 * small(q, d, n, 64)
    err = phi + 9 * s * n * DELTA + PI ** 2 * s2 ** 3 * DELTA
    return luck + qs * TWO ** -238 + TWO ** -255, x, err + qs * Decimal(Q_ML) ** -9


def terms(q, d, n, c, purposes):
    """All but the keys of lists, at N_G = n_pi and Q_k = 2^64."""
    s, n1 = q + n, c * purposes
    theta = (2 * rt(d * q) + rt(n)) ** 2
    r = dict(contributions=n1 * theta * SHORT, checks=chain(q, d, n, EPS_CH, W * NU, NU),
             collisions=4 * (2 * rt(2 * d * q) + rt(n)) ** 2 * s * DELTA,
             fresh=3 * rt(s * purposes * DELTA) + 2 * s * purposes * DELTA, long=4 * n1 * theta * DELTA,
             rest=(12 * n1 * n1 + n + 12 * TWO ** 64 + 1) * SHORT + purposes * TWO ** -205)
    r["eps_R"] = sum(r.values())
    r["other keys"] = (3 * n1 + 6 * c * c * purposes + (1 + 3 * c + 3 * c * c) * purposes) * theta * SHORT
    r["keys of a list"] = (1 + 3 * c * c) * theta * SHORT
    return r, signing(q, d, n, purposes)


def union(r, b, lists, y=Decimal(0)):
    """Theorem R1 (b), and what stands in it beside 17/16 y."""
    add = r["eps_R"] + r["other keys"] + lists * r["keys of a list"] + b[0]
    return add + (b[1] + rt(b[2] + y)) ** 2, add + 17 * b[1] ** 2 + 17 * b[2] / 16


def pair(q, d, n, l):
    return 10 * small(q, d, n, l) + 2 * small(q, d, n, 2 * l), (5 + TWO ** l) * PI ** 2 * (2 * q + n) ** 3 * DELTA / 3


def classes(q, d, n, r, b, log_lists, l, load, y=Decimal(0)):
    """Theorem R8, and what stands in it beside 17/16 y. The binomial is bounded by lists^(r+1) / (r+1)!."""
    crowd = TWO ** (log_lists * (load + 1) - l * load) / factorial(load + 1)
    x, e = pair(q, d, n, l)
    add = r["eps_R"] + r["other keys"] + load * r["keys of a list"] + b[0]
    return crowd + (x + rt(e + union(r, b, load, y)[0])) ** 2, crowd + 17 * (x + b[1]) ** 2 + 17 * (e + add + b[2]) / 16


def choose(q, d, n, r, b, log_lists):
    """The pair (l, r) with the least value beside 17/16 y, by a search in floating point."""
    best, fixed, one = None, float(r["eps_R"] + r["other keys"] + b[0] + b[2]), float(r["keys of a list"])
    for l in range(1, 100):
        x, e = (float(v) for v in pair(q, d, n, l))
        load = max(1, int(2.0 ** (log_lists - l)))
        while True:
            crowd = log_lists * (load + 1) - l * load - lgamma(load + 2) / log(2)
            if crowd < 0:
                value = 2.0 ** crowd + 17 * (x + float(b[1])) ** 2 + 17 * (e + fixed + load * one) / 16
                best = min(best or (value, l, load), (value, l, load))
            if crowd < -300:
                break
            load += max(1, load >> 9)
    return best[1:]


print("Terms, log2, rounded up, at n = 2^80, Q_k = Q_s = 2^64 and N_G = n_pi, with core and the advantages put to zero")
N80 = TWO ** 80
for q, d, c, purposes, counts in ((96, 64, 1, 1, (0, 64)), (128, 40, 1, 1, (0, 20, 32, 64)), (128, 64, 1, 1, (0, 20, 32, 64)),
                                  (128, 40, 4, 1, (0, 32, 64)), (128, 64, 4, 1, (0, 32, 64)), (128, 64, 4, 2 ** 10, (64,)),
                                  (128, 96, 1, 1, (0, 64))):
    tq, td, search = TWO ** q, TWO ** d, TWO ** (q + d - 225)
    r, b = terms(tq, td, N80, c, purposes)
    print(f"  Q 2^{q}, D 2^{d}, c {c}, n_pi {purposes}: " + ", ".join(f"{k} {bits(v)}" for k, v in r.items())
          + f", B(0) {bits(b[0] + (b[1] + rt(b[2])) ** 2)}; search among challenges {q + d - 225}")
    for k in counts:
        u = union(r, b, TWO ** k)
        line = f"    2^{k} lists: R1 (b) {bits(u[0])}, beside 17/16 y {bits(u[1])}"
        assert union(r, b, TWO ** k, search)[0] <= 17 * search / 16 + u[1]
        if k:
            l, load = choose(tq, td, N80, r, b, k)
            v = classes(tq, td, N80, r, b, k, l, load)
            assert classes(tq, td, N80, r, b, k, l, load, search)[0] <= 17 * search / 16 + v[1]
            x, e = pair(tq, td, N80, l)
            line += (f"; l {l}, r {load}, x^2 {bits(x * x)}, e {bits(e)}, R8 {bits(v[0])}, beside 17/16 y {bits(v[1])},"
                     f" under the search by {bits(search / v[1], ROUND_FLOOR)}")
        print(line)
r, b = terms(TWO ** 128, TWO ** 64, N80, 1, 1)
first = lambda goal: min(k for k in range(80) if union(r, b, TWO ** k)[0] > goal)
print(f"  Q 2^128, D 2^64, c 1: R1 (b) passes twice its value for one list at 2^{first(2 * union(r, b, 1)[0])} lists, the search at 2^{first(TWO ** -33)}, and 1 at 2^{first(1)}")
print(f"  there 4 n_Lambda searches for a key at DQ 2^-256 pass 1 at 2^{256 - 192 - 2} lists")
print(f"  there n_ct Theta 2^-256 = 6 c^2 Theta 2^-256 passes 1 at c = 2^{min(k for k in range(60) if 6 * TWO ** (2 * k) * r['contributions'] > 1)}")
r, b = terms(Decimal(0), Decimal(0), N80, 1, 1)
print("  with no query in superposition: " + ", ".join(f"{k} {bits(v)}" for k, v in r.items()) + f", R1 (b) at 2^64 lists {bits(union(r, b, TWO ** 64)[0])}")
print(f"  equal strings drawn ahead, in units of n_1^2 2^-256: {4 / 2 + 2 * 9 / 2 + (9 / 2 + 4 / 2) * 2.0 ** -256:.1f}, under 12; indices: 2^32 (3/q)^5635 = 2^{32 + mass:.0f}")

print("Parallel search for one contribution among N strings: k = Q / D searches on parts of N / k strings, two layers a step")
for big, d, k in ((2 ** 16, 8, 4), (2 ** 24, 64, 16), (2 ** 32, 512, 64)):
    p = sin((2 * (d // 2) + 1) * asin(sqrt(k / big))) ** 2
    bound = (2 * sqrt(d * d * k) + sqrt(k)) ** 2 / big  # Q = k D queries and n = k classical tests
    assert p <= bound
    print(f"  N = 2^{int(log2(big))}, D = {d}, k = {k}: success {p:.5f}, DQ / N {d * d * k / big:.5f}, bound {bound:.5f}, ratio {p / bound:.3f};"
          f" control, the classical count must fail: {p > (k * d + k) / big}")

print("Crowded classes: n strings, 2^l classes, more than r strings in one class")
for n_, l, load in ((4, 3, 1), (5, 3, 2), (7, 2, 3)):
    crowded = Fraction(sum(max(g.count(v) for v in set(g)) > load for g in product(range(2 ** l), repeat=n_)), 2 ** (l * n_))
    bound = Fraction(comb(n_, load + 1), 2 ** (l * load))
    assert crowded <= bound
    print(f"  n = {n_}, l = {l}, r = {load}: chance {float(crowded):.4f}, bound {float(bound):.4f}; control, the exponent r + 1 must fail: {crowded > bound / 2 ** l}")

print("Classes along two views of one table: values of 8 bits, classes of 2 bits")
rng, good, flat, runs = Random(1), 0, 0, 2000
for _ in range(runs):
    p0, p1, p2 = (rng.sample(range(2 ** k), 2 ** k) for k in (8, 8, 6))
    i0, i1 = (lambda v: p0.index(v) >> 6), (lambda v: p1.index(v) >> 6)
    i2 = lambda v: p2.index(p1.index(v) & 63) >> 4
    two = lambda u: p1[i0(u) << 6 | p2[i1(u) << 4 | rng.randrange(16)]]
    one_layer = lambda u: p1[i0(u) << 6 | rng.randrange(64)]
    g = rng.randrange(4)
    u0 = p0[g << 6 | rng.randrange(64)]
    u1 = two(u0)
    good += (i0(u0), i1(u1), i2(two(u1))) == (g, g, g)
    flat += i1(one_layer(one_layer(u0))) == g
assert good == runs
print(f"  two layers carry the class to all three views in {good} of {runs} runs; control, one layer carries it to the third in {flat}")

print("Routing through an expansion: seeds 0..2, expansions in 0..3, values in {0, 1}")


def routed(expand):
    """The distribution of the table on seeds that x -> T(expand(x)) gives for a uniform T."""
    dist = {}
    for t in product((0, 1), repeat=4):
        key = tuple(t[expand[x]] for x in range(3))
        dist[key] = dist.get(key, 0) + Fraction(1, 16)
    return dist


uniform = {k: Fraction(1, 8) for k in product((0, 1), repeat=3)}
same = {e: routed(e) == uniform for e in product(range(4), repeat=3)}
assert all(v == (len(set(e)) == 3) for e, v in same.items())
print(f"  uniform for all {sum(same.values())} one-to-one expansions; control, uniform for {sum(v for e, v in same.items() if len(set(e)) < 3)} of the {sum(len(set(e)) < 3 for e in same)} others")

print("Symbols: two fields, strings 0..4, two candidates for each field")


def symbol(point, cands):
    """A point with a candidate in each field goes to the least numbers, and any other point stays."""
    if all(x in c for x, c in zip(point, cands)):
        return ("numbers",) + tuple(c.index(x) for x, c in zip(point, cands))
    return ("raw",) + point


def own(cands):
    """Whether each symbolic call is read at its own numbers."""
    return all(symbol((cands[0][i], cands[1][j]), cands) == ("numbers", i, j) for i in range(2) for j in range(2))


points = list(product(range(5), repeat=2))
pairs = list(product(range(5), repeat=2))
apart = [(a, b) for a in pairs for b in pairs if a[0] != a[1] and b[0] != b[1]]
rest = [(a, b) for a in pairs for b in pairs if a[0] == a[1] or b[0] == b[1]]
assert all(len({symbol(p, c) for p in points}) == len(points) and own(c) for c in apart)
share = max(Fraction(sum(symbol(p, c)[0] == "numbers" for c in apart), len(apart)) for p in points)
assert share == Fraction(2, 5) ** 2
print(f"  {len(apart)} draws with distinct candidates: one to one, each call at its own numbers, largest share of a point {share}")
print(f"  control, equal candidates must move a call to other numbers: {sum(not own(c) for c in rest)} of {len(rest)} draws")
one = [(a, a) for a in pairs if a[0] != a[1]]
print(f"  control, one kind of candidates for both fields must pass (2/5)^2: {max(Fraction(sum(symbol(p, c)[0] == 'numbers' for c in one), len(one)) for p in points)}")
