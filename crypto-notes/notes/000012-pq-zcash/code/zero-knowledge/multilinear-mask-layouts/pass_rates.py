# One draw of challenges that passes tests (1) to (4) of Test W at D = 4 and 8,
# and the sums behind the failure probabilities of Lemmas 2, 4 and 5.
import random
from math import log2

p = 2**31 - 2**24 + 1
K = 7
# E = F[X]/(X^D - 3) is a field for D = 4 and 8, as p = 1 mod 4 and 3 is not a square.
assert p % 4 == 1 and pow(3, (p - 1) // 2, p) == p - 1


def mul(a, b):
    D = len(a)
    c = [0] * (2 * D)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return [(c[i] + 3 * c[i + D]) % p for i in range(D)]


def sub(a, b):
    return [(x - y) % p for x, y in zip(a, b)]


def rank(rows):
    """Rank over E."""
    found = 0
    while rows:
        top, rows = rows[0], rows[1:]
        j = next((j for j, x in enumerate(top) if any(x)), None)
        if j is not None:
            found += 1
            rows = [[sub(mul(top[j], x), mul(row[j], y)) for x, y in zip(row, top)] for row in rows]
    return found


def draw(D, lam):
    rng = random.Random(D)
    const = lambda x: [x] + [0] * (D - 1)
    point = lambda m: [[rng.randrange(p) for _ in range(D)] for _ in range(m)]
    # The D coordinates over F of a vector over E, as D rows.
    coords = lambda v: [[const(x[i]) for x in v] for i in range(D)]

    def eq(theta):
        v = [const(1)]
        for a in theta:
            v = [y for x in v for y in (sub(x, mul(x, a)), mul(x, a))]
        return v

    r_hi, r_lo, tau_lo, rho = point(5), point(K), point(K), point(K)
    w, fold = eq(r_lo), coords(eq(rho))
    # Each test is a name, a matrix that must have full rank, and the degree of its minors.
    tests = [("(1)", coords(eq(r_hi[i : i + 3])), 3 * D) for i in range(3)]
    tests.append(("(2)", [v[lam : 2 * lam] for v in fold + [w]] + [w[lam - 1 : 2 * lam - 1]], (D + 2) * K))
    tests.append(("(3)", fold + coords(eq(tau_lo)) + coords(w), 3 * D * K))
    for bit in (0, 1):
        padded = [eq(r_lo[:i] + [const(bit)] * (K - i)) for i in range(K + 1)]
        tests.append(("(4)", fold + padded, D * K + K * (K + 1) // 2))
    print(f"D = {D}, K = {K}, free positions [{lam}, {2 * lam})")
    for name, rows, degree in tests:
        print(f"  test {name}: rank {rank(rows)} of {len(rows)}, degree at most {degree}")
    total = sum(degree for _, _, degree in tests)
    print(f"  total degree {total}, which over p is 2^{log2(total / p):.2f}")
    # With only odd positions free, the two weights of test (2) are proportional.
    odd = [v[1::2] for v in fold + [w]] + [w[0::2]]
    print(f"  control, test (2) on the odd positions: rank {rank(odd)} of {len(odd)}")


draw(4, 8)
draw(8, 16)

span = sum(8 * 2.0 ** (i - 128) for i in range(1, 65)) + 8 * 2.0**-65
print(f"Lemma 2(d): 2^{log2(span):.2f}")
# Lemma 5(b) without the queries: four spans, the rest of T1, then T3, T4 and T5.
rest = 4 * 2.0**-59 + 2.0**-109 + 51 * 2.0**-64 + 2.0**-83 + 2.0**-55
print(f"Lemma 5(b), rank tests without the queries: 2^{log2(rest):.2f}")
t, Delta = 76, 19
fail = 134 * t / 2**Delta + 2.0**-54
print(f"Lemma 5(b) at t = {t}, Delta = {Delta}: 2^{log2(fail):.2f}, or 1 in {1 / fail:.2f}")
for attempts in (4, 16):
    print(f"  all of {attempts} attempts fail: 2^{attempts * log2(fail):.2f}")
