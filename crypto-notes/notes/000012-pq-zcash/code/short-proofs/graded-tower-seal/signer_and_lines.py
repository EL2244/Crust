# signer_and_lines.py : the signer's bounds (Appendix E) and the lossy-line counts (Appendix F).
# Bits are rounded down.
from fractions import Fraction
from math import e, exp, floor, isqrt, lgamma, log, log2, sqrt

p = 2.0**-256


def down(x, places=2):
    return "%.*f" % (places, floor(x * 10**places) / 10**places)


def bits(bound):
    """log2 of the budget at which an increasing bound reaches 1."""
    lo, hi = 0.0, 200.0
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if bound(2**mid) < 1 else (lo, mid)
    return lo


# ---- Lemma (cover, many keys) ----


def covered(g):
    """The mean covered share of an index that has signed g times."""
    return (1 - (1 - 1 / 256) ** g) ** 26


MEAN = 1 + 2.0**-20
w = [exp(g * log(MEAN) - MEAN - lgamma(g + 1)) * covered(g) for g in range(150)]  # the rest is below 2^-800
X = sum(w)


def bracket(x, g0, y):
    """The lemma's bracket, without exp(-2^22)."""
    s = 2.0**64 * y / (g0 / 256) ** 26
    x0 = X * (exp(y) - 1) / y
    return sum(w[g0 + 1 :]) + exp(-s * (x - x0)) / (e * s)


B = bracket(2.0**-141, 28, 1.6)
# A list of 2^20 digests hits an index g times with probability at most (2^-44)^g / g!.
SMALL = sum(exp(-44 * g * log(2) - lgamma(g + 1)) * covered(g) for g in range(1, 20))


def excess(full, small):
    """A bound on E (2^-11 max f_u - 2^-152)^+, for keys that sign 2^64 and 2^20 messages."""
    return 2.0**-11 * (full * B + small * SMALL)


print("cover, in log2: X %.2f, bracket %.2f, mean share after 2^20 digests %.2f" % (log2(X), log2(B), log2(SMALL)))
print("       log2 (e_2 - 2^-152) at 2^30 keys %.2f" % log2(excess(2**30, 0)))

# ---- Theorem B' of the wide signer's page with that lemma, alone and with hosts' keys ----


def whole_inputs(name, terms, idle):
    classical = bits(lambda C: C * sum(terms) + idle)
    quantum = bits(lambda T: 2 * T * sum(map(sqrt, terms)) + sqrt(2**20 * sum(terms) + idle))
    print("%s: classical %s, quantum %s, log2 idle bound %.2f" % (name, down(classical), down(quantum), log2(idle)))


U = 2.0**30
whole_inputs("random functions, 2^30 keys", [2.0**-176, 2.0**-152 + excess(U, 0)], 5 * U * U * p / 2)
N = 2.0**46 + 2.0**31
whole_inputs(
    "with 2^46 hosts and plans", [2.0**-176, 2.0**-152 + excess(U, 2**46)] + 4 * [N * p], (5 / 2 + 2 + 4) * N * N * p
)

# ---- The cipher form ----

NU = 2**-239.9


def cipher_form(full, small):
    keys = [(full, 2.0**64), (small, 2.0**20)]
    U = full + small
    signed = sum(count * Q for count, Q in keys)
    n1 = sum(count * min(2**69.6, 2**13.9 * (Q + 1)) for count, Q in keys)
    n2 = sum(count * min(2**68.9, 2**9.1 * (Q + 1)) for count, Q in keys)
    assert signed <= 2**105 and n1 <= 2**110
    eps = [5 * U * p, signed * p, 2.0**-176, max(2.0**-152, n1 * p) + excess(full, small)]
    lam = [x + NU + 10 * U * p for x in eps]
    h = (n1**2 + n2**2 + 2 * U * n1 + 5 * U**2) * p / 2

    def root(T, C):
        delta, eta = (T + C) * sqrt(128 * p), 2.01 * (T + C) * p
        delta1 = 4 * T * sqrt(eta) + 4.3 * sqrt((T + 1) * C * eta)
        phi = delta + delta1 + (1 + 2 * (delta + delta1 + sqrt(eta))) * (2 * T + sqrt(C)) * 2**-95.9
        return 2 * T * sum(map(sqrt, lam)) + phi + sqrt(C * sum(lam) + h)

    classical = bits(lambda C: C * (sum(lam) + 2.0**-177 + NU) + C * C * n1 * 2.0**-437 + C**3 * p * p / 5 + h)
    return down(classical), down(bits(lambda T: root(T, 2.0**72))), log2(h)


for a, b in (30, None), (30, 46), (34, None), (40, None):
    name = "2^%d keys" % a + (" and 2^%d small ones" % b if b else "")
    print(
        "cipher form, %s: classical %s, quantum %s beside 2^72 calls, log2 h %.2f"
        % (name, *cipher_form(2.0**a, 2.0**b if b else 0))
    )

# ---- Lossy lines, in exact arithmetic ----

Q = 2**64
# name, log2 |F|, n, k + r, w, columns opened, grinding, A. The sizes are those of
# ../folded-tower-openings/seed_pairs.py.
SHAPES = [
    ("short tower's V", 128, 51200, 1472, 644, 25, 13, 16627),
    ("short tower's S", 128, 51200, 1578, 596, 25, 15, 17304),
    ("seal's V", 128, 53248, 1792, 644, 26, 17, 19290),
    ("seal's S", 128, 55296, 1930, 596, 27, 15, 19904),
    ("Pool", 192, 131072, 597, 96, 16, 16, 26557),
    ("Seal", 192, 229376, 608, 48, 14, 20, 44333),
    ("Big", 192, 16384, 1057, 48, 32, 14, 6848),
    ("Mid", 192, 43008, 738, 96, 21, 16, 12345),
]


def lg(x):
    return log2(x.numerator) - log2(x.denominator)


for name, lq, n, kr, rows, t, grind, A in SHAPES:
    d = kr - 1
    b = isqrt(441 * n * d // 400) + 1  # the least integer above 1.05 sqrt(nd)
    eta = Fraction(A, n) ** 3 - Fraction(d, n)
    assert d < b <= A <= n and 400 * b * b >= 441 * n * d and eta > 0
    lossy = (1 + Fraction(n - d - 1, A - b + 1)) / eta
    curve = Fraction(8, 3) * (rows - 1) * n * n * Fraction(21, 2) ** 3 / d
    seeds = lossy / Q + (curve / Q) ** 90  # every shape has r + 1 >= 90
    points = (Fraction(A - 1, n) ** t + Fraction(t, 2**lq)) / 2**grind
    print(
        "%-15s A %5d b %5d  log2 E_lambda %.1f (with no loss %.1f) log2 E_c %.1f  seeds %s points %s weaker %s"
        % (
            name,
            A,
            b,
            lg(lossy),
            lg((n - d) / eta),
            lg(curve),
            down(-lg(seeds), 1),
            down(-lg(points), 1),
            down(-lg(max(seeds, points)), 1),
        )
    )
