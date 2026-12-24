"""Evaluate Theorems 1 and 2 of linear-code-list-recovery in floating point."""

from math import ceil, comb, e, exp, floor, log, log2, sqrt

S = 116  # bits of soundness, so L0 = u^t / 2^S

# u, z, p, t, and the tests (K, beta, D0), each with its coefficient pi.
ROWS = [
    (32, 1024, 0.55, 27, [((24, 1.0, 8), 1)]),
    (32, 1024, 0.642, 31, [((49, 1.4, 7), 1)]),
    (32, 1024, 0.642, 29, [((26, 1.0, 2), 0.67), ((66, 1.5, 16), 0.33)]),
    (32, 2048, 0.75, 29, [((51, 0.9, 8), 1)]),
    (64, 2048, 0.55, 23, [((44, 0.7, 17), 1)]),
]


def mean(K, l, f):
    """E f(D), where D counts the distinct values in K uniform draws from l."""
    P = [1.0] + [0.0] * l
    for _ in range(K):
        P = [0.0] + [(P[d] * d + P[d - 1] * (l - d + 1)) / l for d in range(1, l + 1)]
    return sum(P[d] * f(d) for d in range(1, l + 1))


def test(u, K, beta, D0):
    """The least B that meets (B), the values J(l, 0), and w_max."""
    Z = mean(K, u, lambda d: exp(-beta * max(d, D0)))

    def w(d):
        return exp(-beta * max(d, D0)) / Z

    sd = sqrt(mean(K, u, lambda d: (w(d) - 1) ** 2))

    def root(x):
        return sd * sqrt(sum(comb(K, i) * x**i for i in range(2, K + 1)))

    # root(x)/x rises and (w_max - 1)/x falls, so (B) is tightest where they cross.
    lo, hi = 0.0, u - 1.0
    for _ in range(100):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if root(mid) < w(1) - 1 else (lo, mid)
    J = {l: mean(K, l, lambda d: log(w(d))) for l in range(1, u + 1)}
    return root(hi) / hi, J, w(1)


def envelope(J, x):
    """The lower convex envelope of J at x, and minus its slope there."""
    return min(
        ((J[a] * (b - x) + J[b] * (x - a)) / (b - a), (J[a] - J[b]) / (b - a)) for a in J for b in J if a <= x < b
    )


def log_failure(u, z, p, t, tests, s=S):
    """log2 of the failure bound of Theorem 2. With one test it is Theorem 1's."""
    L0 = u**t / 2**s
    margin = dict.fromkeys(range(1, u + 1), 0.0)
    for (K, beta, D0), pi in tests:  # the coefficients sum to 1
        B, J, _ = test(u, K, beta, D0)
        cost = log(1 + B * (u - 1) / L0) + log(comb(u**t + K - 2, K - 1)) / z
        for l in margin:
            margin[l] += pi * (J[l] - cost)
    spare, k = envelope(margin, p * u)
    assert k >= 0
    return log2(len(tests)) - z * spare / log(2)


print(
    "  u     z      p   t  log2 failure  lower bound  ratio  independent: seeds at p, p at t  tests (K, beta, D0) and pi"
)
for u, z, p, t, tests in ROWS:
    least = next(i for i in range(1, u * z) if i * log2(e * u * z / i) >= S)
    print(
        f"{u:3} {z:5} {p:6} {t:3} {log_failure(u, z, p, t, tests):13.1f} {least:12}"
        f" {t / least:6.2f} {ceil(S / log2(1 / p)):24} {2 ** (-S / t):7.4f}  {tests}"
    )

# The third row: the best pi on a grid, and each test alone at the same t.
u, z, p, t, [(first, _), (second, _)] = ROWS[2]
best = min((log_failure(u, z, p, t, [(first, i / 100), (second, 1 - i / 100)]), i / 100) for i in range(1, 100))
print(
    f"\nThird row: best pi_1 = {best[1]}, log2 failure {best[0]:.1f};"
    f" alone {log_failure(u, z, p, t, [(first, 1)]):.1f} and {log_failure(u, z, p, t, [(second, 1)]):.1f}"
)
print("Independent seeds at p = 0.1 and 0.05:", ceil(S / log2(10)), ceil(S / log2(20)))
f = (1 - 0.55) / (1 + 0.55)
print(f"Bins that the Corollary asks for in the first row, at sigma = 128: {360 * (135 + 128) / f**6:.2e}")

print("\nOther soundness levels at u = 32, p = 0.55:")
for s, z, t, one in ((128, 1024, 30, (28, 1.1, 8)), (256, 1024, 62, (50, 1.9, 5)), (256, 2048, 55, (24, 1.0, 8))):
    print(
        f"  s = {s}, z = {z}, t = {t}, test {one}: log2 failure {log_failure(32, z, 0.55, t, [(one, 1)], s):.1f},"
        f" independent seeds {ceil(s / log2(1 / 0.55))}"
    )


def fewest(u, p):
    """The least t that this key can have, since any floor(pu) challenges survive."""
    return ceil((S + log2(floor(p * u))) / log2(u))


print("Least t for this key in each row:", *(fewest(u, p) for u, _, p, _, _ in ROWS))
n, p = 32768, 0.55
bits = max(n // u * log2(u / floor(p * u)) for u in range(256, n + 1))
print(
    f"At most {n} positions, p = {p}: random lists leave at most {bits:.1f} bits for u >= 256;"
    f" least t for u < 256 is {min(fewest(u, p) for u in range(2, 256))}"
)
need = (log2(comb(n, floor(p * n))) + 150) / (1024 * log2(1 / p) - 27 * log2(32))
print(f"Independent challenges for a union bound over the lists, first row, sigma = 150: {ceil(need)}")

u, z, p, t, [((K, beta, D0), _)] = ROWS[0]
B, J, w_max = test(u, K, beta, D0)
I, k = envelope(J, p * u)
print(f"\nFirst row: w_max = {w_max:.1f}, B = {B:.1f}, I = {I:.5f}, k = {k:.5f}")
B, I, k = 3196, 2.344, 0.3244
tau = z * (I - log(1 + B * (u - 1) * 2**S / u**t))
print(f"Rounded to B = {B}, I = {I}, k = {k}:")
print("  (I) holds:", all(J[l] >= I - k * (l - p * u) for l in J))
print(f"  tau / ln 2 = {tau / log(2):.1f}, log2 binomial = {log2(comb(u**t + K - 2, K - 1)):.1f}")
for l in (32, 18):
    print(f"Mean distinct values in {K} draws from {l}: {mean(K, l, lambda d: d):.2f}")
