"""The sum in Lemma (salted dealing), for each size class (Appendix F.1)."""
from math import exp, lgamma, log
from operator import mul

CLASSES = [(9, 32), (41, 64), (96, 128), (204, 256), (421, 512),
           (853, 1024), (1718, 2048), (3448, 4096)]


def log_binom(n, k):
    return lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)


def term(t, beta, k):
    """C(t,k) times the coefficient of x^(k-1) in (sum_a C(beta,a) (a/beta)^k x^a)^4."""
    logs = {a: log_binom(beta, a) + k * log(a / beta) for a in range(1, beta + 1)}
    # Rescale x so that the weights peak near a = (k-1)/4. Weights far below
    # the peak are beneath floating-point precision, and are left out.
    mid = (k - 1) // 4
    slope = logs[mid + 1] - logs[mid]
    scaled = {a: v - logs[mid] - slope * (a - mid) for a, v in logs.items()}
    kept = [a for a in scaled if scaled[a] > -50]
    w = [exp(scaled[a]) for a in kept]

    def coefficient_of_square(p, n):
        part = p[max(0, n - len(p) + 1):n + 1]
        return sum(map(mul, part, reversed(part)))

    square = [coefficient_of_square(w, n) for n in range(2 * len(w) - 1)]
    c = coefficient_of_square(square, k - 1 - 4 * kept[0])
    return exp(log_binom(t, k) + log(c) + 4 * logs[mid] + slope * (k - 1 - 4 * mid))


for t, buckets in CLASSES:
    # Every row has four buckets, so the terms with k < 5 are zero.
    total = sum(term(t, buckets // 4, k) for k in range(5, t + 1))
    print(f"{t:5} needs in {buckets:4} buckets: 2^{log(total, 2):.2f}")
