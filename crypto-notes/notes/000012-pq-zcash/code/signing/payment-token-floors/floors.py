"""The figures of Section 2, and the coin tables of Proposition 3 tried on small cases."""

from fractions import Fraction
from functools import lru_cache
from math import floor, log, log2


def harmonic(j):
    return sum(Fraction(1, i) for i in range(1, j + 1))


def table(N, V):
    """Proposition 3's table: counts[j] coins of weight j, added until F(j) >= N j."""
    counts, total = [0] * (V + 1), 0
    for j in range(1, V + 1):
        counts[j] = max(0, -((total - N * j) // j))
        total += counts[j] * j
    return tuple(counts)


def pay(counts, d):
    """Spend the heaviest coin that fits until d is paid. Returns None if that fails."""
    counts = list(counts)
    while d:
        c = max((j for j in range(1, d + 1) if counts[j]), default=0)
        if not c:
            return None
        counts[c] -= 1
        d -= c
    return tuple(counts)


@lru_cache(None)
def serves(counts, M):
    """Whether the greedy rule pays any M amounts, each chosen after the last is paid."""
    return M == 0 or all((rest := pay(counts, v)) is not None and serves(rest, M - 1) for v in range(1, len(counts)))


t = table(6, 3)
print(
    f"Six payments of 1, 2 or 3: coins {t[1:]}, {sum(t)} in all, N H_V = {6 * harmonic(3)}, serves any six: {serves(t, 6)}"
)
t = table(2, 2)
print(f"Two payments of 1 or 2: coins {t[1:]}, {sum(t)} in all, 2 (1 + ln 2) = {2 * (1 + log(2)):.3f}")
cases = [(N, V) for N in range(1, 6) for V in range(1, 8)]
for N, V in cases:
    t = table(N, V)
    assert N * harmonic(V) <= sum(t) < (N + 1) * harmonic(V) and serves(t, N)
print(f"All {len(cases)} tables with N <= 5 and V <= 7 have size in [N H_V, (N+1) H_V) and serve any N payments")


def rate(k):
    """The root s of s (1 - 2^(-k/s)) = ln 2, by bisection from below."""
    lo, hi = 0.5, 2.0
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if mid * (1 - 2 ** (-k / mid)) < log(2) else (lo, mid)
    return lo


print(f"\nKeys per payment per doubling as eps -> 0: Theorem 1 gives {log(2):.3f}")
for k in 2, 3, 4:
    print(f"k = {k}: Proposition 2(i) gives {1 / log2(k):.3f}, (ii) gives {rate(k):.3f}")
R, eps = 21, 2.0**-8
low = (1 + R * log(2)) / (1 + eps)
print(
    f"Amounts 2^10 to 2^31, slack 2^-8: at least {low:.4f} keys per payment, at most {floor(2**14 / low)} payments from 2^14 keys"
)
V = 2**29  # 2^R / eps; H_V < ln V + gamma + 1 / (2 V)
print(f"Coins for that range: V = 2^29, H_V < {log(V) + 0.57721567 + 1 / (2 * V):.4f}")
