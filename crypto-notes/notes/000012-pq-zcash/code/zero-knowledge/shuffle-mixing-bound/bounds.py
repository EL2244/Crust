"""The stage counts and explicit bets of Section 3, and the constants of Proposition 5."""

from fractions import Fraction
from math import comb, pi


def least(target, B):
    """The least D with 2^(-B-1) D^(-(B-1)/2) <= 2^-target, in exact arithmetic."""
    need = 2 ** (2 * (target - B - 1))  # D^(B-1) >= need
    low, high = 0, need
    while high - low > 1:
        middle = (low + high) // 2
        low, high = (low, middle) if middle ** (B - 1) >= need else (middle, high)
    return high


print("epsilon = 2^(-B-1) (n-1)^(-(B-1)/2)")
for target, stages in [(40, (8, 7, 5, 4, 3)), (128, (10, 9))]:
    for B in stages:
        print(
            f"at most 2^-{target} with B = {B}: n-1 >= 2^({Fraction(2 * (target - B - 1), B - 1)}), "
            f"that is n-1 >= {least(target, B):,}"
        )
for name, D in [("n-1", 1023), ("n/2", 512), ("1 (parity)", 1)]:
    B = next(B for B in range(1, 200) if D ** (B - 1) * 4 ** (B + 1) >= 2**80)
    print(f"n = 1024, D = {name}: {B} stages reach 2^-40")

print("kappa_B = sup (4p(1-p))^(B/2) / (1 - p^B)")
print("B = 2: the fraction is 4p / (1 + p), which increases to 2")
# The square of the fraction is (4p)^B (1-p)^(B-2) / (1 + p + ... + p^(B-1))^2.
# On an interval [a, b] it is at most (4b)^B (1-a)^(B-2) / (1 + a + ... + a^(B-1))^2.
N = 10**4
for B, bound in ((3, Fraction(121, 100)), (4, Fraction(108, 100))):

    def square(a, b):
        return (4 * b) ** B * (1 - a) ** (B - 2) / sum(a**j for j in range(B)) ** 2

    low, p = max((square(a, a), a) for a in (Fraction(i, N) for i in range(N)))
    high = max(square(Fraction(i, N), Fraction(i + 1, N)) for i in range(N))
    assert high <= bound**2
    print(f"B = {B}: at least {float(low) ** .5:.4f} (p = {float(p):.4f}), at most {float(high) ** .5:.4f}")


def bets(n, B):
    """The square of Delta / epsilon for the bets of Section 3, with a front half of n // 2 positions."""
    m = n // 2
    loss = (Fraction(4 * m * (n - m), n * n) ** ((B + 1) // 2)) ** 2
    if B % 2:
        return loss
    law = {k: Fraction(comb(m, k) * comb(n - m, m - k), comb(n, m)) for k in range(m + 1)}  # the law of K
    mean = sum(k * p for k, p in law.items())
    variance = sum((k - mean) ** 2 * p for k, p in law.items())
    assert n % 2 or variance == Fraction(n * n, 16 * (n - 1))
    return loss * sum(abs(k - mean) * p for k, p in law.items()) ** 2 / variance


print("the bets of Section 3, as Delta / epsilon for B = 2, 3, 4")
for n in (6, 7, 8, 1024, 1025):
    print(f"n = {n}: " + ", ".join(f"{float(bets(n, B)) ** .5:.3f}" for B in (2, 3, 4)))
print(f"sqrt(2/pi) = {(2 / pi) ** .5:.3f}")
