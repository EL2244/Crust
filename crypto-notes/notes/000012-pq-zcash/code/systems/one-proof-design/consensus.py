"""The figures of Appendix F's safety theorem. Time is in block times, so a + b = 1."""
from math import exp, log, log2, sqrt

BLOCK, DELTA = 75.0, 1.5          # seconds
TEN_YEARS = 10 * 365.25 * 86400   # seconds


def bisect(ok, lo, hi):
    """The largest value in [lo, hi] for which ok holds."""
    for _ in range(50):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if ok(mid) else (lo, mid)
    return lo


def gamma(b, D):
    return (1 - b) * (1 - (1 - b) * D) * (1 - D) - b


def capacity(b, rate):
    """Full blocks per block time at which gamma reaches rate, at zero delay."""
    return 1 / bisect(lambda D: gamma(b, D) > rate, 0, 1)


def kiffer(b):
    """The capacity that Theorem 4.10 of ePrint 2023/381 asks for, at zero delay."""
    return 1 / max(log(2 * (1 - b) * c / (c + 4 + sqrt(8 * c + 16))) / c for c in range(1, 5000))


def params(b, D, q, chi):
    """q and chi fix the theorem's other parameters."""
    a, r = 1 - b, q + chi
    nu1 = a * (exp(r) - exp(q))
    p = q - chi + nu1 * D
    nu = a * (exp(q) - exp(p))
    return q - nu * D, nu, nu1, a * (exp(p) - 1) + b * (exp(r) - 1)


def bits(b, x, k):
    """-log2 of the theorem's bound, without the factor T/D + 1."""
    D, best = (DELTA + x) / BLOCK, 0
    for i in range(1, 1000):
        chi = i / 1000
        q = bisect(lambda q: params(b, D, q, chi)[3] <= 0, 0, 1)
        z, nu, nu1, kappa = params(b, D, q, chi)
        if kappa <= 0 and nu >= 0 and chi >= z >= 0:
            best = max(best, (2 * k * z - 2 * chi - (2 * nu + nu1) * D) / log(2))
    return best


def horizon(x):
    return log2(TEN_YEARS / (DELTA + x) + 1)


print("Full blocks per block time: safety; our gamma = 1/2 - b; Theorem 4.10")
for b in (0.1, 0.25, 1 / 3, 0.4):
    print(f"  b = {b:.2f}: {capacity(b, 0):.2f}; {capacity(b, 0.5 - b):.2f}; {kiffer(b):.0f}")
print("The same, below which a private chain wins: b = a / (1 + a x)")
print("  " + ", ".join(f"{1 / (1 / b - 1 / (1 - b)):.3f}" for b in (0.1, 0.25, 1 / 3, 0.4)))

shares, depths = (0.2, 0.25, 1 / 3), (128, 512, 1152)
print("Exponent for one start at b = 0.2, 0.25, 1/3, for k = 128 | 512 | 1152")
for x in (10, 5.5, 3):
    row = " | ".join(", ".join(str(int(bits(b, x, k))) for b in shares) for k in depths)
    print(f"  x = {x} s: {row}   (ten years cost {horizon(x):.1f})")
print("  no delay:", " | ".join(", ".join(f"{-k * log2(4 * b * (1 - b)):.0f}" for b in shares) for k in depths))

print("26 GB blocks, k = 512, over ten years, at b = 0.25, 1/3; and gamma at b = 0.2")
for rate in (3, 6):
    for applying in (2 / 3, 1 / 3):
        x = 26 / rate / (1 - applying)
        row = ", ".join(f"{max(0, bits(b, x, 512) - horizon(x)):.1f}" for b in (0.25, 1 / 3))
        print(f"  {rate} GB per second, x = {x:.1f} s: {row}; {gamma(0.2, (DELTA + x) / BLOCK):.2f}")
