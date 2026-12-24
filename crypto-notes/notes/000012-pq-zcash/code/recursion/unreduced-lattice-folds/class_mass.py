"""The constants of section B: how much of the challenge distribution one residue class can hold.

Floating point only chooses the free parameters a and l and a candidate bound on M(g).
Every bound that is printed is then checked in interval arithmetic and rounded down.
Needs mpmath, numpy and scipy.
"""

import math

import numpy as np
from mpmath import iv
from scipy.optimize import minimize_scalar

iv.prec = 200
S, KAPPA = iv.mpf(2), 336
PASS_RATE = iv.mpf("0.69")  # Lemma B.6, evaluated by filter_rate.py


def down(x, digits):
    """The lower end of an interval, rounded down."""
    return f"{int((x * 10**digits).a) / 10**digits:.{digits}f}"


def bits(x):
    return -iv.log(x) / iv.log(2)


def least(xs):
    return min(xs, key=lambda x: x.a)


def gauss_sum(s, t=0):
    """Sum over all j of exp(-pi j^2 / s^2) cos(2 pi j t), for s <= 2."""
    head = sum(iv.exp(-iv.pi * j * j / s**2) * iv.cos(2 * iv.pi * j * t) for j in range(1, 9))
    return 1 + 2 * head + iv.mpf(["-1e-26", "1e-26"])


R = gauss_sum(S)


def lemma_b1a(n, mahler):
    return bits(gauss_sum(S / iv.mpf(mahler)) ** (KAPPA - n) / R**KAPPA)


def p_zero(count, modulus=128):
    """Probability that count coefficients sum to 0 mod modulus: an upper bound on p_count."""
    return sum((gauss_sum(S, iv.mpf(j) / modulus) / R) ** count for j in range(modulus)) / modulus


def log_root_discriminant(n, a, last=41):
    """The Odlyzko-Poitou bound. With 1/sinh x = 2 sum_{k odd} exp(-kx), each term of the
    integral has a closed form. The terms beyond k = last are bounded by 1 - f <= u^2/5."""
    a = iv.mpf(a)
    integral = a**2 / (5 * last**2) * iv.mpf([0, 1])
    for k in range(1, last + 1, 2):
        z = a / k
        y = z * z
        term = 2 + 33 / (10 * y) - 3 / (20 * y**2)
        term += (3 / (80 * y**3) + 3 / (4 * y**2)) * iv.log(1 + 4 * y)
        term -= (3 / y + iv.mpf(12) / 5) * iv.atan2(2 * z, 1) / z
        integral += term / k
    return iv.euler + iv.log(4 * iv.pi) - integral - 12 * iv.pi / (5 * a * n)


def choose_a(n):
    x = (np.arange(4000) + 0.5) / 100

    def loss(a):
        u = a * x
        f = (3 * (np.sin(u) - u * np.cos(u)) / u**3) ** 2
        return np.sum((1 - f) / np.sinh(x)) / 100 + 12 * np.pi / (5 * a * n)

    return float(minimize_scalar(loss, bounds=(0.1, 10), method="bounded").x)


def psi(n, eta, lib):
    sinh2 = lambda x: lib.exp(x) - lib.exp(-x)
    return lib.log((sinh2(n * eta) / sinh2(eta)) ** 2 - n * n)


def choose_m_and_l(n, log_rd):
    low, high = 0.01, 1.0
    for _ in range(22):
        m = (low + high) / 2
        eta = m * np.geomspace(1e-3, 1, 2000)
        values = psi(n, eta, np)
        best = minimize_scalar(lambda l: n / 2 * np.max(values - l * eta) + l * m, bounds=(0, 1000), method="bounded")
        if best.fun < n * log_rd:
            low, slope = m, float(best.x)
        else:
            high = m
    return low, slope


def lemma_b2_holds(n, log_rd, mahler, slope):
    """The hypothesis of Lemma B.2. As psi increases, psi(hi) - l lo bounds a whole cell."""
    m, slope = iv.log(iv.mpf(mahler)), iv.mpf(slope)
    limit = 2 * (n * log_rd - slope * m) / n
    cells = [(iv.mpf(0), m.b)]
    while cells:
        lo, hi = cells.pop()
        if (psi(n, hi, iv) - slope * lo).b < limit.a:
            continue
        if (hi - lo).b < 1e-9:
            return False
        mid = ((lo + hi) / 2).a
        cells += [(lo, mid), (mid, hi)]
    return True


print("Lemma B.2 and Lemma B.1(a) for reciprocal g")
print(" n   rd >=  M(g) >=  -log2 mass >=")
reciprocal = []
for n in range(2, 67, 2):
    log_rd = log_root_discriminant(n, choose_a(n))
    m, slope = choose_m_and_l(n, float(log_rd.a))
    mahler = f"{math.floor(math.exp(m) * 1e4 - 0.5) / 1e4:.4f}"
    assert lemma_b2_holds(n, log_rd, mahler, slope)
    reciprocal.append(lemma_b1a(n, mahler))
    print(f"{n:2}  {down(iv.exp(log_rd), 2):>6}  {mahler:>7}  {down(reciprocal[-1], 1):>7}")

p = {count: p_zero(count) for count in (1, 2, 3, 4)}
cases = {
    "degree at least 336": bits(R**-KAPPA),
    "M(g) >= 2": lemma_b1a(0, "2"),
    "not reciprocal, degree 2": lemma_b1a(2, "1.618"),
    "not reciprocal, degree at least 3": lemma_b1a(3, "1.3247"),
    "reciprocal, degree 2 to 66": least(reciprocal),
    "reciprocal, degree 68 to 334": least(n * bits(p[KAPPA // n]) for n in range(68, KAPPA, 2)),
}
print("\nCorollary B.3: -log2 of the class mass before filtering is at least")
for name, value in cases.items():
    print(f"  {name:34} {down(value, 2):>7}")

print("\nAfter filtering, at a pass rate of at least 0.69, -log2 of the mass is at least")
print("  a class (epsilon)      ", down(least(cases.values()) - bits(PASS_RATE), 2))
print("  a point (nu)           ", down(bits(R**-KAPPA / PASS_RATE), 2))
print("  Lemma B.4 (epsilon_S)  ", down(bits((KAPPA + 1) * R ** -(KAPPA // 2) / PASS_RATE), 2))
print("\n-log2 Pr[c(1) = 0] before filtering is at least", down(bits(p_zero(KAPPA)), 2))
