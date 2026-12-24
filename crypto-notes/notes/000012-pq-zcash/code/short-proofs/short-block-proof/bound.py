"""Evaluate the bound of Theorem S for the shapes of shapes.py, and that of the long block proof.

"Bits" is log2 of the time T at which a bound reaches 1/2, with Q = T queries.
"""

from math import log2

from shapes import full_shape, m_term

W = 2**254.6  # work factor for collisions of h


def bits(bound):
    lo, hi = 0.0, 256.0
    for _ in range(40):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if bound(2**mid) < 0.5 else (lo, mid)
    return lo


def theorem_s(log_m, keel=0.0, t1=2, finder=False, eps=2**-128, b=22, b_h=8):
    """The bound as a function of T, at the best theta, for a 128-bit shape.

    log_m is log2 of the sum of the m_j. Every round error is eps after
    grinding and doubling. The events J_i and L_i add keel * Q * eps.
    T_1 is t1 * T. With finder, the function gives instead the expected time
    of the collision finder at that theta.
    """

    def bound(T):
        Q, T1, S = T, t1 * T, 2 ** (log_m - b)
        kappa_out = Q * eps + 1.5 * Q * Q / 2**256
        A_c = (1 + keel) * Q * eps
        forks = T1 * (1 + Q * (2**-b + 2 ** (1 - b_h)))
        rest, th = min(
            (A_c / (1 - th) + 16 * S * Q * T1 / (th * th * W) + 4 * forks / (th * W), th)
            for th in (i / 1000 for i in range(1, 1000))
        )
        if finder:
            return forks + 4 * S * Q * T1 / th
        return kappa_out + 4 * Q * Q / 2**256 + rest

    return bound


print("Theorem S, 128-bit shape: bits without and with the terms of J_i and L_i")
for n in 1024, 8192, 32768:
    cuts = n == 1024  # then one more tree holds the vector a
    log_m = log2(full_shape(128, n)["m"] + cuts * m_term(n // 8, n // 8))
    print(
        f"  n = {n:5}, {'with' if cuts else 'without'} cuts, sum of m_j = 2^{log_m:.1f}: "
        f"{bits(theorem_s(log_m)):.2f}, {bits(theorem_s(log_m, 0.06)):.2f}"
    )
    T = 2 ** bits(theorem_s(log_m))
    print(f"    the collision finder's time there: 2^{log2(theorem_s(log_m, finder=True)(T)):.1f}")
    for name, t1 in ("3", 3), ("2^10", 2**10), ("2^20", 2**20):
        print(
            f"    with T_1 = {name} T: " f"{bits(theorem_s(log_m, 0, t1)):.2f}, {bits(theorem_s(log_m, 0.06, t1)):.2f}"
        )

print("Long block proof, round error 2^-128: " f"{bits(lambda Q: Q / 2 ** 128 + 4 * Q * Q / 2 ** 256):.2f} bits")
