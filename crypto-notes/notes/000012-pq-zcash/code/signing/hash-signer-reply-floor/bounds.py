"""Evaluates Theorems 3 and 4 and Proposition 5.

Integrals and the supremum over B are replaced by upper bounds on a grid, in
floating point, and results are rounded down, so the grid can only lower them.
"""

from math import e, floor, log, log2
import numpy as np
from scipy.special import exp1

LN2 = log(2)


def level(lam, n, q, q1, loss=1e-3):
    """The number lambda_1 of Lemma 1, in nats."""
    return -log(q1 * 2.0**-lam + q * 2.0**-n) - loss


def total(lam, n, Q, Q0, q, q1, z=2**30, v=2**93):
    """The number A of (*), after checking the hypotheses of Lemma 1."""
    assert n >= lam + 2 and Q >= 2**40 and q1 >= q
    T0 = 2 * Q0 + Q * (2 * q1 + z) + v
    # Past 2^(lam - 30), the form of the lemma for a stronger host in Section 4.
    assert T0 <= 2 ** (lam - 30) or (lam <= 128 and T0 <= 2 ** (lam - 20))
    lam1 = level(lam, n, q, q1, 1e-3 if T0 <= 2 ** (lam - 30) else 5e-3)
    return lam1 * (log(Q * (1 - 2**-10) * lam1 / (Q0 * LN2)) - 1)


def G(y):
    """exp(y) E_1(y): the integral of exp(-x) / (x + w)^2 over x > 0, w > y."""
    low, high = np.minimum(y, 500), np.maximum(y, 500)
    series = (1 - (1 - 2 * (1 - 3 * (1 - 4 * (1 - 5 / high) / high) / high) / high) / high) / high
    return np.where(y < 500, np.exp(low) * exp1(low), series)


W = np.geomspace(1e-14, LN2, 40001)  # y / B; the entropy is ln 2 from W[-1] on
P = -np.expm1(-W)
ENTROPY = -P * np.log(P) + (1 - P) * W


def T(B):
    g = G(B * W)
    return W[0] * (2 - log(W[0])) + ENTROPY[1:] @ (g[:-1] - g[1:]) + LN2 * g[-1]


# T falls in B, so its value at the last coarse point bounds it on the fine grid.
BS = np.exp(np.linspace(0, 16, 32001))
TS = np.repeat([T(B) for B in BS[:16001:20]], 20)[:16001]
TS = np.concatenate([TS, np.full(16000, TS[-1])])


def mu(nu):
    assert nu * BS[-1] / log(BS[-1]) >= LN2  # past the grid the bracket is at most T
    lo, ln_hi = BS[:-1], np.log(BS[1:])
    u = 1 / np.expm1(np.minimum(nu * lo / ln_hi, LN2))
    return max((ln_hi * np.log1p(u) + TS[:-1] - nu * lo).max(), TS[-1])


R = np.geomspace(1e-7, 1e10, 100001)
D = -np.expm1(-R) / R


def integrals(c):
    """Theorem 4's two integrals, at u / (1 + u) = min(1/2, c (1 - d) / d)."""
    p = np.minimum(0.5, c * (1 - D) / D)
    u, step = p / (1 - p), log(R[1] / R[0])
    first = step * ((1 - D[1:]) @ -np.log(u[:-1])) + R[0] * (1 + log(2 / (c * R[0])))
    second = step * (D[:-1] @ np.log1p(u[1:])) + 2 * c * R[0] + LN2 / R[-1]
    return first, second


# Each theorem is a family of inequalities A <= x s + y q.
THEOREM3 = np.array([(mu(nu), nu) for nu in np.geomspace(1e-4, 2, 600)])
THEOREM4 = np.array([integrals(c) for c in np.geomspace(1e-5, 1, 400)])


def wires(theorem, lam, n, Q, Q0, q, grind=0, z=2**30):
    A = total(lam, n, Q, Q0, q, q + grind, z)
    return floor(((A - theorem[:, 1] * q) / theorem[:, 0]).max())


def reply(Q0, q, work=2**30):
    """Wires and bytes at level 126 for 2^64 replies: simple host, then working host."""
    s = wires(THEOREM3, 126, 128, 2**64, Q0, q)
    s0 = wires(THEOREM3, 126, 128, 2**64, Q0, q, work, work)
    bits = s0 * (128 - log2(e * (2 * work + q + Q0) / s0)) - 2
    return s, (128 * s - 1) // 8, s0, floor(bits / 8)


if __name__ == "__main__":
    print("Upper bounds on T(B):", ", ".join(f"T({B}) = {T(B):.5f}" for B in (1, 4, 16, 64)))
    A, lam1 = total(126, 128, 2**64, 2**16, 2**16, 2**16), level(126, 128, 2**16, 2**16)
    print(
        f"At level 126, Q = 2^64, Q0 = 2^16, q = q1 = 2^16: lambda_1 = {lam1:.2f} nats = {lam1 / LN2:.1f} bits,"
        f" A = {lam1:.2f} x {A / lam1:.2f} = {A:.1f}"
    )
    print("\nMean reply at level 126, n = 128, Q = 2^64")
    print("log q  log Q0  wires  bytes | grinds and searches 2^30: wires  bytes")
    for lq in (15, 16, 17, 18):
        for l0 in (16, 20, 24, 32, 40):
            print("%5d %7d %6d %6d | %31d %6d" % (lq, l0, *reply(2**l0, 2**lq)))
    print("\nMean supplied wires, Theorem 3 (Theorem 4), q1 = q, for log q = 13 to 18")
    for lam, n, lQ, caches in ((126, 128, 64, (16, 20, 24, 32)), (126, 128, 40, (16, 20, 24))):
        for l0 in caches:
            row = [
                "%4d (%3d)" % tuple(wires(t, lam, n, 2**lQ, 2**l0, 2**lq) for t in (THEOREM3, THEOREM4))
                for lq in range(13, 19)
            ]
            print(f"level {lam}, n = {n}, Q = 2^{lQ}, Q0 = 2^{l0}:", *row)
    _, _, s0, _ = reply(2**24, 2**16)
    print(f"\nAt q = 2^16, Q0 = 2^24, after a search: {128 - log2(e * (2**31 + 2**16 + 2**24) / s0):.1f} bits per wire")
    for k in 32, 40:
        g = (2**k - 2**24) // 2**16
        s = wires(THEOREM3, 126, 128, 2**64 - g, 2**k, 2**16)
        print(f"A growing cache at q = 2^16, Q0 = 2^24, after {g} replies: {(128 * s - 1) // 8} bytes")
    # FIPS 205: 22 layers of trees of 8 leaves, 35 chains of 15 steps a leaf; 33 FORS trees of 64 leaves.
    # Derivations from the seed are sealed, and the top tree is the setup. The 2 is the digest and the FORS key.
    tree, fors = 8 * (35 * 15 + 1) + 7, 64 + 63
    q = 21 * tree + 33 * fors + 2
    s = wires(THEOREM3, 126, 128, 2**64, tree, q)
    print(
        f"\nSLH-DSA-128f: {tree} unsealed hashes for a hypertree tree, {fors} for a FORS tree,"
        f" signature {16 * (1 + 33 * (1 + 6) + 22 * (35 + 3))} bytes"
    )
    print(f"At the budgets of SLH-DSA-128f (q = {q}, Q0 = {tree}), cache only: {s} wires, {(128 * s - 1) // 8} bytes")
    print("\nBytes for a host that grinds and searches 2^40, for log Q0 = 16, 20, 24")
    for lq in (15, 16, 17, 18):
        print("log q = %d:" % lq, *(reply(2**l0, 2**lq, 2**40)[3] for l0 in (16, 20, 24)))
    omega = 2**-8 * (1 + 2**-9)
    print(f"There omega (1 + 89) < {omega * 90:.3f}, and the loss is {log(1 + 2**-10) - log(1 - omega):.6f} nats")
    least, most = 2 * 2**16 + 2**64 * 2 * 2**15, 2 * 2**24 + 2**64 * (2 * (2**18 + 2**30) + 2**30) + 2**93
    print(f"The forger's queries for the table of bytes: 2^{11 + log2(least):.1f} to 2^{11 + log2(most):.1f}")
