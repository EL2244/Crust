"""The figures of Sections E to H, and the shared-matrix test of Section I.

The inputs are the bounds of Lemma 3 and Theorem 2, which bounds.py computes.
"""

from math import comb, log2, sqrt

import numpy as np

q, GAMMA1, GAMMA2 = 8380417, 2**19, 261888
# k, l, eta, tau, beta; log2 of a_min/p0, of epsilon (recount, zeroed) and of R
SETS = {
    "ML-DSA-65": (6, 5, 4, 49, 196, -4.71, -141.57, -179.3, 13),
    "ML-DSA-87": (8, 7, 2, 60, 120, -8.60, -228.96, -272.9, 17),
}
# log2 of a typical key's drop rate (tilt.py), and of epsilon_V for each view
# with log2 of the cost of trimming where it applies
DROP = {"ML-DSA-65": -22.3, "ML-DSA-87": -21.4}
VIEWS = {
    "ML-DSA-65": (
        ("recount, w", -141, None),
        ("recount, mu and all but 128 bits of w", -61.6, None),
        ("zeroed, (mu, w)", -179, None),
        ("zeroed, truncated", -134.2, -204),
    ),
    "ML-DSA-87": (("recount, w", -228, None), ("zeroed, (mu, w)", -272, None), ("zeroed, truncated", -202.1, -204)),
}
PAIRS = 50
rng = np.random.default_rng(1)


def mul(a, b):
    p = np.append(np.convolve(a, b), 0)
    return p[:256] - p[256:]


def scale(c, v):
    return np.array([mul(c, x) for x in v])


def apply(A, v):
    return np.array([sum(mul(a, x) for a, x in zip(row, v)) for row in A]) % q


def last_term(R, classical=0, quantum=0, Q=2**64):
    """log2 of the last term of Theorem 3, with no repeated message."""
    hashing = 2 * ((classical + Q) + (classical + Q * R) * R + 2) * 2.0**-256
    return log2(hashing + 4 * quantum * (1 + sqrt(R) + 2.0**-64) * 2.0**-128)


def decompose(x):
    j = (x % q + GAMMA2 - 1) // (2 * GAMMA2)
    return j % 16, x % q - 2 * GAMMA2 * j - (j == 16)


def sign(A, s1, s2, tau, beta):
    """The zeroed signer, with a fresh uniform challenge in place of the hash."""
    while True:
        y = rng.integers(1 - GAMMA1, GAMMA1 + 1, s1.shape)
        c = np.zeros(256, dtype=np.int64)
        c[rng.choice(256, tau, replace=False)] = rng.choice([-1, 1], tau)
        z = y + scale(c, s1)
        if np.abs(z).max() >= GAMMA1 - beta:
            continue
        Ay = apply(A, y)
        if np.abs(decompose(Ay - scale(c, s2))[1]).max() < GAMMA2 - beta:
            return decompose(Ay)[0], c, z


def score(A, first, second):
    """The mean of cos(2 pi x / q) over c'(Az - 2 gamma2 w) - c(Az' - 2 gamma2 w')."""
    (w, c, z), (w2, c2, z2) = first, second
    x = scale(c2, apply(A, z) - 2 * GAMMA2 * w) - scale(c, apply(A, z2) - 2 * GAMMA2 * w2)
    return np.cos(2 * np.pi * (x % q) / q).mean()


for name, (k, l, eta, tau, beta, rate, eps, eps0, logR) in SETS.items():
    n, R = 256 * k, 2**logR
    Lz, Lr = 2 * (GAMMA1 - beta) - 1, 2 * (GAMMA2 - beta) - 1
    p0, test1 = (16 * Lr / q) ** n, (Lz / (2 * GAMMA1)) ** (256 * l)
    a_min, trials = p0 * 2**rate, 2**16 // l
    answers = 1 - (1 - test1 * 0.99 * a_min) ** trials
    print(name)
    print(f"  E: Z^0 off by 1%: 2^{log2(1e4) + 2 * eps0:.2f}; Z below 0.99 a_min: 2^{log2(1e4) + 2 * eps:.2f}")
    print(f"     zeroed: a trial passes with probability {test1 * 0.99 * p0:.3f}; 0.81^814 = 2^{814 * log2(0.81):.1f}")
    print(
        f"     recount: a call of {trials} trials answers with probability {answers:.4f};",
        f"2^{logR} calls fail with probability 2^{R * log2(1 - 0.997 * 0.98 * 2**rate):.1f}",
    )
    print(f"     quantum term per query: 2^{log2(8) - 128:.1f}, or 2^{log2(4 * (1 + sqrt(R))) - 128:.1f} with recount")

    print(f"     eight calls at the typical drop rate all fail with probability 2^{8 * DROP[name]:.1f}")
    for view, e_v, trim in VIEWS[name]:
        terms = 2 * 2**e_v * sqrt(2 * 2**64) + (2 * 2 ** (64 + trim) if trim else 0)
        print(f"     first two terms of Theorem 3 at Q = 2^64, N = 1, {view}: 2^{log2(terms):.1f}")
    for queries, classical, quantum in ("no", 0, 0), ("2^128 classical", 2**128, 0), ("2^64 quantum", 0, 2**64):
        print(
            f"     last term of Theorem 3 at Q = 2^64, {queries} queries: 2^{last_term(1, classical, quantum):.1f},",
            f"or 2^{last_term(R, classical, quantum):.1f} with recount",
        )
    print(f"  F: abort rate at most {1 - test1 * 0.99 * p0:.4f}, except for a fraction 2^{log2(1e4) + 2 * eps0:.2f}")

    transfer, root = log2(2 / a_min), 8 - l * log2(q)  # box(L_z, 1) is 1/q to double precision
    challenges = log2(comb(256, tau)) + tau
    print(f"  G: 2/a_min = 2^{transfer:.2f}; vanishing at a root: 2^{root:.2f}; 1 - p0 = {1 - p0:.4f}")
    print(
        f"     (a) count times probability 2^{challenges + 1024 * l + n * log2(Lr / q):.1f}; bound 2^{transfer + root:.1f}"
    )
    print(
        f"     (b) count times probability 2^{challenges + 256 * l * log2(Lz) + n * log2(16 / q):.1f};",
        f"bound 2^{transfer + root + log2(q):.1f}",
    )

    print(
        f"     (c) p0 + 2^{transfer + root:.1f}; (d) bound 2^{transfer + root + 1:.1f};",
        f"rate below half its mean with probability 2^{2 + 2 * eps:.1f}",
    )

    A = rng.integers(0, q, (k, l, 256))
    same, different = [], []
    for _ in range(PAIRS):
        one, two = [[rng.integers(-eta, eta + 1, (d, 256)) for d in (l, k)] for _ in range(2)]
        first = sign(A, *one, tau, beta)
        same.append(score(A, first, sign(A, *one, tau, beta)))
        different.append(score(A, first, sign(A, *two, tau, beta)))
    print(f"  I: a sum of 2 tau low parts has standard deviation {Lr * sqrt(2 * tau / 12) / q:.3f} q")
    print(
        f"     scores of {PAIRS} pairs: one key {min(same):.2f} to {max(same):.2f},",
        f"two keys {min(different):.2f} to {max(different):.2f}",
    )

n0 = 48 * 2**12
print("H: Theorem 7:", ", ".join(f"2^{(1 + log2(n0) + 256 - 64 * ns) / 2:.2f} at n_s = {ns}" for ns in (8, 9)))
print(f"   Theorem 8: 1 - 48/65 = {1 - 48 / 65:.4f}")
