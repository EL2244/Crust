#!/usr/bin/env python3
"""The sizes in Section L of notes/recursion/merged-sentinels.md."""

import os
import re
from itertools import product
from math import ceil, e, exp, log, log2, pi, sqrt

W, MU, SIGMA = 2**20, 8, 7  # weight cap, grid precision, Gaussian width
Q = T = 2**64  # the attacker's queries and time
SUCCESS = 1 / 2  # its probability b of the event E
COLUMNS, WORK_BITS = 100, 16  # shape of the supposed fold
LIMB_BITS = 50  # the widest limb that carrier_kernel.c multiplies


def budget(D):
    """The largest error of one level at which Theorem 1(c) says something."""
    return SUCCESS / (W * 2.2 * (D + 1))


def fold_extractor(D):
    """Theorem 1 of quantum-lattice-fold-extraction at four rounds, with half of the budget as its error.

    Returns the error, and the logarithms of the extractor's time, of the round-by-round error that
    the theorem asks for, and of the digest space that its condition on collisions asks for, under the
    bound (3 t1^3 + 68 t2^2) / 2^n for a first stage of one run. Then the logarithms of what it asks of
    the fold itself: the largest probability of one value of a column's challenge, the time at which its
    lattices must hold, and an upper bound on the Module-LWE advantage for views (Theorem 2 there, at
    phi^2 <= beta / 64, with the fewest slots, two, and one extra row).
    """
    beta, a = budget(D) / 2 / 5, 4 * (Q + 1) * (Q + 4)
    tau = beta / (2560 * COLUMNS * a)
    kappa = 16 * log(2 * sqrt(768 / beta)) * sqrt(a / beta) + 2
    kappa1 = log(2 * sqrt(2560 * COLUMNS / beta)) / (2 ** (WORK_BITS + 3) * tau) + 2
    all_runs = 1 + 4 * (2 * COLUMNS - 1) * kappa1 + kappa
    return (
        beta,
        log2((1 + 4 * COLUMNS * kappa1) * T),
        -log2(16 * kappa**2),
        log2(3 * T**3 + 68 * (all_runs * T) ** 2) - log2(2**-15 * beta * 10 / (COLUMNS - 1)),
        log2(2**WORK_BITS * tau),
        log2(all_runs * T),
        log2(beta / (256 * (2 * COLUMNS) ** 2)),
    )


def primal_succeeds(b, dim, log_q):
    """The primal condition of ePrint 2015/1092 at block size b, with the best number of samples."""
    log_delta = log2((pi * b) ** (1 / b) * b / (2 * pi * e)) / (2 * b - 2)
    rank = sqrt((dim + 1) * log_q / log_delta)
    deviation = SIGMA / sqrt(2 * pi)
    return log2(deviation * sqrt(b)) <= (2 * b - rank - 1) * log_delta + log_q * (rank - dim - 1) / rank


def block_size(dim, log_q):
    return next(b for b in range(50, 5000) if primal_succeeds(b, dim, log_q))


class Shape:
    """The least t, q and n of Section F.1 for one choice of d, L, digits and kappa."""

    def __init__(self, node_bytes, f, D, log_tx, slack, d, L, digit, k1, kappa):
        self.f, self.D, self.d, self.L, self.digit, self.kappa = f, D, d, L, digit, kappa
        self.log_p = log_p = digit * k1
        delta = min(1 / 100, 1 / (4 * D))
        self.u = u = ceil(6.4 * (log(4 / delta) + 1.5 * kappa))
        self.u1 = u1 = ceil(log2(1 / delta))
        omega = min(d, sqrt(d * log(2 * d * L * u1 * 2**64)))  # makes nu about 2^-64
        n, t, log_q = 1, 1, log_p + 1
        while True:  # each condition only raises n, t or q, so this reaches the least solution
            h, k = n + u + 2 * t, ceil(log_q / digit)
            M = t * k1 + h * k
            beta_e = slack * 2 ** (digit - 1) * sqrt(d * h * k * L)
            beta_v = sqrt(beta_e**2 + 4 ** (digit - 1) * d * t * k1 * L)
            b_k = 4 * f * SIGMA * sqrt(t * (u + D) * d * M * L / pi) * omega * beta_v
            b_j = 2 * SIGMA * sqrt(t * (u + 1) * d * h * k * L / pi) * beta_e
            b_x = 4 * f * SIGMA * sqrt(d * M / pi) * beta_v
            B = b_k + 2 * b_j
            R = 2 * (D + 1) * sqrt(u) * B * sqrt(2 * (2 / delta) ** (1 / kappa) - 1)
            fingerprint = (n * d + (u + t) * u1) * log_q / 8
            self.log_adv = log2(budget(D) / 4 / (8 * (u + t) * u1))  # a quarter of the budget
            needed = ceil((log_tx + 1 - self.log_adv) / 0.265)
            if 2 ** (log_q - log_p) <= 2 * (2 * (R + B) + b_x):
                log_q = log_p + int(log2(2 * (2 * (R + B) + b_x))) + 1
            elif primal_succeeds(needed - 1, n * d, log_q):
                n += 1
            elif t * L * d * log_p / 8 < node_bytes + fingerprint:
                t = max(t + 1, ceil(8 * (node_bytes + fingerprint) / (L * d * log_p)))
                if L * d * log_p <= u1 * log_q or t >= 2**log_p:
                    self.proof = self.keys = float("inf")  # no room for the fingerprint, or p <= t
                    return
            else:
                break
        self.n, self.t, self.log_q, self.needed = n, t, log_q, needed
        self.proof = (t * log_p + h * log_q) * L * d / 8
        self.key_coeffs, self.print_coeffs = h * M * d, (n + (u + t) * u1) * h * k * L * d
        self.print_key = self.print_coeffs * log_q / 8
        self.keys = (2 * f - 1) * self.key_coeffs * log_q / 8 + (f + 1) * self.print_key
        count = D * (D + 1) // 2 * (ceil(log2(W)) * 2**MU + 1)
        self.table = count * self.key_coeffs * log_q / 8 + D * self.print_key
        self.samples = (count * M + D * h * k * L) * d
        self.witness = (f * M + h * k) * L * d
        # The other terms of epsilon_1 must fit in the last quarter. Lemma 6 bounds chi by four times
        # an advantage at wider noise, and CR is the generic quantum bound for a 32-byte hash.
        assert 2**log_q * sqrt(log(2)) / (2 * pi * beta_e) > SIGMA
        smoothing = 2.01 * (u + t) * u1 * exp(-pi * SIGMA**2 / 2)
        chi, nu, cr = 4 * 2**self.log_adv, 2**-63, (T + 8 * self.table) ** 3 / 2**256
        self.rest = (cr + 5 * (chi + nu) + 9 * 3 * smoothing * self.samples) / (budget(D) / 4)
        assert self.rest < 1

    def seconds(self, ns_per_limb):
        limbs = ceil(self.log_q / LIMB_BITS)
        return (
            limbs
            * 1e-9
            * (
                (2 * self.f - 1) * self.key_coeffs * ns_per_limb[self.L]
                + (self.f + 1) * self.print_coeffs * ns_per_limb[1]
            )
        )


def best(node_kb, f, D, cap, log_tx, slack=1):
    """The shape with the smallest mergeable proof among those with at most cap bytes of keys per merge."""
    grid = product((256, 512, 1024), (1, 2, 3, 4), range(4, 17, 2), (1, 2))
    shapes = (
        Shape(1000 * node_kb, f, D, log_tx, slack, d, L, digit, k1, kappa)
        for d, L, digit, kappa in grid
        for k1 in range(ceil(24 / digit), 128 // digit + 1)
    )
    return min((s for s in shapes if s.keys <= cap), key=lambda s: s.proof)


def kernel_times():
    """Nanoseconds per limb of a key, by the number of columns, as carrier_kernel measured them."""
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "carrier_kernel_times.out")
    return {int(L): float(ns) for L, ns in re.findall(r"columns (\d+): ([\d.]+) ns", open(path).read())}


def show(label, s, times):
    print(
        f"{label}: mergeable proof {s.proof / 1e6:.1f} MB, keys per merge {s.keys / 1e9:.0f} GB, "
        f"{s.seconds(times):.0f} s"
    )
    print(
        f"  d, n, u, u', t, L = {s.d}, {s.n}, {s.u}, {s.u1}, {s.t}, {s.L}; "
        f"log2 q, log2 p, digit, kappa = {s.log_q}, {s.log_p}, {s.digit}, {s.kappa}"
    )
    print(
        f"  one fingerprint key {s.print_key / 1e9:.0f} GB, table 2^{log2(s.table):.1f} bytes, "
        f"witness 2^{log2(s.witness):.1f} coefficients"
    )
    print(
        f"  Module-LWE: advantage 2^{s.log_adv:.1f}, block size {block_size(s.n * s.d, s.log_q)} "
        f"(needed {s.needed}), 2^{log2(s.samples):.1f} scalar samples"
    )
    print(f"  the other terms fill {s.rest:.4f} of their quarter")


def theorem_1():
    times, log_tx = kernel_times(), {}
    print("The extractor of the supposed node proof")
    for D in 8, 64, 1024:
        beta, log_tx[D], log_rbr, digest, log_mu, log_games, log_views = fold_extractor(D)
        print(
            f"D = {D}: knowledge error 2^{log2(beta):.1f}, time 2^{log_tx[D]:.1f}, "
            f"round-by-round error 2^{log_rbr:.1f}, digest {ceil(digest / 8)} bytes"
        )
        print(
            f"  challenge value 2^{log_mu:.1f}, the fold's lattices at time 2^{log_games:.1f}, views: "
            f"advantage 2^{log_views:.1f}, block size {ceil((log_games - log_views) / 0.265)}"
        )
    print("\nTheorem 1, by node proof, arity and depth")
    for kb, f, D, cap in ROWS:
        show(f"node proof {kb} kB, f = {f}, D = {D}, cap {cap / 1e9:.0f} GB", best(kb, f, D, cap, log_tx[D]), times)
    print("\nTheorem 1 at 300 kB, f = 2, D = 64, cap 500 GB, by the extractor's time and slack")
    ref = log_tx[64]  # squared without quantum RAM
    for tx, log_slack in (128, 0), (192, 0), (ref, 0), (300, 0), (2 * ref, 0), (ref, 10), (ref, 20):
        show(f"time 2^{tx:.0f}, slack 2^{log_slack}", best(300, 2, 64, 500e9, tx, 2**log_slack), times)
    print()
    for f in 2, 16:
        print(f"Lemma 5 at f = {f}: 2^{log2(W) / (1 + (f - 1) * log2(1 + 2 ** -MU)):.1f} leaves")


# Node proof in kB, children per merge, depth cap, and the cap on the keys per merge in bytes.
ROWS = [
    (150, 2, 64, 500e9),
    (300, 2, 64, 500e9),
    (900, 2, 64, 500e9),
    (300, 2, 8, 500e9),
    (300, 2, 1024, 500e9),
    (300, 16, 64, 2500e9),
]


def theorem_4(lam=128, d=32, l_b=2**30):
    u, t1 = 14 * lam, 1
    while t1 < 2.5 * u * log2(2 * t1 + 1) + 2.5 * lam:
        t1 += 1
    print(f"u = {u}, t' = {t1}; the other figures are base-2 logarithms, at the ends of the range 1 <= n <= h/5")
    for cap in 2**10, 2**30:
        for n in 1, (u + t1 + 3) // 4:
            h, a, log_q = n + u + t1 + 3, n + 2 + lam * (u + t1 + 2), lam
            sigma = sqrt(2 * (log(2 * a) + 2 * lam * log(2)) / pi)
            sigma2 = 2 * sigma * sqrt(u * (1 + t1))
            b_0 = sqrt(lam * (t1 * (4 * sigma2 * u * t1) ** 2 + sigma2**2 + 4 * sigma**2 * (1 + t1) * cap))
            while True:  # the least size of modulus that meets Section K
                log_q += 1
                m = h * log_q
                L = 2 * a * m * log_q  # the two roots of a chain proof, and nothing else
                B = L * 3 * m * (d * (m + 1) + l_b * m + 1) * b_0
                q = 16 * (1 + t1) * (4 * (cap + 1) * sqrt(u) * B + B)
                if q <= 2**log_q:
                    break
            print(
                f"cap {log2(cap):.0f}, n = {n}: q/sigma {log2(q / sigma):.1f}, L {log2(L):.1f}, "
                f"proof bytes {log2(L * (1 + m) / 8):.1f}, fingerprint key bytes {log2(L * a * m * log_q / 8):.1f}"
            )
            print(
                f"  loss on LWE {log2((cap + 1) * (L + 4) * (lam + 1) * (u + t1 + 2)):.1f}, "
                f"loss on moves {log2((cap + 1) * 3 * L * L):.1f}, statistical term {log2(cap * L) - lam:.1f}"
            )


if __name__ == "__main__":
    theorem_1()
    print("\nTheorem 4")
    theorem_4()
