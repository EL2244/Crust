#!/usr/bin/env python3
"""A masked merge proof RH that has room to check two proofs of its own type: hash calls, bytes and round errors."""

from math import lgamma, log, log2

# bytes, except PREDICATE: calls kept free for each child
RATE, DIGEST, SALT, PORTS, PREDICATE = 136, 64, 64, 136, 16
MU, CHILDREN = 2, 2


def up(a, b):
    return -(-a // b)


def log2_binomial(n, k):
    return (lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)) / log(2)


def proof(j, t, d, R, r):
    """A grid of 64 x (4j + 3) cells, with 64j calls; t strata of 2^d points; R multipliers of degree r."""
    m2, n = 4 * j + CHILDREN + 1, t << d  # a wide point for each child, and one for N
    k0 = 1600 + up(t, MU) + 45 + CHILDREN  # state, H, pads, one column S for each child's evaluation
    k = MU * k0
    rows = 256 * j + 128 * CHILDREN + 128 * MU  # N lies in phase 1, beside spare rows
    leaf = 2 * (up(rows, 16 * MU) + 2 + R) + SALT  # the f_i, M, M' and the U_h
    messages = [
        PORTS + t * DIGEST,
        2 * R * (k + r),
        16 * (316 + 64 * CHILDREN),
        16 * (5 * (m2 - 1) + 1),
        16 * k0,
        2 * (k + 128 * MU),
    ]
    sponge = lambda size: up(size + 16, RATE)  # with a tag, a nonce and padding
    calls = sum(map(sponge, messages)) + t * (sponge(leaf) + d)
    size = sum(messages) + t * (leaf + d * DIGEST)
    A = k + 3 * r
    theta = max(A, k + r + 128 * MU) - 1
    bits = [
        16 * R * (r + 1) - log2_binomial(n, k + 2 * r + 1) + log2_binomial(A - r - 1, k + r),
        128 - log2(3),
        128 - log2(315),
        128 - log2(5 * (m2 - 1)),
        128 - log2(k0 + 16 * r),
        t * log2(n / theta),
    ]
    return dict(
        j=j,
        m2=m2,
        t=t,
        d=d,
        n=n,
        R=R,
        r=r,
        k0=k0,
        A=A,
        calls=calls,
        room=64 * j // CHILDREN - PREDICATE,
        bytes=size,
        bits=[round(b, 1) for b in bits],
    ), min(bits)


for target in (108, 112):
    best = None
    for d in (9, 10, 11):
        for t in range(16, (1 << 16 - d) + 1):
            for R in range(1, 9):
                r = next((r for r in range(40, 2000) if proof(32, t, d, R, r)[0]["bits"][0] > target), None)
                if r is None or MU * 1700 + 3 * r > t << d or proof(32, t, d, R, r)[1] < target:
                    continue
                # at least 128 groups of bit rows, and at most 256 points on the axis
                for j in range(32, 64):
                    p, b = proof(j, t, d, R, r)
                    if p["calls"] <= p["room"] and b >= target:
                        best = min(best or p, p, key=lambda x: x["bytes"])
                        break
    print(f"round errors below 2^-{target}:", best)

# The last set found: its challenges of step 1, and the true randomness that its prover draws.
j, R, r, k0 = (best[x] for x in ("j", "R", "r", "k0"))
k, grid = MU * k0, 256 * j + 128 * CHILDREN
polys = up(grid + 128 * MU, 16 * MU)
multipliers = 2 * R * (polys + 2) * (r + 1)
print(f"multipliers for {polys} f_i, M and M': {multipliers} bytes, {up(multipliers, RATE)} calls")
# N with its spare rows, M, M' in the kernel of rd, the U_h, and the added columns of the other rows
masks = 128 * MU * k0 + 16 * k + (16 * MU - 1) * k0 + 16 * R * (k + r) + (k0 - 1600) * grid
print(f"true randomness: masks {up(masks, 8)} bytes, salts {best['n'] * SALT} bytes")
