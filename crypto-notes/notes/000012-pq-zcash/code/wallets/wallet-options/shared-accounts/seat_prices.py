#!/usr/bin/env python3
# Upload of a flat payment proof with posted approvals, and with a fixed number of signatures in every payment (printed as seats); computed, unique-decoding regime.
from math import ceil, log2

K0 = 1664


def proof(beta, sig, n=2, mu=8, t=128):
    "KB and verifier calls at beta blocks, n inputs, t columns opened, sig masked bytes"
    k = mu * K0
    l = t * mu * (65536 // (t * mu))
    s = 7
    m2 = 32 if beta < 32 else 64 if beta < 64 else 128
    ms = [64, m2, ceil(128 * beta / m2) + 1]
    D = sum(m - 1 for m in ms)
    assert (l + k + 1) // 2 >= k + 128 * mu and ceil(t / mu) <= 62 and t <= K0 - 128 and D <= K0
    M = beta * 8192 // (16 * mu) + ceil(2175 / (16 * (mu - 1))) + 2
    col = 2 * (M + s) + 32
    dep = ceil(log2(l // t))
    P = [16 * (5 * (m - 1) + 1) for m in ms]
    w = [32 + sig + 64 * (2 * n + 1) + 32 * (n + 1), 2 * s * k + P[0], P[1], P[2], 16 * (K0 + D), 2 * (k + 128 * mu)]
    body = sum(w) + 24 + t * (col + 64 * dep)
    calls = (
        ceil((w[0] + 64 * t + 8) / 136)
        + sum(ceil((x + 72) / 136) for x in w[1:])
        + t * (ceil((col + 8) / 136) + dep)
        + 2 * n
        + 1
    )
    return round(body / 1e3, 1), calls


# units of 128 rows (32 calls), 64 a block; one hash seat takes 12 blocks + 43 units, the cell 8 units, class K takes K/32 blocks
for R in (0, 1, 2, 4, 6, 15):
    calls = R * (39 + 4 + 2) + (4 + 2 + 2 + 1 + ceil(65 * R / 136) if R else 0)
    u = 2 * R + (1 if R else 0)
    for K in (128, 512):
        be = 12 + ceil((51 + u) / 64) + K // 32
        print(
            "posted reads",
            R,
            "t <=",
            R + 1,
            "calls",
            calls,
            "units",
            u,
            "K",
            K,
            "blocks",
            be,
            "KB, verifier calls",
            *proof(be, 17088 + (65 * R + 33 if R else 0))
        )
# a seat: masked bytes (ML-DSA: z, challenge hash, one bit a hint position) and blocks; the ML-DSA blocks (1, 2, 2 a seat) are inputs
for nm, sg, bl in (
    ("hash", 17088, lambda R: 12 * R + ceil((43 * R + 8) / 64)),
    ("ML-DSA-44", 2464, lambda R: R),
    ("ML-DSA-65", 3440, lambda R: 2 * R),
    ("ML-DSA-87", 4800, lambda R: 2 * R),
):
    for R in (1, 2, 3, 4):
        for K in (128, 256, 512):
            be = bl(R) + K // 32
            print(nm, "seats", R, "K", K, "blocks", be, "KB, verifier calls", *proof(be, sg * R))
