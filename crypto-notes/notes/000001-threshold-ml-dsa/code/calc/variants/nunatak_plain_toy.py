"""A model of the signers on cores that leave the hash alone (proofs/nunatak-plain-cores.md), at full size, under a stock verifier.

Run:  python3 nunatak_plain_toy.py

Adders are exact sums of indices over f + 1 summands, and no pad, tag or check is played. Each release is compared with FIPS 204's
own loop on the same nonce, and goes to the ML-DSA-65 verifier of the package cryptography. Part 1 has short masks and reuses nonces
and blocks. Part 2 is part 1 on a coarse grid. The controls drop the rules that they name
and must release something that the stock signer refuses.
"""
import sys

import numpy as np
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey

from _fips204 import *

G, B, rng, bad = 2 * G2, G1 - BETA - 1, np.random.default_rng(11), []
mul = lambda c, v: centre(intt(ntt(c) * ntt(v) % Q))
inv = lambda k: pow(k, -1, Q)
enc = lambda x: np.minimum(x + x // 1023, (1 << 23) - 1)          # the larger preimage under F - floor(F / 1024)


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds:
        bad.append(name)


def item(f, rows, k, b, end=None):
    """f + 1 uniform residues, each lifted to a multiple of k. end: f owners sit at this end of their cells."""
    xi = rng.integers(0, Q, (f + 1, rows, 256))
    F = enc(xi)
    if end is not None:                                                           # a cheater may take the smaller preimage
        F[1:] = (F[1:] >> (23 - b) << (23 - b)) + end * ((1 << (23 - b)) - 1)
        xi = F - (F >> 10)
    return dict(xi=xi.sum(0) % Q, I=((((-xi) % k) << b) + (F >> (23 - b))).sum(0))


ranges = lambda f, b: ((f + 1) * 2 ** (23 - b) - Q // 2 ** b, f + 1)      # kappa+ and kappa- of Lemma 3 on cores, for leaders


def nonce(f, b, end):
    n = item(f, L, 8, b, end)
    n["U"] = rng.integers(0, 8, (f + 1, L, 256)).sum(0)
    n["g"] = ((n["I"] >> b) + n["U"]) % 8
    return n


def round_w(f, core, bp, b2, w, end):
    """The exact difference, its index on b2 digits, and the top. w holds the masks and the centring."""
    U2 = rng.integers(0, 16, (f + 1, K, 256))
    U2[1:] = U2[1:] if end is None else 15 * end
    U2 = U2.sum(0)
    D = (w + G2 - (core["xi"] - U2) * inv(16)) % Q
    J = (32 * D * 2 ** b2 + Q) // (2 * Q)
    top = ((((core["I"] >> (bp - b2)) + J) >> b2) + U2) % 16
    return dict(x=(core["xi"] + 16 * D) % Q, w1=top, rest=16 * D - J * Q / 2 ** b2)


def keygen():
    rho = rng.bytes(32)
    A, s1, s2 = expand_a(rho), rng.integers(-4, 5, (L, 256)), rng.integers(-4, 5, (K, 256))
    t = (intt(mat(A, ntt(s1))) + s2) % Q
    t1, t0 = power2round(t)
    return A, s1, s2, t1, t0, pk_encode(rho, t1)


def stock(key, mu, y):
    """FIPS 204's loop on the nonce y: the signature, or None."""
    A, s1, s2, t1, t0, _ = key
    w = intt(mat(A, ntt(y % Q))) % Q
    w1 = high_bits(w)
    ct = challenge(mu, w1)
    c = sample_in_ball(ct)
    z, v = y + mul(c, s1), (w - mul(c, s2)) % Q
    h = (high_bits((v + mul(c, t0)) % Q) != high_bits(v)).astype(int)
    r0 = centre(v - G * high_bits(v))
    fine = y.min() > -G1 and y.max() <= G1 and np.abs(z).max() < G1 - BETA and np.abs(r0).max() < G2 - BETA and h.sum() <= OMEGA
    return sig_encode(ct, z, h) if fine else None


def finish(key, msg, mu, y, ct, c, w1, z, st):
    A, _, _, t1, _, pk = key
    h = (high_bits((intt(mat(A, ntt(z % Q))) - mul(c, t1 << D)) % Q) != w1).astype(int)
    st["rel"] += 1
    same = h.sum() <= OMEGA and np.abs(z).max() < G1 and stock(key, mu, centre(y)) == sig_encode(ct, z, h)
    st["stock"] += same
    if same:
        MLDSA65PublicKey.from_public_bytes(pk).verify(sig_encode(ct, z, h), msg)


def short(count, f=12, b=20, bp=16, b2=14, W=63, J=2, W2=9, J2=4, end=None, drop=None):
    T, key, st = f + 1, keygen(), dict(att=0, blk=0, non=0, rel=0, stock=0)
    A, s1, s2, _, t0, pk = key
    (kp, km), (kp2, km2), R, R2 = ranges(f, b), ranges(f, bp), T * (W - 1) + W * (J - 1), T * (W2 - 1) + W2 * (J2 - 1)
    c0, c2 = (8 * R + 7 * T - kp + km) // 16, (16 * R2 + 15 * T - kp2 + km2) // 32
    n, core = nonce(f, b, end), item(f, K, 16, bp, end)
    while st["rel"] < count:
        msg = b"m%d" % st["rel"]
        mu = message_rep(pk, msg)
        piece = lambda w, rows: rng.integers(0, w, (T, rows, 256)) if end is None else np.concatenate([rng.integers(0, w, (1, rows, 256)), np.full((f, rows, 256), end * (w - 1))])
        m, m2 = piece(W, L).sum(0) + W * rng.integers(0, J, (L, 256)), piece(W2, K).sum(0) + W2 * rng.integers(0, J2, (K, 256))
        m2 = m2 + (300 if drop == "term" else 0)                                  # a term that nobody checks
        y = ((n["xi"] + n["g"] - n["U"]) * inv(8) - G - m + c0) % Q
        a = round_w(f, core, bp, b2, intt(mat(A, ntt(y))) + m2 - c2, end)
        st["att"] += 1
        ct = challenge(mu, a["w1"])
        c = sample_in_ball(ct)
        p2, new, rest = (a["x"] - 16 * mul(c, s2)) % Q, item(f, K, 16, bp, end), a["rest"] * (drop not in ("rest", "rho"))
        v = p2 + a["w1"] - 8 * G
        hi, lo = v // 16 + c2, -((15 * T - v) // 16) - (R2 - c2)
        edge = 16 * BETA * (drop not in ("rest", "edge"))
        good = (p2 >= kp2 + rest + edge) & (p2 < Q - km2 + rest - edge) & (((hi < G2 - BETA) & (lo > BETA - G2)) | (drop in ("masks", "rest")))
        for blk in range(3):
            st["blk"] += 1
            for k in core:
                core[k][2 * blk:2 * blk + 2] = new[k][2 * blk:2 * blk + 2]
            if not good[2 * blk:2 * blk + 2].all():
                break
        e = mul(c, t0)
        if not good.all() or ((hi + e > G2) | (lo + e <= -G2)).sum() > OMEGA:
            continue
        psi, old, n = (n["xi"] + 8 * mul(c, s1)) % Q, n, nonce(f, b, end)
        st["non"] += 1
        if ((psi >= max(kp + 8 * BETA, 8 * (G + R - c0 - B) + 7 * T)) & (psi < min(Q - km - 8 * BETA, 8 * (G - c0 + B) - 6))).all():
            finish(key, msg, mu, y, ct, c, a["w1"], (psi + old["g"] - old["U"]) // 8 - G - m + c0, st)
    return st


print("1. Short masks, 13 summands, three stages")
for name, count, kw in (("honest", 150, {}), ("twelve at the low ends of cells, masks and dithers", 60, dict(end=0)), ("at the high ends", 60, dict(end=1))):
    s = short(count, **kw)
    check(f"{name}: {s['stock']} of {s['rel']} releases are the stock signer's and verify; attempts {s['att'] / count:.2f}, cores {s['blk'] / 3 / count:.2f}, nonces {s['non'] / count:.2f}", s["stock"] == s["rel"])
for name, kw in (("a term of the difference that nobody checks", dict(drop="term")), ("no test for the range of the masks", dict(drop="masks", end=1)), ("no margin and no remainder in the window, and no test for the range of the masks", dict(drop="rest", end=1))):
    s = short(100, **kw)
    check(f"control, {name}: {s['rel'] - s['stock']} of {s['rel']} releases are not the stock signer's", s["stock"] < s["rel"])
print("2. Short masks on a coarse grid (9 middle digits, masks of nine values), where the window binds; the test for the range of the masks stays")
COARSE, rng = dict(b2=9, J2=1), np.random.default_rng(12)
for name, count, kw in (("honest", 20, {}), ("twelve at the low ends", 20, dict(end=0)), ("at the high ends", 60, dict(end=1))):
    s = short(count, **COARSE, **kw)
    check(f"{name}: {s['stock']} of {s['rel']} releases are the stock signer's and verify; attempts {s['att'] / count:.2f}", s["stock"] == s["rel"])
for name, count, kw in (("no remainder in the window", 40, dict(drop="rho", end=0)), ("no margin in the window", 250, dict(drop="edge", end=1))):
    s = short(count, **COARSE, **kw)
    check(f"control, {name}: {s['rel'] - s['stock']} of {s['rel']} releases are not the stock signer's", s["stock"] < s["rel"])
sys.exit(1 if bad else 0)
