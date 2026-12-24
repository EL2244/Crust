"""Derived keys and adaptor signatures, handed to a stock ML-DSA-65 verifier, with controls and three attacks.

Run: python3 runs.py   (about three minutes)
The verifier is the ML-DSA of the cryptography package. Signers are honest ideal boxes: this tests algebra, not protocols.
"""
import hashlib
import numpy as np
from scipy.special import ndtr
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey
from _mldsa import *

rng = np.random.default_rng(1)
rho = rng.bytes(32)
A = expand_a(rho)
short = lambda g, rows: g.integers(-4, 5, (rows, 256))
mul_a = lambda v: intt(mat(A, ntt(v)))
mul_c = lambda c, v: centre(intt(ntt(c) * ntt(v) % Q))
low = lambda r: centre(r % Q - high_bits(r) * 2 * G2)
pk_of = lambda t: pk_encode(rho, power2round(t)[0])
gauss = lambda s, rows: np.rint(rng.normal(0, s, (rows, 256))).astype(np.int64)
s1, s2 = short(rng, L), short(rng, K)
T = (mul_a(s1) + s2) % Q
OFF = np.eye(256, dtype=np.int64)
A_OFF = np.stack([intt(A[:, 0] * ntt(o) % Q) for o in OFF])


def valid(pk, sig, msg=None, mu=None):
    try:
        key = MLDSA65PublicKey.from_public_bytes(pk)
        key.verify(sig, msg) if mu is None else key.verify_mu(sig, mu)
        return True
    except InvalidSignature:
        return False


def uniform_signer(mu, Y=0, nonce=None):
    """The tests of FIPS 204 on a hidden commitment. Gives (w1, c~, z)."""
    g = rng if nonce is None else np.random.default_rng(list(nonce))
    while True:
        y = g.integers(-G1 + 1, G1 + 1, (L, 256))
        w = (mul_a(y) + Y) % Q
        w1 = high_bits(w)
        ct = challenge(mu, w1)
        c = sample_in_ball(ct)
        z = y + mul_c(c, s1)
        if abs(z).max() < G1 - BETA and abs(centre(w - 2 * G2 * w1) - mul_c(c, s2)).max() < G2 - BETA:
            return w1, ct, z


def gaussian_signer(mu, Y=0, other=None, scale=1.0):
    """An open commitment, a steered offset and one scalar test. other is a second signer's commitment."""
    d1, d2 = 124000 * scale, 23000 * scale
    while True:
        y, y2 = gauss(d1, L), gauss(d2, K)
        W = (mul_a(y) + y2 + Y + (0 if other is None else other) + A_OFF) % Q
        e = ndtr((abs(low(W)) - G2) / 28500.0).sum(axis=(1, 2)).argmin()
        w1 = high_bits(W[e])
        ct = challenge(mu, w1)
        c = sample_in_ball(ct)
        v1, v2 = mul_c(c, s1), mul_c(c, s2)
        theta = -((2 * y * v1 + v1 * v1).sum() / d1**2 + (2 * y2 * v2 + v2 * v2).sum() / d2**2) / 2
        if rng.random() < np.exp(theta - 0.4):
            z = y + v1
            z[0] += OFF[e]
            return w1, ct, z


def finish(t, w1, ct, z):
    """The public last step for the key t: the bound on z and the hints."""
    r = (mul_a(z) - intt(ntt(sample_in_ball(ct)) * ntt(power2round(t)[0] << D) % Q)) % Q
    h = high_bits(r) != w1
    got = np.where(h, (high_bits(r) + np.where(low(r) > 0, 1, -1)) % 16, high_bits(r))
    bad = abs(z).max() >= G1 - BETA or h.sum() > OMEGA or (got != w1).any()
    return None if bad else sig_encode(ct, z, h)


def derive(t, cc, label, depth):
    seed = hashlib.shake_256(b"derive" + rho + pack(t, 23) + cc + label).digest(64)
    g = np.random.default_rng(list(seed[:32]))
    g1, g2 = short(g, L), short(g, K)
    child = (t + mul_a(g1) + g2) % Q
    top = np.sort(abs(power2round(child)[1]), axis=1)[:, -TAU:].sum(axis=1).max()
    assert top + BETA * depth <= TAU << 12
    return child, seed[32:], g1


def statement():
    u1, u2 = short(rng, L), short(rng, K)
    return (mul_a(u1) + u2) % Q, u1


def preverify(Y, w1, ct, zh):
    r = (mul_a(zh) - intt(ntt(sample_in_ball(ct)) * ntt(power2round(T)[0] << D) % Q) + Y) % Q
    worst = (high_bits(r - 4) != w1) | (high_bits(r + 4) != w1)
    return abs(zh).max() < G1 - BETA - 4 and abs(centre(r - 2 * G2 * w1)).max() <= 2 * G2 - 6 and worst.sum() <= OMEGA


N = 40
for name, sign in (("uniform", uniform_signer), ("Gaussian", gaussian_signer)):
    for depth in (1, 2, 5):
        t, cc, g1 = T, bytes(32), 0
        for j in range(1, depth + 1):
            t, cc, step = derive(t, cc, b"label %d" % j, j)
            g1 = g1 + step
        made = good = parent = moved = fits = 0
        while made < N:
            msg = rng.bytes(16)
            mu = message_rep(pk_of(t), msg)
            w1, ct, z = sign(mu)
            sig = finish(t, w1, ct, z + mul_c(sample_in_ball(ct), g1))
            if sig is None:
                continue
            made += 1
            good += valid(pk_of(t), sig, msg)
            parent += valid(pk_of(T), sig, msg)
            back = finish(T, w1, ct, z)
            if back is not None:
                fits += 1
                parent += valid(pk_of(T), back, msg)
                moved += valid(pk_of(T), back, mu=mu)
        print(f"{name}, depth {depth}: {good} of {made} verify under the child, {parent} under the parent; with a bare mu {moved} of {fits} move to the parent")
    made = good = exact = alone = wrong = 0
    while made < N:
        Y, u1 = statement()
        msg = rng.bytes(16)
        w1, ct, zh = sign(message_rep(pk_of(T), msg), Y)
        if not preverify(Y, w1, ct, zh):
            continue
        sig = finish(T, w1, ct, zh + u1)
        made += 1
        good += valid(pk_of(T), sig, msg)
        bits = int.from_bytes(sig[48:3248], "little")
        z = G1 - np.array([bits >> (20 * i) & 0xFFFFF for i in range(1280)]).reshape(L, 256)
        exact += (z - zh == u1).all()
        alone += finish(T, w1, ct, zh) is not None
        wrong += finish(T, w1, ct, zh + u1 + np.eye(L, 256, dtype=np.int64)) is not None
    print(f"{name}, adaptor: {good} of {made} adapt and verify, {exact} give the witness; {alone} complete alone, {wrong} with a wrong witness")

for cheat in (0, 1):
    wins = 0
    for _ in range(N):
        Y, msg = statement()[0], rng.bytes(16)
        y, y2 = gauss(87000, L), gauss(16000, K)
        w1, ct, z = gaussian_signer(message_rep(pk_of(T), msg), Y, mul_a(y) + y2 - cheat * Y, 0.7)
        sig = finish(T, w1, ct, z + y)
        wins += sig is not None and valid(pk_of(T), sig, msg)
    print(f"second signer {'subtracts' if cheat else 'leaves'} the statement: {wins} of {N} responses give a signature with no witness")

for reads in (0, 1):
    keys = 0
    for trial in range(10):
        mu, seen, found = message_rep(pk_of(T), b"%d" % trial), [], False
        for _ in range(12):
            Y = statement()[0]
            w1, ct, z = uniform_signer(mu, Y, hashlib.shake_256(mu + (pack(Y, 23) if reads else b"")).digest(32))
            c = sample_in_ball(ct)
            for c2, z2 in seen:
                d = ntt(c - c2)
                if abs(z - z2).max() <= 2 * BETA and (d != 0).all():
                    inv = np.array([pow(int(x), Q - 2, Q) for x in d])
                    found |= bool((centre(intt(ntt(z - z2) * inv % Q)) == s1).all())
            seen.append((c, z))
        keys += found
    print(f"nonce derived from mu {'and the statement' if reads else 'only'}: the key from 12 pre-signatures in {keys} of 10 trials")
