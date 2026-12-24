"""The compact design in a small form: keys, attempts and a wire code for ML-DSA-65. compact_inputs.py runs the parties around it.

It holds keys, hashes, the seed of coins, the guard and the tests on z, low bits and hints. The nonce is a rounded Gaussian and is never void.
The flag uses floats and runs once, and the seed of coins is derived once. The tests on t0 in the key check and on c t0, which never fails, are left out.
The wire code is a Rice code with lengths of its own. A decoder accepts a string only if it encodes to the same bytes.
"""
import functools
import hashlib

import numpy as np
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric import mldsa

from _mldsa_plain import BETA, D, GAMMA1, GAMMA2, K, L, OMEGA, Q, TAU, ZETA, Decompose, H, SampleInBall, UseHint, centre, pack, sigEncode, unpack

NARROW, WIDE, BOUND, LONG, ZMAX = 1, 2, 3308, 3309, GAMMA1 - BETA - 1
WIDTH = {NARROW: (2900, 37399975, 5377), WIDE: (5300, 67414022, 1874)}  # deviation, L_M, loop limit
LEAST = {NARROW: 2297, WIDE: 2436}  # mean lengths of this code, the least caps


def ntt(a):
    a = np.array(a, np.int64) % Q
    for n in (1, 2, 4, 8, 16, 32, 64, 128):
        v = a.reshape(-1, n, 2, 128 // n)
        t = v[:, :, 1] * ZETA[n:2 * n, None] % Q
        a = np.stack([v[:, :, 0] + t, v[:, :, 0] - t], 2) % Q
    return a.reshape(-1, 256)


def intt(a):
    for n in (128, 64, 32, 16, 8, 4, 2, 1):
        v = a.reshape(-1, n, 2, 128 // n)
        a = np.stack([v[:, :, 0] + v[:, :, 1], -ZETA[n:2 * n][::-1, None] * (v[:, :, 0] - v[:, :, 1])], 2) % Q
    return a.reshape(-1, 256) * 8347681 % Q


@functools.lru_cache(64)
def matrix(rho):
    def entry(r, s):
        b = np.frombuffer(hashlib.shake_128(rho + bytes([s, r])).digest(1008), np.uint8).astype(np.int64)
        v = b[0::3] + (b[1::3] << 8) + ((b[2::3] & 127) << 16)
        return v[v < Q][:256]
    return np.array([[entry(r, s) for s in range(L)] for r in range(K)])


def times(A, v): return intt((A * ntt(v) % Q).sum(1) % Q)
def by(c, v): return centre(intt(ntt(c) * ntt(v) % Q), Q)
def over(v, c): return centre(intt(ntt(v) * np.array([pow(int(x), -1, Q) if x else 0 for x in ntt(c)[0]]) % Q), Q)


def keygen(seed):
    """ML-DSA.KeyGen_internal."""
    x = H(seed + bytes([K, L]), 128)
    def short(i):
        b = np.frombuffer(H(x[32:96] + i.to_bytes(2, "little"), 544), np.uint8).astype(np.int64)
        b = np.stack([b & 15, b >> 4], 1).reshape(-1)
        return 4 - b[b < 9][:256]
    s = np.array([short(i) for i in range(L + K)])
    t = (times(matrix(x[:32]), s[:L]) + s[L:]) % Q
    t0 = centre(t, 1 << D)
    pk = x[:32] + pack((t - t0) >> D, 10)
    return dict(pk=pk, K=x[96:], tr=H(pk, 64), s1=s[:L], s2=s[L:], t0=t0)


def same(a, b): return all(np.array_equal(a[k], b[k]) for k in a)


def spectrum_passes(s1):
    power = (np.abs(np.fft.fft(s1 * np.exp(1j * np.pi * np.arange(256) / 256))) ** 2).sum(0)
    a0 = int((s1 * s1).sum())
    return a0 <= 9102 and ((power - a0) ** 2).mean() <= 19370000 and power.max() - a0 <= 17919


def formatted(ctx, msg): return bytes([0, len(ctx) % 256]) + ctx + msg
def mu_of(tr, m): return H(tr + m, 64)


def coins(key, w, cap, rnd, mu):
    named = b"compact/nonce" + bytes([w]) if cap is None else b"compact/capped" + bytes([w]) + cap.to_bytes(2, "little")
    return H(key + named + rnd + mu, 64)


def nonce(seed, a, w):
    g = np.random.default_rng(list(H(seed + a.to_bytes(4, "little"), 32)))
    return np.rint(g.normal(0, WIDTH[w][0], (L, 256))).astype(np.int64), g.random()


def attempt(key, w, seed, a, mu, shift=0):
    """Gives the kind, the hash and a signature. A shift is a fault in the first coefficient of the nonce."""
    y, u = nonce(seed, a, w)
    y[0, 0] += shift
    V, x = WIDTH[w][0] ** 2, times(matrix(key["pk"][:32]), y)
    ct = H(mu + pack(Decompose(x)[0], 4), 48)
    c = SampleInBall(ct)
    v = by(c, key["s1"])
    G = int(2 * (y * v).sum() + (v * v).sum()) + WIDTH[w][1]
    if G > 0 and u >= np.exp(-G / (2 * V)):
        return "flag", ct, None
    z, r, e = y + v, x - by(c, key["s2"]), by(c, key["t0"])
    h = (Decompose(r + e)[0] != Decompose(r)[0]).astype(np.int64)
    for kind, fails in (("z", np.abs(z).max() > ZMAX), ("low", np.abs(Decompose(r)[1]).max() >= GAMMA2 - BETA), ("hint", h.sum() > OMEGA), ("guard", (z * z).sum(1).min() < 32 * V)):
        if fails:
            return kind, ct, None
    return "release", ct, sigEncode(ct, z, h)


def high_part(pk, c, z, h): return pack(UseHint(h, times(matrix(pk[:32]), z) - intt(ntt(c) * ntt(unpack(pk[32:1952], 10) << D) % Q)), 4)
def rebuilt(pk, mu, c, z, h): return H(mu + high_part(pk, c, z, h), 48)


def hint_of(spots, counts):
    h, at = np.zeros((K, 256), np.int64), 0
    for i, n in enumerate(counts):
        h[i, list(spots[at:at + n])] = 1
        at += n
    return h


def parts(sig):
    """c, z and h of 3,309 bytes that are an encoding, or None."""
    ends = list(sig[-K:])
    if len(sig) != LONG or ends != sorted(ends) or ends[-1] > OMEGA:
        return None
    z, h = GAMMA1 - unpack(sig[48:3248], 20), hint_of(sig[3248:], np.diff([0] + ends))
    return (SampleInBall(sig[:48]), z, h) if sigEncode(sig[:48], z, h) == sig and np.abs(z).max() <= ZMAX else None


def verifies(pk, mu, sig): return (p := parts(sig)) is not None and rebuilt(pk, mu, *p) == sig[:48]


def short_form(c, z, h):
    """A profile byte, the places and signs of c, the hint, and z: raw under profile 0, else low bits and a unary high part."""
    S, spots = int((z * z).sum()), np.flatnonzero(c)
    head = bytes(spots.tolist()) + pack(np.append(c[spots] < 0, [0] * 7).astype(np.int64), 1) + bytes(h.sum(1).tolist()) + bytes(int(j) for row in h for j in np.flatnonzero(row))
    if S > 320 * ZMAX ** 2:
        return b"\0" + head + pack(z + ZMAX, 20)
    b, u = (S // 1280).bit_length() // 2, (2 * np.abs(z) - (z < 0)).reshape(-1)
    ends = np.cumsum((u >> b) + 1)
    unary = np.ones(ends[-1], np.uint8)
    unary[ends - 1] = 0
    return bytes([b + 1]) + head + pack(u & (1 << b) - 1, b) + np.packbits(unary, bitorder="little").tobytes()


def encode(sig): return s if len(s := short_form(*parts(sig))) <= BOUND else sig


def decode(pk, mu, s):
    """The signature of a string, or None."""
    if len(s) == LONG:
        return s if verifies(pk, mu, s) and encode(s) == s else None
    if not 63 <= len(s) <= BOUND or s[0] > 20 or (n := sum(s[57:63])) > OMEGA:
        return None
    c, b, rest = np.zeros(256, np.int64), s[0] - 1, s[63 + n:]
    c[list(s[1:50])] = 1 - 2 * np.unpackbits(np.frombuffer(s[50:57], np.uint8), bitorder="little")[:TAU].astype(np.int64)
    if len(rest) < (3200 if b < 0 else 160 * b + 160):
        return None
    if b < 0:
        z = unpack(rest[:3200], 20) - ZMAX
    else:
        ends = np.flatnonzero(np.unpackbits(np.frombuffer(rest[160 * b:], np.uint8), bitorder="little") == 0)[:1280]
        if len(ends) < 1280:
            return None
        u = ((np.diff(ends, prepend=-1) - 1).reshape(L, 256) << b) + (unpack(rest[:160 * b], b) if b else 0)
        z = np.where(u & 1, -(u + 1) // 2, u // 2)
    h = hint_of(s[63:63 + n], s[57:63])
    if np.abs(z).max() > ZMAX or short_form(c, z, h) != s:
        return None
    ct = rebuilt(pk, mu, c, z, h)
    return sigEncode(ct, z, h) if np.array_equal(SampleInBall(ct), c) else None


def stock_accepts(pk, ctx, msg, sig):
    """The verifier of OpenSSL."""
    try:
        return mldsa.MLDSA65PublicKey.from_public_bytes(pk).verify(sig, msg, ctx) is None
    except (InvalidSignature, ValueError):
        return False


def stock_key(seed): return mldsa.MLDSA65PrivateKey.from_seed_bytes(seed).public_key().public_bytes_raw()


def stock_sign(seed, ctx, msg, rnd=bytes(32), tr=None):
    """The signer of FIPS 204 with a given rnd, for an adversary that holds a seed."""
    key, kappa = keygen(seed), 0
    mu = mu_of(tr or key["tr"], formatted(ctx, msg))
    rho = H(key["K"] + rnd + mu, 64)
    while True:
        y = GAMMA1 - np.concatenate([unpack(H(rho + (kappa + i).to_bytes(2, "little"), 640), 20) for i in range(L)])
        kappa, x = kappa + L, times(matrix(key["pk"][:32]), y)
        ct = H(mu + pack(Decompose(x)[0], 4), 48)
        c = SampleInBall(ct)
        z, r = y + by(c, key["s1"]), x - by(c, key["s2"])
        h = (Decompose(r + by(c, key["t0"]))[0] != Decompose(r)[0]).astype(np.int64)
        if np.abs(z).max() <= ZMAX and np.abs(Decompose(r)[1]).max() < GAMMA2 - BETA and h.sum() <= OMEGA:
            return sigEncode(ct, z, h)
