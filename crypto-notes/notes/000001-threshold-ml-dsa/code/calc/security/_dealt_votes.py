"""Parts for plays on votes that carry a share of a response: ML-DSA-87, a dealt key and nonce, sharings, and the quorum lock.

Real: the ring, the hashes and the encodings of FIPS 204, the verifier of the package cryptography, and Deal, Lock and
the Test of Open as specs/quorum-lock.md gives them (lock_fits_vectors compares them with the vectors of the crate).
Ideal: the dealer. Nothing here is constant-time.
"""
import functools
import hashlib
import os

import numpy as np
from Cryptodome.Hash import cSHAKE256
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA87PublicKey

from _mldsa65 import (D, GAMMA1, GAMMA2, N, Q, centre, decompose, divide, high, intt, inverse, lagrange, mul, ntt, pack, power2round,
                      report, shake256, unpack, use_hint, zmul)

K, L, TAU, BETA, OMEGA = 8, 7, 60, 120, 75


# ML-DSA-87.
def expand_a(rho):
    A = np.zeros((K, L, N), dtype=np.int64)
    for r in range(K):
        for s in range(L):
            b = np.frombuffer(hashlib.shake_128(rho + bytes([s, r])).digest(1008), dtype=np.uint8).astype(np.int64)
            v = b[0::3] | b[1::3] << 8 | (b[2::3] & 127) << 16
            A[r, s] = v[v < Q][:N]
    return A


def apply(A, y):
    return intt((A * ntt(y)[..., None, :, :] % Q).sum(-2) % Q)


def sample_in_ball(ct):
    stream = shake256(ct, 600)
    signs, at, c = int.from_bytes(stream[:8], "little"), 8, np.zeros(N, dtype=np.int64)
    for i in range(N - TAU, N):
        while stream[at] > i:
            at += 1
        j = stream[at]
        at += 1
        c[i] = c[j]
        c[j] = 1 - 2 * (signs & 1)
        signs >>= 1
    return c


def challenge(pk, message, w1):
    mu = shake256(shake256(pk, 64) + b"\0\0" + message, 64)
    ct = shake256(mu + pack(w1, 4), 64)
    return ct, sample_in_ball(ct)


def finish(pk, message, w1, z):
    """Makes the hint from public values. The bytes of a signature, or None if the format has no room for them."""
    if z is None or np.abs(z).max() >= GAMMA1 - BETA:
        return None
    ct, c = challenge(pk, message, w1)
    v = (apply(expand_a(pk[:32]), z) - mul(c, unpack(pk[32:], 10).reshape(K, N) << D)) % Q
    h = (high(v) != w1).astype(np.int64)
    if h.sum() > OMEGA or (use_hint(h, v) != w1).any():
        return None
    y, at = bytearray(OMEGA + K), 0
    for i in range(K):
        for j in np.flatnonzero(h[i]):
            y[at] = j
            at += 1
        y[OMEGA + i] = at
    return ct + pack(GAMMA1 - z, 20) + bytes(y)


def accepted(pk, message, sig):
    """The stock verifier."""
    if sig is None:
        return False
    try:
        MLDSA87PublicKey.from_public_bytes(pk).verify(sig, message)
        return True
    except InvalidSignature:
        return False


def sign_with(pk, s1, rng, message):
    """A signature from s1 and the public key alone, or None."""
    if s1 is None or np.abs(s1).max() > 2000:
        return None
    A = expand_a(pk[:32])
    for _ in range(40):
        y = rng.integers(-GAMMA1 // 2, GAMMA1 // 2, (L, N))
        w1 = high(apply(A, y))
        sig = finish(pk, message, w1, y + zmul(challenge(pk, message, w1)[1], s1))
        if sig:
            return sig
    return None


def gauss(rng, width, shape):
    return np.rint(rng.normal(0, width, shape)).astype(np.int64)


class View:
    """A key and a nonce for one view, as sums of 67 parts of widths 2.5 and 9.3 would give them.

    The dealer adds to the nonce the one of 128 small shifts that keeps the commitment farthest from the edges of its
    high bits, so that the hint of an honest signature fits the format.
    """

    def __init__(self, rng, key_width=20.5, nonce_width=76):
        rho = rng.bytes(32)
        A = expand_a(rho)
        self.s1, self.s2 = gauss(rng, key_width, (L, N)), gauss(rng, key_width, (K, N))
        self.y, self.e = gauss(rng, nonce_width, (L, N)), gauss(rng, nonce_width, (K, N))
        shifts = rng.integers(-1, 2, (128, L, N))
        room = GAMMA2 - np.abs(decompose(apply(A, self.y + shifts) + self.e)[1])
        self.y = self.y + shifts[np.exp(-(room / 20000) ** 2).sum((1, 2)).argmin()]
        self.pk = rho + pack(power2round((apply(A, self.s1) + self.s2) % Q)[0], 10)
        self.w1 = high((apply(A, self.y) + self.e) % Q)


# Sharings modulo q. Party i has the point i, and the secrets lie at 0, -1, -2 and so on.
@functools.cache
def _weights(xs, ats):
    return np.array([lagrange(xs, at % Q) for at in ats], dtype=np.int64)


def weights(xs, ats):
    return _weights(tuple(xs), tuple(ats))


def share(rng, secrets, degree, n):
    """Shares of the rows of secrets, packed in one polynomial of this degree. Entry i - 1 is the share of party i."""
    k = len(secrets)
    free = rng.integers(0, Q, (degree + 1 - k,) + secrets.shape[1:])
    values = np.concatenate([secrets % Q, free]).reshape(degree + 1, -1)
    out = weights([-a % Q for a in range(degree + 1)], range(1, n + 1)) @ values % Q
    return out.reshape((n,) + secrets.shape[1:])


def at_points(shares, ats):
    """The values at these points of the polynomial of least degree through shares, a map from party to share."""
    xs = sorted(shares)
    values = np.stack([shares[x] for x in xs])
    return (weights(xs, ats) @ values.reshape(len(xs), -1) % Q).reshape((len(ats),) + values.shape[1:])


def secrets_of(shares, k):
    return centre(at_points(shares, [-a for a in range(k)]))


# The quorum lock. An element of F_q[U]/(U^9 - 10) is an array of nine values.
TERMS, TAG = 5, 10
ONE = np.eye(9, dtype=np.int64)[0]


def H(label, data, size):
    return cSHAKE256.new(data=data, custom=b"quorum-lock/" + label).read(size)


def elements(label, data, count):
    b = np.frombuffer(H(label, data, 27 * count + 27 * count // 100 + 300), dtype=np.uint8).reshape(-1)
    b = b[:len(b) // 3 * 3].astype(np.int64)
    v = b[0::3] | b[1::3] << 8 | (b[2::3] & 127) << 16
    return v[v < Q][:9 * count].reshape(count, 9)


def times(a, b):
    """Each element of a times the element b."""
    M = np.array([[b[(k - i) % 9] * (1 if i <= k else 10) % Q for k in range(9)] for i in range(9)], dtype=np.int64)
    return a @ M % Q


def enc(a):
    return sum(int(x) << 23 * k for k, x in enumerate(a)).to_bytes(26, "little")


def powers(xs, count):
    return np.array([[pow(x, e, Q) for e in range(count)] for x in xs], dtype=np.int64)


def xor(a, b):
    return bytes(x ^ y for x, y in zip(a, b, strict=True))


def lock_deal(n, seed, instance):
    """The rows and the columns of each party."""
    f = (n - 1) // 3
    t = n - f
    phi = elements(b"deal", seed + instance, (TERMS + 1) * t * (f + 1)).reshape(TERMS + 1, t, f + 1, 9)
    points = range(1, n + 1)
    rows = np.einsum("il,kleu->ikeu", powers(points, t), phi) % Q
    columns = np.einsum("ie,kleu->iklu", powers(points, f + 1), phi) % Q
    return {i: (rows[i - 1], columns[i - 1]) for i in points}


def lock_digest(instance, message):
    return H(b"digest", instance + message, 48)


def multipliers(digest):
    return [ONE, *elements(b"multipliers", digest, TERMS)]


def mix(digest, parts):
    """The sum of the parts under the multipliers of the digest."""
    return sum(times(p, a) for p, a in zip(parts, multipliers(digest), strict=True)) % Q


def sealed(n, i, digest, salt, row, column, payload):
    """A vote from its row, the values of its column at 0 to n, and a salt."""
    head = digest + salt + bytes([i])
    key = enc(column[0])
    return dict(salt=salt, check=H(b"check", head + key, 24), row=row,
                tags=[H(b"tag", head + bytes([j]) + enc(column[j]), TAG) for j in range(1, n + 1)],
                ciphertext=xor(payload, H(b"pad", head + key, len(payload))))


def lock(n, i, held, digest, payload, seed):
    row, column = mix(digest, held[0]), mix(digest, held[1])
    salt = H(b"salt", seed + bytes([i]) + digest + payload, 16)
    return sealed(n, i, digest, salt, row, powers(range(n + 1), len(column)) @ column % Q, payload)


def unlock(digest, i, vote, key):
    """The payload of a vote under this key, or None if the check fails."""
    head = digest + vote["salt"] + bytes([i]) + enc(key)
    return xor(vote["ciphertext"], H(b"pad", head, len(vote["ciphertext"]))) if H(b"check", head, 24) == vote["check"] else None


def keys_from_rows(rows):
    """The rows, a map from party to row, interpolated at X = 0."""
    return at_points(rows, [0])[0]


def key_at(keys, i):
    return powers([i], len(keys))[0] @ keys % Q


def lock_test(n, digest, votes):
    """Test of Open on the T lowest voters. The polynomial of keys and the payloads, or None."""
    t = n - (n - 1) // 3
    if len(votes) < t:
        return None
    keys = keys_from_rows({j: votes[j]["row"] for j in sorted(votes)[:t]})
    opened = {i: unlock(digest, i, votes[i], key_at(keys, i)) for i in votes}
    opened = {i: x for i, x in opened.items() if x is not None}
    return (keys, opened) if len(opened) >= t else None


def lock_fits_vectors():
    """Whether Deal and Lock give the digest of all votes in the vectors of code/quorum-lock, and Test the keys, at each size."""
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "quorum-lock", "vectors", "quorum-lock.txt")
    lines = [line.strip().split(" = ") for line in open(path) if not line.startswith("#")]
    first, fits = dict(lines[:4]), []
    instance = bytes.fromhex(first["instance"])
    digest = lock_digest(instance, bytes.fromhex(first["message"]))
    for at, (name, value) in enumerate(lines):
        if name == "parties":
            n, given = int(value), {a: bytes.fromhex(b) for a, b in reversed(lines[at + 1:at + 11]) if a != "parties" and "tests" not in a}
            held = lock_deal(n, given["seed of the dealer"], instance)
            votes = [lock(n, i, held[i], digest, given["payloads"][32 * i - 32:32 * i], given["seeds"][32 * i - 32:32 * i]) for i in held]
            data = b"".join(v["salt"] + v["check"] + b"".join(map(enc, v["row"])) + b"".join(v["tags"]) + v["ciphertext"] for v in votes)
            keys, opened = lock_test(n, digest, dict(zip(held, votes)))
            fits.append(shake256(data, 32) == given["votes digest"] and b"".join(map(enc, keys)) == given["keys"]
                        and b"".join(opened.values()) == given["payloads"])
    return len(fits) == 4 and all(fits)
