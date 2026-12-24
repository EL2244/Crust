"""ML-DSA-65 (FIPS 204) on numpy arrays, for models of protocols: the ring, the verifier, and a signer on chosen values.

Polynomials are arrays whose last axis has 256 entries. Nothing here is constant-time.
randomness-verifier.py checks verify() on the test cases of common/mldsa.
"""
import hashlib
import sys

import numpy as np

Q, N, K, L = 8380417, 256, 6, 5
ETA, TAU, BETA, OMEGA, D = 4, 49, 196, 55, 13
GAMMA1, GAMMA2 = 1 << 19, (Q - 1) // 32


def shake256(data, length):
    return hashlib.shake_256(data).digest(length)


# The ring. The transform evaluates at the roots 1753^(2 brv(i) + 1), in FIPS 204's order.
def _powers(base):
    table = np.ones((len(base), N), dtype=np.int64)
    for j in range(1, N):
        table[:, j] = table[:, j - 1] * base % Q
    return table


_ROOTS = np.array([pow(1753, 2 * int(format(i, "08b")[::-1], 2) + 1, Q) for i in range(N)], dtype=np.int64)
_FORWARD = _powers(_ROOTS).T.copy()
_BACKWARD = _powers(np.array([pow(int(r), -1, Q) for r in _ROOTS], dtype=np.int64)) * pow(N, -1, Q) % Q


def ntt(a):
    return (np.asarray(a, dtype=np.int64) % Q) @ _FORWARD % Q


def intt(a):
    return (a % Q) @ _BACKWARD % Q


def centre(a, m=Q):
    """The representative in (-m/2, m/2]."""
    a = np.asarray(a) % m
    return np.where(a > m // 2, a - m, a)


def power(a, e, m=Q):
    """a^e mod m, entry by entry, for m below 2^31."""
    a, r = np.asarray(a, dtype=np.int64) % m, np.ones_like(a, dtype=np.int64)
    while e:
        if e & 1:
            r = r * a % m
        a, e = a * a % m, e >> 1
    return r


def inverse(a, m=Q):
    return power(a, m - 2, m)


def mul(a, b):
    """The product in R_q. Either side may be a vector of polynomials."""
    return intt(ntt(a) * ntt(b) % Q)


def zmul(a, b):
    """The product in Z[X]/(X^256 + 1) of one polynomial a with each polynomial of b, for small entries."""
    b = np.asarray(b)
    rows = [np.append(np.convolve(a, p), 0) for p in b.reshape(-1, N)]
    return np.array([f[:N] - f[N:] for f in rows]).reshape(b.shape)


def conjugate(a):
    """a(1/X)."""
    return np.concatenate([a[..., :1], -a[..., :0:-1]], axis=-1)


def divide(a, d):
    """a / d in R_q, centred. None if d is no unit."""
    dh = ntt(d)
    return centre(intt(ntt(a) * inverse(dh) % Q)) if dh.all() else None


def expand_a(rho):
    """The matrix A in the transformed domain (Algorithm 32)."""
    A = np.zeros((K, L, N), dtype=np.int64)
    for r in range(K):
        for s in range(L):
            b = np.frombuffer(hashlib.shake_128(rho + bytes([s, r])).digest(1008), dtype=np.uint8).astype(np.int64)
            v = b[0::3] | b[1::3] << 8 | (b[2::3] & 127) << 16
            A[r, s] = v[v < Q][:N]
    return A


def apply(A, y):
    """A y in R_q^6, for y of shape (..., 5, 256)."""
    return intt((A * ntt(y)[..., None, :, :] % Q).sum(-2) % Q)


# Rounding.
def power2round(t):
    t0 = centre(t % Q, 1 << D)
    return (t % Q - t0) >> D, t0


def decompose(r):
    r = r % Q
    r0 = centre(r, 2 * GAMMA2)
    edge = r - r0 == Q - 1
    return np.where(edge, 0, (r - r0) // (2 * GAMMA2)), np.where(edge, r0 - 1, r0)


def high(r):
    return decompose(r)[0]


def use_hint(h, r):
    r1, r0 = decompose(r)
    return np.where(h == 1, np.where(r0 > 0, r1 + 1, r1 - 1) % 16, r1)


# Encodings.
def pack(values, bits):
    v = np.asarray(values, dtype=np.int64).reshape(-1)
    return np.packbits((v[:, None] >> np.arange(bits) & 1).astype(np.uint8).reshape(-1), bitorder="little").tobytes()


def unpack(data, bits):
    b = np.unpackbits(np.frombuffer(data, dtype=np.uint8), bitorder="little").reshape(-1, bits).astype(np.int64)
    return (b << np.arange(bits)).sum(1)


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


def challenge(mu, w1):
    """The commitment hash and the challenge polynomial."""
    ct = shake256(mu + pack(w1, 4), 48)
    return ct, sample_in_ball(ct)


def message_hash(pk, message, ctx=b""):
    return shake256(shake256(pk, 64) + bytes([0, len(ctx)]) + ctx + message, 64)


def sig_encode(ct, z, h):
    y, at = bytearray(OMEGA + K), 0
    for i in range(K):
        for j in np.flatnonzero(h[i]):
            y[at] = j
            at += 1
        y[OMEGA + i] = at
    return ct + pack(GAMMA1 - z, 20) + bytes(y)


def sig_decode(sig):
    """(commitment hash, z, h), or None for a malformed hint (Algorithms 27 and 21)."""
    y, h, at = sig[48 + 640 * L:], np.zeros((K, N), dtype=np.int64), 0
    for i in range(K):
        end = y[OMEGA + i]
        if end < at or end > OMEGA:
            return None
        places = list(y[at:end])
        if any(a >= b for a, b in zip(places, places[1:])):
            return None
        h[i, places] = 1
        at = end
    if any(y[at:OMEGA]):
        return None
    return sig[:48], (GAMMA1 - unpack(sig[48:48 + 640 * L], 20)).reshape(L, N), h


def verify(pk, message, sig, ctx=b""):
    """ML-DSA.Verify (Algorithms 3 and 8) on bytes."""
    parts = sig_decode(sig) if len(pk) == 1952 and len(sig) == 3309 else None
    if parts is None:
        return False
    ct, z, h = parts
    t1 = unpack(pk[32:], 10).reshape(K, N)
    w = (apply(expand_a(pk[:32]), z) - mul(sample_in_ball(ct), t1 << D)) % Q
    return bool(np.abs(z).max() < GAMMA1 - BETA) and ct == challenge(message_hash(pk, message, ctx), use_hint(h, w))[0]


# Keys and signatures on chosen values.
class Key:
    """A key pair. With no arguments the secret is drawn as in FIPS 204, uniform in [-4, 4]."""

    def __init__(self, rng, s1=None, s2=None):
        self.rho = rng.bytes(32)
        self.A = expand_a(self.rho)
        self.s1 = rng.integers(-ETA, ETA + 1, (L, N)) if s1 is None else s1
        self.s2 = rng.integers(-ETA, ETA + 1, (K, N)) if s2 is None else s2
        self.t = (apply(self.A, self.s1) + self.s2) % Q
        self.t1, self.t0 = power2round(self.t)
        self.pk = self.rho + pack(self.t1, 10)


def finish(A, t1, w1, ct, c, z):
    """Makes the hint from public values. A signature, or None if the verifier would refuse."""
    if np.abs(z).max() >= GAMMA1 - BETA:
        return None
    v = (apply(A, z) - mul(c, t1 << D)) % Q
    h = (high(v) != w1).astype(np.int64)
    if h.sum() > OMEGA or (use_hint(h, v) != w1).any():
        return None
    return sig_encode(ct, z, h)


def stock_attempt(key, mu, y):
    """One pass of FIPS 204's signing loop on a given nonce."""
    w = apply(key.A, y)
    ct, c = challenge(mu, high(w))
    if np.abs(decompose(w - zmul(c, key.s2))[1]).max() >= GAMMA2 - BETA:
        return None
    return finish(key.A, key.t1, high(w), ct, c, y + zmul(c, key.s1))


def forges(pk, s1, rng, message=b"never approved"):
    """Signs a fresh message from s1 and the public key alone. True if the verifier accepts."""
    if s1 is None or np.abs(s1).max() > 5000:
        return False
    A, t1, mu = expand_a(pk[:32]), unpack(pk[32:], 10).reshape(K, N), message_hash(pk, message)
    for _ in range(300):
        y = rng.integers(-GAMMA1 + 1, GAMMA1 + 1, (L, N)) // 2
        w1 = high(apply(A, y))
        ct, c = challenge(mu, w1)
        sig = finish(A, t1, w1, ct, c, y + zmul(c, s1))
        if sig:
            return verify(pk, message, sig)
    return False


# Linear algebra and sharing over a prime field below 2^31.
def solve(M, y, p=Q):
    """The solution of M x = y mod p, and whether the spare rows agree. None if M lacks full column rank."""
    A = np.concatenate([M % p, (y % p)[:, None]], 1)
    for c in range(M.shape[1]):
        rows = np.flatnonzero(A[c:, c])
        if len(rows) == 0:
            return None, False
        A[[c, c + rows[0]]] = A[[c + rows[0], c]]
        A[c] = A[c] * pow(int(A[c, c]), -1, p) % p
        f = A[:, c].copy()
        f[c] = 0
        A[:, c:] = (A[:, c:] - f[:, None] * A[c, c:][None, :]) % p
    return A[:M.shape[1], -1], not A[M.shape[1]:, -1].any()


def lagrange(xs, at, p=Q):
    """Weights that give the value at the point 'at' from values at xs."""
    out = []
    for a in xs:
        top = bottom = 1
        for b in xs:
            if b != a:
                top, bottom = top * (at - b) % p, bottom * (a - b) % p
        out.append(top * pow(bottom, -1, p) % p)
    return out


def interpolate(xs, ys, at, p=Q):
    return sum(w * y % p for w, y in zip(lagrange(xs, at, p), ys)) % p


# Output.
def report(kind, text, got, words=("recovered", "not recovered")):
    """One line for an event, a control or a mend. An event must succeed, and a control or a mend must not."""
    print(f"{kind:7} | {text} | {words[0] if got else words[1]}", flush=True)
    if bool(got) != (kind == "event"):
        sys.exit(f"unexpected result: {text}")
