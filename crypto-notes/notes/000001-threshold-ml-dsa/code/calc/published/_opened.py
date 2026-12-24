"""Shared by p2_check.py and adsa_check.py: ML-DSA (FIPS 204) on numpy arrays, and what a reader of an opened A*y can do.

Signatures are checked by the verifier of the package cryptography. Nothing here is constant-time.
"""
import hashlib

import numpy as np
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric import mldsa

Q, N, D, GAMMA1 = 8380417, 256, 13, 1 << 19
GAMMA2 = (Q - 1) // 32
LEVELS = {  # k, l, eta, tau, omega, bytes of the challenge's hash, and the library's class (FIPS 204, Table 1)
    65: (6, 5, 4, 49, 55, 48, mldsa.MLDSA65PublicKey),
    87: (8, 7, 2, 60, 75, 64, mldsa.MLDSA87PublicKey),
}

# The ring Z_q[X]/(X^256 + 1), by evaluation at the 256 roots in the order of FIPS 204.
_ROOTS = [pow(1753, 2 * int(f"{i:08b}"[::-1], 2) + 1, Q) for i in range(N)]
_FORWARD = np.array([[pow(r, j, Q) for j in range(N)] for r in _ROOTS], dtype=np.int64).T
_BACKWARD = np.array([[pow(N, -1, Q) * pow(r, -j, Q) % Q for r in _ROOTS] for j in range(N)], dtype=np.int64).T


def ntt(a):
    return (np.asarray(a) % Q) @ _FORWARD % Q


def intt(a):
    return (np.asarray(a) % Q) @ _BACKWARD % Q


def centred(a):
    return (np.asarray(a) + Q // 2) % Q - Q // 2


def mul(c, x):
    return intt(ntt(c) * ntt(x))


def power2round(t):
    t = t % Q
    low = t % (1 << D)
    low = np.where(low > 1 << (D - 1), low - (1 << D), low)
    return (t - low) >> D, low


def decompose(r):
    r = r % Q
    low = r % (2 * GAMMA2)
    low = np.where(low > GAMMA2, low - 2 * GAMMA2, low)
    top = r - low == Q - 1
    return np.where(top, 0, (r - low) // (2 * GAMMA2)), np.where(top, low - 1, low)


def high(r):
    return decompose(r)[0]


def make_hint(z, r):
    return (high(r) != high(r + z)).astype(np.int64)


def shake(data, size=64):
    return hashlib.shake_256(data).digest(size)


def pack(a, bits):
    return sum(int(x) << (bits * i) for i, x in enumerate(np.ravel(a))).to_bytes(np.size(a) * bits // 8, "little")


class Stock:
    """One parameter set, one public matrix A and one source of coins."""

    def __init__(self, level, seed):
        self.k, self.l, self.eta, self.tau, self.omega, self.hash_bytes, self.key_class = LEVELS[level]
        self.beta = self.tau * self.eta
        self.rng = np.random.default_rng(seed)
        self.rho = self.rng.bytes(32)
        self.a = np.array([[self._entry(self.rho + bytes([s, r])) for s in range(self.l)] for r in range(self.k)])  # ExpandA

    @staticmethod
    def _entry(seed):
        stream = hashlib.shake_128(seed).digest(3 * 400)
        values = [int.from_bytes(stream[i : i + 3], "little") & 0x7FFFFF for i in range(0, len(stream), 3)]
        return [v for v in values if v < Q][:N]

    def image(self, x):
        """A*x."""
        return intt(np.einsum("kln,ln->kn", self.a, ntt(x)))

    def short(self, rows, bound):
        return self.rng.integers(-bound, bound + 1, (rows, N))

    def challenge(self, t1, message, w):
        mu = shake(shake(self.rho + pack(t1, 10)) + bytes(2) + message)  # The context string is empty.
        return shake(mu + pack(high(w), 4), self.hash_bytes)

    def ball(self, hashed):
        """SampleInBall."""
        stream = hashlib.shake_256(hashed).digest(8 + 4 * N)
        signs, c, at = int.from_bytes(stream[:8], "little"), np.zeros(N, dtype=np.int64), 8
        for i in range(N - self.tau, N):
            while stream[at] > i:
                at += 1
            j = stream[at]
            at += 1
            c[i] = c[j]
            c[j] = 1 - 2 * (signs & 1)
            signs >>= 1
        return c

    def verify(self, t1, message, signature):
        """Encodes the key and the signature, and calls the library's verifier."""
        hashed, z, h = signature
        if np.abs(centred(z)).max() >= GAMMA1 or h.sum() > self.omega:
            return False  # There is no encoding.
        places = bytes(int(j) for row in h for j in np.flatnonzero(row)).ljust(self.omega, bytes(1))
        encoded = hashed + pack(GAMMA1 - centred(z), 20) + places + bytes(int(x) for x in np.cumsum(h.sum(1)))
        try:
            self.key_class.from_public_bytes(self.rho + pack(t1, 10)).verify(encoded, message)
            return True
        except InvalidSignature:
            return False

    def read_s1(self, w, c, z):
        """Solves A*y = w at each root by elimination, and gives (z - y) / c."""
        w_hat, y_hat = ntt(w), np.zeros((self.l, N), dtype=np.int64)
        for s in range(N):
            rows = [[int(x) for x in self.a[i, :, s]] + [int(w_hat[i, s])] for i in range(self.k)]
            for col in range(self.l):
                pivot = next(i for i in range(col, self.k) if rows[i][col])
                rows[col], rows[pivot] = rows[pivot], rows[col]
                inverse = pow(rows[col][col], -1, Q)
                rows[col] = [x * inverse % Q for x in rows[col]]
                for i in range(self.k):
                    if i != col:
                        factor = rows[i][col]
                        rows[i] = [(x - factor * y) % Q for x, y in zip(rows[i], rows[col])]
            y_hat[:, s] = [rows[i][self.l] for i in range(self.l)]
        c_inverse = np.array([pow(int(x), -1, Q) for x in ntt(c)])
        return centred(intt((ntt(z) - y_hat) % Q * c_inverse))

    def signs(self, s1, t1, message, tries=200):
        """Whether s1 and the public key alone give a signature on the message that the verifier accepts."""
        e = (t1 << D) - self.image(s1)  # This is s2 - t0, which is short, if s1 is the key's.
        for _ in range(tries):
            y = self.short(self.l, GAMMA1 - 1)
            w = self.image(y)
            hashed = self.challenge(t1, message, w)
            c = self.ball(hashed)
            ce = mul(c, e)
            if self.verify(t1, message, (hashed, centred(y + mul(c, s1)), make_hint(ce, w - ce))):
                return True
        return False
