"""The parts of FIPS 204 for all three parameter sets, on numpy arrays.

S = Set(44), Set(65) or Set(87) holds the constants and the steps that depend on them.
stock_verify hands a signature to OpenSSL's verifier through the package cryptography.
"""
import hashlib
import numpy as np
from _fips204 import Q, D, ntt, intt, centre, pack, power2round, message_rep, pk_encode  # noqa: F401

_ROWS = {  # k, l, eta, tau, log2 gamma1, cells, omega, bytes of the challenge digest
    44: (4, 4, 2, 39, 17, 44, 80, 32),
    65: (6, 5, 4, 49, 19, 16, 55, 48),
    87: (8, 7, 2, 60, 19, 16, 75, 64),
}


class Set:
    def __init__(self, name):
        self.name = name
        self.K, self.L, self.ETA, self.TAU, g, self.CELLS, self.OMEGA, self.CT = _ROWS[name]
        self.BETA = self.TAU * self.ETA
        self.G1, self.ZBITS = 1 << g, g + 1
        self.G2 = (Q - 1) // (2 * self.CELLS)
        self.W1BITS = (self.CELLS - 1).bit_length()
        self.VAR = self.ETA * (self.ETA + 1) / 3  # variance of a coefficient of the key
        self.PK = 32 + 320 * self.K
        self.SIG = self.CT + 32 * self.L * self.ZBITS + self.OMEGA + self.K

    def expand_a(self, rho):
        A = np.zeros((self.K, self.L, 256), dtype=np.int64)
        for r in range(self.K):
            for s in range(self.L):
                b = np.frombuffer(hashlib.shake_128(rho + bytes([s, r])).digest(840 + 168), dtype=np.uint8).astype(np.int64)
                v = b[0::3] + (b[1::3] << 8) + ((b[2::3] & 127) << 16)
                A[r, s] = v[v < Q][:256]
        return A

    def mat(self, Ahat, vhat):
        """A times v, both in the NTT domain; v may carry leading axes."""
        return np.stack([(Ahat[r] * vhat % Q).sum(axis=-2) % Q for r in range(self.K)], axis=-2)

    def times(self, Ahat, v):
        """A times v, for v in coefficients."""
        return intt(self.mat(Ahat, ntt(v)))

    def sample_in_ball(self, ct):
        s = hashlib.shake_256(ct).digest(8 + 1024)
        signs, pos, c = int.from_bytes(s[:8], "little"), 8, [0] * 256
        for i in range(256 - self.TAU, 256):
            while s[pos] > i:
                pos += 1
            j = s[pos]
            pos += 1
            c[i], c[j] = c[j], 1 - 2 * (signs & 1)
            signs >>= 1
        return np.array(c, dtype=np.int64)

    def decompose(self, r):
        r = r % Q
        r0 = r % (2 * self.G2)
        r0 = np.where(r0 > self.G2, r0 - 2 * self.G2, r0)
        top = r - r0 == Q - 1
        return np.where(top, 0, (r - r0) // (2 * self.G2)), np.where(top, r0 - 1, r0)

    def high_bits(self, r):
        return self.decompose(r)[0]

    def low_bits(self, r):
        return self.decompose(r)[1]

    def use_hint(self, h, r):
        r1, r0 = self.decompose(r)
        return np.where(h == 1, (r1 + np.where(r0 > 0, 1, -1)) % self.CELLS, r1)

    def challenge(self, mu, w1):
        return hashlib.shake_256(mu + pack(w1, self.W1BITS)).digest(self.CT)

    def mul(self, c, v):
        """c times v, centred; v may carry leading axes."""
        return centre(intt(ntt(c) * ntt(v) % Q))

    def sig_encode(self, ct, z, h):
        y, n = bytearray(self.OMEGA + self.K), 0
        for i in range(self.K):
            for j in np.nonzero(h[i])[0]:
                y[n] = j
                n += 1
            y[self.OMEGA + i] = n
        return ct + pack(self.G1 - z, self.ZBITS) + bytes(y)

    def keygen(self, rng):
        """A key with the standard's distribution, from numpy's generator (for models only)."""
        rho = rng.bytes(32)
        A = self.expand_a(rho)
        s1 = rng.integers(-self.ETA, self.ETA + 1, (self.L, 256))
        s2 = rng.integers(-self.ETA, self.ETA + 1, (self.K, 256))
        t = (self.times(A, s1) + s2) % Q
        t1, t0 = power2round(t)
        return dict(rho=rho, A=A, s1=s1, s2=s2, t=t, t1=t1, t0=t0, pk=pk_encode(rho, t1))

    def attempt(self, key, mu, y):
        """One pass of the standard's loop on the nonce y: (signature or None, the reason)."""
        w = self.times(key["A"], y)
        ct = self.challenge(mu, self.high_bits(w))
        c = self.sample_in_ball(ct)
        z = y + self.mul(c, key["s1"])
        r = (w - self.mul(c, key["s2"])) % Q
        if np.abs(z).max() >= self.G1 - self.BETA:
            return None, "z"
        if np.abs(self.low_bits(r)).max() >= self.G2 - self.BETA:
            return None, "low"
        ct0 = self.mul(c, key["t0"])
        h = (self.high_bits(r) != self.high_bits(r + ct0)).astype(np.int64)
        if np.abs(ct0).max() >= self.G2:
            return None, "ct0"
        if h.sum() > self.OMEGA:
            return None, "hints"
        return self.sig_encode(ct, z, h), "pass"

    def stock_verify(self, pk, msg, sig):
        from cryptography.exceptions import InvalidSignature
        from cryptography.hazmat.primitives.asymmetric import mldsa
        try:
            getattr(mldsa, f"MLDSA{self.name}PublicKey").from_public_bytes(pk).verify(sig, msg)
            return True
        except (InvalidSignature, ValueError):
            return False
