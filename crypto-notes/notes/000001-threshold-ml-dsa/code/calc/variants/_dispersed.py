"""Parts of dispersed_toy.py: the stock signer, the circuit in the clear, shares, answers and Combine."""
import hashlib
import random
from math import ceil, comb, factorial, lcm, prod

import numpy as np
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey
from sympy import nextprime

import _fips204 as F


def H(*parts, n=32):
    return hashlib.shake_256(b"".join(parts)).digest(n)


# ---- FIPS 204, Algorithms 6 and 7 ----
def keygen(seed):
    x = H(seed, bytes([F.K, F.L]), n=128)
    rho, rho1, key = x[:32], x[32:96], x[96:]
    s = []
    for r in range(F.L + F.K):
        b = H(rho1, r.to_bytes(2, "little"), n=544)
        s.append([4 - v for byte in b for v in (byte & 15, byte >> 4) if v < 9][:256])
    s1, s2, A = np.array(s[:F.L]), np.array(s[F.L:]), F.expand_a(rho)
    t1, t0 = F.power2round((F.intt(F.mat(A, F.ntt(s1))) + s2) % F.Q)
    return F.pk_encode(rho, t1), (A, key, F.ntt(s1), F.ntt(s2), F.ntt(t0))


def sign(sk, mu, rnd, bound=814):
    A, key, s1, s2, t0 = sk
    seed = H(key, rnd, mu, n=64)
    for attempt in range(bound):
        raw = b"".join(H(seed, (F.L * attempt + r).to_bytes(2, "little"), n=640) for r in range(F.L))
        bits = np.unpackbits(np.frombuffer(raw, np.uint8), bitorder="little").reshape(-1, 20).astype(np.int64)
        y = F.G1 - (bits @ (1 << np.arange(20))).reshape(F.L, 256)
        w = F.intt(F.mat(A, F.ntt(y)))
        ct = F.challenge(mu, F.high_bits(w))
        c = F.ntt(F.sample_in_ball(ct))
        z, r = y + F.centre(F.intt(c * s1 % F.Q)), (w - F.intt(c * s2 % F.Q)) % F.Q
        low = F.centre(r - F.high_bits(r) * 2 * F.G2)
        ct0 = F.centre(F.intt(c * t0 % F.Q))
        h = (F.high_bits(r) != F.high_bits(r + ct0)).astype(int)
        if abs(z).max() < F.G1 - F.BETA and abs(low).max() < F.G2 - F.BETA and abs(ct0).max() < F.G2 and h.sum() <= F.OMEGA:
            return F.sig_encode(ct, z, h)
    return bytes(3309)


def verify(pk, msg, sig):
    try:
        MLDSA65PublicKey.from_public_bytes(pk).verify(sig, msg)
        return True
    except Exception:
        return False


# ---- tokens: Shamir's scheme byte by byte over GF(2^8) ----
EXP, LOG = [1] * 510, [0] * 256
for _i in range(1, 510):
    _x = EXP[_i - 1] ^ EXP[_i - 1] << 1
    EXP[_i] = _x ^ 0x11B if _x & 0x100 else _x
for _i in range(255):
    LOG[EXP[_i]] = _i


def at(points, x):
    """The value at x, which is no node, of the polynomial through the points {node: 32 bytes}."""
    out = [0] * 32
    for i, v in points.items():
        e = sum(LOG[x ^ j] - LOG[i ^ j] for j in points if j != i) % 255
        for n, b in enumerate(v):
            out[n] ^= EXP[LOG[b] + e] if b else 0
    return bytes(out)


def xor(*strings):
    return bytes(np.bitwise_xor.reduce([np.frombuffer(s, np.uint8) for s in strings]))


def stream(kappa, mu):
    return b"".join(H(b"\4", kappa, mu, bytes([t]), n=136) for t in range(25))[:3309]


def window(nodes):
    pi = [prod(a - b for b in nodes if b != a) for a in nodes]
    d = lcm(*pi)
    return d, [d // x for x in pi]


class Key:
    """A dealt key. form is any, named, checked (any, with a check value for each token) or open (no wrap).
    One sharing serves serve values, and low degrees lie under m."""

    def __init__(self, N, f, T, l, form, W, word=256, seed=1, dim=4, noise=2 ** 20, p0=None, serve=1):
        self.N, self.f, self.T, self.l, self.form, self.dim, self.noise = N, f, T, l, form, dim, noise
        self.serve, self.m = serve, f + serve - 1
        self.rng = rng = random.Random(seed)
        self.pk, self.sk = keygen(rng.randbytes(32))
        self.master, self.name = rng.randbytes(32), rng.randbytes(64)
        self.bits = 8 * (3309 + {"any": 32 * (N - T), "checked": 32 * (N - T) + 16 * N, "named": 32, "open": 0}[form])
        self.polys = ceil(self.bits / (l * word))
        self.k = ceil(self.bits / (l * self.polys))
        self.b = self.k + (W * 17 // 16).bit_length()
        tops = [(serve - 1 + j - j % serve, j % serve) for j in range(l)]
        self.gamma = factorial(N - 1) // factorial(N - 1 - f) * sum(comb(f + u, u) * (N // 2) ** (u + j) for u, j in tops)
        self.flood = 2 ** 192 * self.polys * self.gamma * self.k * noise
        self.p0 = p0 or nextprime(2 ** self.k)
        self.P = P = nextprime(2 * self.p0 * W * self.flood * 18)
        self.node = {i: i - 1 - N // 2 for i in range(1, N + 1)}
        self.key = [rng.randrange(P) for _ in range(dim - 1)] + [1]
        self.share = {i: [] for i in self.node}
        for j in range(0, l, serve):
            for i, v in self.deal(self.key, j).items():
                self.share[i].append(v)
        self.token_key = {i: H(self.master, b"\3", self.name, bytes([i])) for i in self.node}
        self.noise_key = {i: rng.randbytes(32) for i in self.node}
        self.scale = [(2 ** (t + 1) * P + self.p0) // (2 * self.p0) for t in range(self.k)]

    def deal(self, top, j):
        low = [[self.rng.randrange(self.P) for _ in top] for _ in range(self.f)]
        return {i: [(x * a ** (self.m + j) + sum(r[d] * a ** m for m, r in enumerate(low))) % self.P for d, x in enumerate(top)]
                for i, a in self.node.items()}

    def mu(self, msg):
        return F.message_rep(self.pk, msg)

    def token(self, i, msg, S=None):
        return H(self.token_key[i], b"\5", self.mu(msg), bytes(S or ()))

    def opened(self, token, i, mu):
        """What a token gives: its part of the key, and its check value."""
        if self.form != "checked":
            return token, b""
        x = H(b"\6", token, mu, bytes([i]), n=48)
        return x[:32], x[32:]

    def circuit(self, msg, S=None):
        """The output of the circuit, computed in the clear."""
        mu = self.mu(msg)
        sig = sign(self.sk, mu, H(self.master, b"\0", mu))
        if self.form == "open":
            return sig
        if self.form == "named":
            kappa = H(self.master, b"\1", mu)
            return xor(sig, stream(kappa, mu)) + xor(kappa, *(self.token(i, msg, S) for i in S))
        parts = {i: self.opened(self.token(i, msg), i, mu) for i in self.node}
        first = {i: parts[i][0] for i in range(1, self.T + 1)}
        rest = b"".join(xor(at(first, i), parts[i][0]) for i in range(self.T + 1, self.N + 1))
        return xor(sig, stream(at(first, 0), mu)) + rest + b"".join(p[1] for p in parts.values())

    def evaluate(self, msg, S=None):
        """A stand-in for the evaluation: vectors that decrypt to the words at their scales, with errors at the bound."""
        out = int.from_bytes(self.circuit(msg, S), "little")
        rng, vectors, clean = random.Random(H(self.name, msg, bytes(S or ()))), [], []
        for n in range(self.polys * self.l):
            word = out >> n * self.k & (1 << self.k) - 1
            x = sum(s for t, s in enumerate(self.scale) if word >> t & 1) % self.P
            a = [rng.randrange(self.P) for _ in range(self.dim - 1)]
            e = rng.choice((-1, 1)) * self.k * self.noise
            vectors.append(a + [(x + e - sum(u * v for u, v in zip(a, self.key))) % self.P])
            clean.append(x)
        return vectors, clean

    def product(self, i, vector, j):
        return sum(u * v for u, v in zip(vector, self.share[i][j // self.serve]))

    def value(self, i, vectors):
        return [sum(self.node[i] ** (j % self.serve) * self.product(i, vectors[n * self.l + j], j) for j in range(self.l)) % self.P
                for n in range(self.polys)]

    def answer(self, i, msg, vectors, S=None, check=True):
        if self.form == "named" and check and not (len(set(S)) == len(S) >= self.T and set(S) <= set(self.node)):
            return None
        rng = random.Random(H(self.noise_key[i], bytes([i, self.l]), self.name, msg, bytes(S or ()), repr(vectors).encode()))
        return [(2 ** (self.b + 1) * ((v + rng.randint(-self.flood, self.flood)) % self.P) + self.P) // (2 * self.P) % 2 ** self.b
                for v in self.value(i, vectors)]

    def lift(self, answer):
        return [(2 * self.P * y + 2 ** self.b) >> self.b + 1 for y in answer]

    def words(self, values):
        """Combine, first part: from n lifted answers {party: values} to the output of the circuit."""
        f, l, p0, P = self.m, self.l, self.p0, self.P
        order = sorted(values)
        a = [self.node[i] for i in order]
        wins = [window(a[r:r + f + 1]) for r in range(l)]
        inverse = [pow(d, -1, p0) for d, _ in wins]
        gaps = {(r, t): pow(a[r + f + t] - a[r], -1, p0) for t in range(1, l) for r in range(l - t)}
        base = [[1]]  # the products of X - a, lowest coefficient first
        for x in a[:-1]:
            base.append([u - x * v for u, v in zip([0] + base[-1], base[-1] + [0])])
        out = 0
        for n in range(self.polys):
            d = [(2 * p0 * (sum(w * values[i][n] for w, i in zip(wins[r][1], order[r:])) % P) + P) // (2 * P) * inverse[r] % p0 for r in range(l)]
            newton = [d[0]]
            for t in range(1, l):
                d = [(d[r + 1] - d[r]) * gaps[r, t] % p0 for r in range(l - t)]
                newton.append(d[0])
            for j in range(l):
                word = sum(newton[t] * base[f + t][f + j] for t in range(j, l)) % p0
                if word >> self.k:
                    return None
                out |= word << (n * l + j) * self.k
        return None if out >> self.bits else out.to_bytes(self.bits // 8, "little")

    def unwrap(self, msg, out, tokens):
        """Combine, second part: from the output and the tokens {party: token} to the signature."""
        if out is None or self.form == "open":
            return out or b""
        x, rest, mu = out[:3309], out[3309:], self.mu(msg)
        if self.form == "named":
            return xor(x, stream(xor(rest, *tokens.values()), mu))
        points, checks = {}, rest[32 * (self.N - self.T):]
        for i, token in tokens.items():
            part, check = self.opened(token, i, mu)
            if check == checks[16 * (i - 1):16 * i][:len(check)] and len(points) < self.T:
                points[i] = part if i <= self.T else xor(part, rest[32 * (i - self.T - 1):32 * (i - self.T)])
        return xor(x, stream(at(points, 0), mu)) if len(points) == self.T else b""

    def simulate(self, C, i, vectors, clean):
        """The value of party i from the shares of C and the words at their scales."""
        P, a = self.P, self.node
        weight = {c: prod(a[i] - a[o] for o in C if o != c) * pow(prod(a[c] - a[o] for o in C if o != c), -1, P) % P for c in C}
        out = []
        for n in range(self.polys):
            total = 0
            for j in range(self.l):
                top, x = self.m + j - j % self.serve, clean[n * self.l + j]
                total += a[i] ** (j % self.serve) * (x * a[i] ** top + sum(weight[c] * (self.product(c, vectors[n * self.l + j], j) - x * a[c] ** top) for c in C))
            out.append(total % P)
        return out
