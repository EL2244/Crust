"""The hash-chain commitment to a line: Gen, Open and Ver, with tests.

F = GF(2^8), and K = F[X]/f. Polynomials over F are numpy arrays of bytes, lowest
coefficient first. Every hash is SHAKE256 on a tagged input.
"""

import hashlib
import random
from functools import lru_cache
from math import comb

import numpy as np

# GF(2^8) with modulus x^8 + x^4 + x^3 + x + 1, as a multiplication table.
EXP, LOG = [0] * 510, [0] * 256
x = 1
for i in range(255):
    EXP[i] = EXP[i + 255] = x
    LOG[x] = i
    x ^= (x << 1) ^ (0x11B if x & 0x80 else 0)
MUL = np.array([[EXP[LOG[a] + LOG[b]] if a and b else 0 for b in range(256)] for a in range(256)], dtype=np.uint8)


def inv(a):
    return EXP[255 - LOG[a]]


def pad(p, n):
    out = np.zeros(n, dtype=np.uint8)
    out[: len(p)] = p[:n]
    assert not p[n:].any()
    return out


def add(p, r):
    n = max(len(p), len(r))
    return pad(p, n) ^ pad(r, n)


def mul(p, r):
    if len(p) > len(r):
        p, r = r, p
    out = np.zeros(len(p) + len(r) - 1, dtype=np.uint8)
    for i, c in enumerate(p):
        out[i : i + len(r)] ^= MUL[c][r]
    return out


def mod(p, m):
    """The remainder of p modulo a monic m, with len(m) - 1 coefficients."""
    d, p = len(m) - 1, p.copy()
    for i in range(len(p) - 1, d - 1, -1):
        p[i - d : i + 1] ^= MUL[p[i]][m]
    return pad(p, max(d, len(p)))[:d]


def taylor(p, e, j):
    """The first j coefficients of p in powers of X - e."""
    acc = np.zeros(j + 1, dtype=np.uint8)
    for c in p[::-1]:  # Horner's rule in Y = X - e, modulo Y^j
        acc[1:] = acc[:-1] ^ MUL[e][acc[1:]]
        acc[1] ^= c
        acc[0] = 0
    return acc[1:]


def series_div(a, b):
    """a / b as power series, to the length of a, for b(0) nonzero."""
    a, out, u = a.copy(), np.zeros(len(a), dtype=np.uint8), inv(int(b[0]))
    for i in range(len(a)):
        out[i] = MUL[a[i]][u]
        a[i:] ^= MUL[out[i]][b[: len(a) - i]]
    return out


def field_inv(a, f):
    """The inverse of a in K, as a^(|K| - 2)."""
    out, e = pad(np.array([1], dtype=np.uint8), len(f) - 1), 256 ** (len(f) - 1) - 2
    while e:
        if e & 1:
            out = mod(mul(out, a), f)
        a, e = mod(mul(a, a), f), e >> 1
    return out


def interpolate(symbols, f=None, residue=None):
    """The polynomial of least degree with the given symbols [(e, coefficients)] and,
    if f is given, the given residue modulo f. Returns it with the product of the moduli."""
    r, pi = np.zeros(1, dtype=np.uint8), np.ones(1, dtype=np.uint8)
    for e, want in symbols:
        j = len(want)
        if j == 0:
            continue
        fix = series_div(want ^ taylor(r, e, j), taylor(pi, e, j))
        r = add(r, mul(pi, taylor(fix, e, j)))  # in characteristic 2 the shift is an involution
        for _ in range(j):
            pi = mul(np.array([e, 1], dtype=np.uint8), pi)
    if f is not None:
        fix = mod(mul(residue ^ mod(r, f), field_inv(mod(pi, f), f)), f)
        r, pi = add(r, mul(pi, fix)), mul(pi, f)
    return pad(r, len(pi) - 1), pi


def with_top(top, symbols, f=None, residue=None):
    """As interpolate, with len(top) further coefficients, which are given."""
    n = sum(len(s) for _, s in symbols) + (len(f) - 1 if f is not None else 0)
    high = np.concatenate([np.zeros(n, dtype=np.uint8), top])
    rest = [(e, s ^ taylor(high, e, len(s))) for e, s in symbols]
    low, _ = interpolate(rest, f, None if f is None else residue ^ mod(high, f))
    return add(high, low)


def irreducible(g):
    """The first monic irreducible X^g + X^3 + bX + c over F (X^2 + bX + c for g = 2)."""
    X = pad(np.array([0, 1], dtype=np.uint8), g)
    for b in range(1, 256):
        for c in range(1, 256):
            f = np.zeros(g + 1, dtype=np.uint8)
            f[[0, 1, g]] = c, b, 1
            if g > 3:
                f[3] = 1
            t, powers = X, []
            for _ in range(g):
                for _ in range(8):
                    t = mod(mul(t, t), f)
                powers.append(t)
            # For g a power of 2: X^(q^g) = X, and X^(q^(g/2)) - X is a unit.
            if (powers[-1] == X).all():
                d = powers[g // 2 - 1] ^ X
                if (mod(mul(d, field_inv(d, f)), f) == pad(np.array([1], dtype=np.uint8), g)).all():
                    return f


@lru_cache(None)
def heights(v, w, total):
    """The number of ways to give v chains heights in 0..w with this sum."""
    if total < 0 or total > v * w:
        return 0
    return (
        sum(
            (-1) ** k * comb(v, k) * comb(total - k * (w + 1) + v - 1, v - 1)
            for k in range(min(v, total // (w + 1)) + 1)
        )
        if v
        else 1
    )


def unrank(index, v, w, total):
    out = []
    for left in range(v - 1, -1, -1):
        j = 0
        while index >= heights(left, w, total - j):
            index -= heights(left, w, total - j)
            j += 1
        out.append(j)
        total -= j
    return out


class Scheme:
    def __init__(self, node, g, v1, w1, v2, w2, E):
        self.node, self.g, self.sigma = node, g, 2 * g - 1
        self.v1, self.w1, self.v2, self.w2, self.E = v1, w1, v2, w2, E
        self.n, self.f = v1 * w1, irreducible(g)
        self.count2 = heights(v2, w2, E)
        self.omega = heights(v1, w1, self.n - E) * self.count2
        self.jbytes = ((self.omega - 1).bit_length() + 7) // 8
        self.length = [w1] * v1 + [w2] * v2  # chain c belongs to the point c of F
        self.params = repr((node, g, v1, w1, v2, w2, E)).encode()

    def hash(self, role, size, *parts):
        h = hashlib.shake_256()
        for p in (role.encode(), self.params) + parts:
            p = bytes(p)
            h.update(len(p).to_bytes(4, "little") + p)
        return h.digest(size)

    def step(self, kappa, c, i, z, symbols=None):
        """One step down chain c: the next node, and the symbols of P and M."""
        where = bytes([c, i])
        if c < self.v1:
            out = self.hash("H", self.node + 2, kappa, where, z)
            return out[:-2], out[-2:]
        return self.hash("H", self.node, kappa, where, z, symbols), symbols

    def walk(self, kappa, c, j, z, explicit=None):
        """Walk from height j to 0. Returns the nodes and the symbols, lowest first."""
        nodes, symbols = [z], []
        for i in range(j, 0, -1):
            z, s = self.step(kappa, c, i, z, None if explicit is None else explicit[i - 1])
            nodes.append(z)
            symbols.append(s)
        return nodes[::-1], np.frombuffer(b"".join(symbols[::-1]), dtype=np.uint8).reshape(j, 2)

    def gen(self, a, rho):
        kappa = self.hash("H0", 32, rho, a)
        chains = self.v1 + self.v2
        seed = self.hash("H1", chains * self.node + self.sigma, rho, a)
        tops = [seed[c * self.node : (c + 1) * self.node] for c in range(chains)]
        walks = [self.walk(kappa, c, self.w1, tops[c]) for c in range(self.v1)]
        P, _ = interpolate([(c, s[:, 0]) for c, (_, s) in enumerate(walks)], self.f, a)
        M = with_top(
            np.frombuffer(seed[chains * self.node :], dtype=np.uint8), [(c, s[:, 1]) for c, (_, s) in enumerate(walks)]
        )
        for c in range(self.v1, chains):
            pairs = np.stack([taylor(P, c, self.w2), taylor(M, c, self.w2)], axis=1)
            walks.append(self.walk(kappa, c, self.w2, tops[c], [bytes(p) for p in pairs]))
        theta = self.hash("H2", self.node, kappa, *(nodes[0] for nodes, _ in walks))
        return (kappa, theta), dict(P=P, M=M, u=mod(M, self.f), walks=walks, kappa=kappa)

    def index(self, kappa, delta, m, Q):
        return int.from_bytes(self.hash("H'", 32, kappa, delta, m, Q), "little") % self.omega

    def heights_of(self, index):
        hi, lo = divmod(index, self.count2)
        return unrank(hi, self.v1, self.w1, self.n - self.E) + unrank(lo, self.v2, self.w2, self.E)

    def open(self, secret, delta, m, error=None):
        """The value and the opening. A cheater adds the polynomial error to Q."""
        Q = pad(add(secret["M"], mul(delta, secret["P"])), self.n + self.sigma)
        if error is not None:
            Q = add(Q, error)
        index = self.index(secret["kappa"], delta, m, Q)
        J = self.heights_of(index)
        out = index.to_bytes(self.jbytes, "little")
        out += b"".join(nodes[j] for j, (nodes, _) in zip(J, secret["walks"]))
        out += b"".join(bytes(s[:j]) for j, (_, s) in list(zip(J, secret["walks"]))[self.v1 :])
        return mod(Q, self.f), out + bytes(Q[self.n + self.g :])

    def size(self):
        return self.jbytes + len(self.length) * self.node + 2 * self.E + self.sigma - self.g

    def verify(self, commitment, delta, m, y, opening):
        kappa, theta = commitment
        index = int.from_bytes(opening[: self.jbytes], "little")
        if len(opening) != self.size() or index >= self.omega:
            return False
        J, at = self.heights_of(index), self.jbytes
        sent = at + len(J) * self.node
        bottoms, residues = [], []
        for c, j in enumerate(J):
            explicit = None
            if c >= self.v1:
                explicit = [opening[sent + 2 * i : sent + 2 * i + 2] for i in range(j)]
                sent += 2 * j
            nodes, s = self.walk(kappa, c, j, opening[at : at + self.node], explicit)
            at += self.node
            bottoms.append(nodes[0])
            if j:
                residues.append((c, s[:, 1] ^ mul(taylor(delta, c, j), s[:, 0])[:j]))
        if self.hash("H2", self.node, kappa, *bottoms) != theta:
            return False
        Q = with_top(np.frombuffer(opening[sent:], dtype=np.uint8), residues, self.f, y)
        return self.index(kappa, delta, m, Q) == index


def element(rng, g):
    return np.frombuffer(rng.randbytes(g), dtype=np.uint8)


def test_set(rng, node, *shape):
    s = Scheme(node, 16, *shape)
    a, delta, m = element(rng, 16), element(rng, 16), b"message"
    com, secret = s.gen(a, rng.randbytes(32))
    y, opening = s.open(secret, delta, m)
    print(f"{node}-byte nodes {shape}: opening of {len(opening)} bytes")
    print("  value is u + delta a:", bool((y == secret["u"] ^ mod(mul(delta, a), s.f)).all()))
    print("  honest opening accepted:", s.verify(com, delta, m, y, opening))
    one = pad(np.array([1], dtype=np.uint8), 16)
    wrong = [
        s.verify(com, delta, m, y ^ one, opening),
        s.verify(com, delta ^ one, m, y, opening),
        s.verify(com, delta, b"other", y, opening),
        s.verify(com, delta, m, y, opening[:-1]),
    ]
    print("  wrong value, point, message, length accepted:", sum(wrong), "of 4")
    ends = np.cumsum([0, s.jbytes, len(s.length) * node, 2 * s.E, s.sigma - s.g])
    flips = 0
    for lo, hi in zip(ends, ends[1:]):  # five flipped bits in each part
        for _ in range(5):
            bad = bytearray(opening)
            bad[rng.randrange(lo, hi)] ^= 1 << rng.randrange(8)
            flips += s.verify(com, delta, m, y, bytes(bad))
    print("  flipped bits accepted:", flips, "of 20")
    other = element(rng, 16)
    y2, _ = s.open(secret, other, m)
    slope = mod(mul(y ^ y2, field_inv(delta ^ other, s.f)), s.f)
    print("  a second opening reveals the slope:", bool((slope == a).all()))


def test_cheater(rng, trials=20000):
    """On a toy set, lie with the error of Theorem 1's count and measure the rate."""
    s = Scheme(16, 2, 3, 4, 3, 4, 6)
    best = max(((comb(x + s.v1 - 1, x) * comb(s.sigma - 1 - x + s.v2 - 1, s.v2 - 1), x) for x in range(s.sigma)))
    # The error vanishes to orders that exceed n - E and E by x and sigma - 1 - x in all.
    orders = [2, 2, 2 + best[1]] + [2, 2, 2 + s.sigma - 1 - best[1]]
    W = np.ones(1, dtype=np.uint8)
    for c, j in enumerate(orders):
        for _ in range(j):
            W = mul(np.array([c, 1], dtype=np.uint8), W)
    a, delta = element(rng, 2), element(rng, 2)
    com, secret = s.gen(a, rng.randbytes(32))
    true = secret["u"] ^ mod(mul(delta, a), s.f)
    Q = add(pad(add(secret["M"], mul(delta, secret["P"])), s.n + s.sigma), W)
    suits = lambda i: all(j <= o for j, o in zip(s.heights_of(i), orders))
    wins, accepted = 0, [0, 0, 0]
    for i in range(trials):
        m = i.to_bytes(4, "little")
        win = suits(s.index(com[0], delta, m, Q))
        wins += win
        if i < 1000:
            y, opening = s.open(secret, delta, m, W)
            assert not (y == true).all()
            accepted[win] += s.verify(com, delta, m, y, opening)
            accepted[2] += win
    print(f"toy set (g, v1, w1, v2, w2, E) = (2, 3, 4, 3, 4, 6): |Omega| = {s.omega}")
    print(f"  Theorem 1 allows {best[0]} vectors of heights;" f" this lie suits {sum(map(suits, range(s.omega)))}")
    print(
        f"  the hash suits the lie in {wins} of {trials} tries; the bound on the mean is {trials * best[0] / s.omega:.0f}"
    )
    # Otherwise Ver rebuilds another polynomial, whose hash is a second try at these heights.
    print(
        f"  of the first 1000, Ver accepts {accepted[1]} of the {accepted[2]} that suit"
        f" and {accepted[0]} others (1 in {s.omega} expected)"
    )


if __name__ == "__main__":
    rng = random.Random(1)
    test_set(rng, 16, 22, 34, 23, 34, 194)
    test_set(rng, 32, 20, 39, 21, 36, 243)
    test_cheater(rng)
