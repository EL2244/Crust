"""Hiding of the wallet proof and the block proof (Appendix B): the bounds, and the tests on challenges."""
import random
from math import comb, log2

# Bounds
q = 2.0**128
span = 2.0**-95.9                 # Lemma 3(c) of the page on masked proofs
wallet = (1 + 3 + 1) * 2.0**-64 + 2.0**-79 + span + (2**9 + 1) / q
print(f"Theorem B5(b), challenges of the wallet proof not good: 2^{log2(wallet):.2f}")
block = 14 * 29.01 * 2.0**-96 + 3 * span + (144 + 227) / q + comb(7, 5) * 2.0**-320 + 2.0**-256
print(f"Theorem B13(c), a test of the block proof fails: {block * 2.0**96:.1f} * 2^-96 = 2^{log2(block):.2f}")
n = 2**21
print(f"Theorem B14, one attempt: 2^{(1 + log2(n + 1) - 384) / 2:.2f}, salts {80 * n / 1e6:.0f} MB")
N_b = 50 * 365.25 * 86400 / 75    # one attempt for each block in fifty years
print(f"at 2^{log2(N_b):.1f} attempts the first term is 2^{(log2(2 * N_b * (n + 1)) - 384) / 2:.1f}")
for tries in (2, 3, 4, 5):        # 140 lower steps; one attempt stops with 2^-44.6 (steps/refusals.out)
    e2 = 140 * 2.0 ** (-44.6 * tries)
    print(f"  {tries} attempts for each lower step: e_2 = 2^{log2(e2):.1f}, second term 2^{log2(2 * N_b * e2):.1f}")
for name, u in (("2^40 wallet proofs, one hidden word each", 2.0**40), ("those block proofs, three each", 3 * N_b)):
    print(f"seeded, {name}: 2^{log2(4 * 2.0**64 * u**0.5) - 128:.1f} at T = 2^64, "
          f"2^{log2(2 * 2.0**128 * u) - 256:.1f} at C = 2^128")
print(f"Theorem B6 at 2^40 attempts: 2^{(log2(2 * 2.0**40 * 26 * 2**11) - 384) / 2:.1f}")


class Field:
    """GF(2^m) on integers."""

    def __init__(self, m, poly):
        self.m, self.poly = m, poly

    def mul(self, a, b):
        r = 0
        while b:
            low = b & -b
            r ^= a * low
            b ^= low
        while r >> self.m:
            high = r >> self.m
            r &= (1 << self.m) - 1
            for i in range(self.poly.bit_length()):
                if self.poly >> i & 1:
                    r ^= high << i
        return r

    def frob(self, a, j):
        for _ in range(j):
            a = self.mul(a, a)
        return a

    def inv(self, a):
        r, e = 1, 2**self.m - 2
        while e:
            if e & 1:
                r = self.mul(r, a)
            a, e = self.mul(a, a), e >> 1
        return r

    def eq(self, r):
        out = [1]
        for j, x in enumerate(r):
            hi = [self.mul(v, x) for v in out]
            out = [v ^ h for v, h in zip(out, hi)] + hi
        return out

    def lagrange(self, points, x):
        out = []
        for d in points:
            num = den = 1
            for e in points:
                if e != d:
                    num, den = self.mul(num, x ^ e), self.mul(den, d ^ e)
            out.append(self.mul(num, self.inv(den)))
        return out

    def cantor(self, count):
        """b_0 = 1 and b_i^2 + b_i = b_(i-1)."""
        rows = {}
        for i in range(self.m):
            v, t = self.mul(1 << i, 1 << i) ^ (1 << i), 1 << i
            while v and v.bit_length() in rows:
                w, s = rows[v.bit_length()]
                v, t = v ^ w, t ^ s
            if v:
                rows[v.bit_length()] = (v, t)
        basis = [1]
        while len(basis) < count:
            v, t = basis[-1], 0
            while v:
                w, s = rows[v.bit_length()]
                v, t = v ^ w, t ^ s
            basis.append(t)
        return basis

    def rank(self, rows):
        rows, r = [list(x) for x in rows], 0
        for c in range(len(rows[0])):
            p = next((i for i in range(r, len(rows)) if rows[i][c]), None)
            if p is None:
                continue
            rows[r], rows[p] = rows[p], rows[r]
            v = self.inv(rows[r][c])
            for i in range(r + 1, len(rows)):
                if rows[i][c]:
                    f = self.mul(v, rows[i][c])
                    rows[i] = [a ^ self.mul(f, b) if b else a for a, b in zip(rows[i], rows[r])]
            r += 1
            if r == len(rows):
                break
        return r


def bit_rank(words, full):
    """Rank over GF(2), stopping at full."""
    basis = {}
    for v in words:
        while v and v.bit_length() in basis:
            v ^= basis[v.bit_length()]
        if v:
            basis[v.bit_length()] = v
            if len(basis) == full:
                break
    return len(basis)


# The count for (R2) in Theorem B5(b), in a field of degree 8 over F = GF(4)
S = Field(16, 0b101101)
b = S.cantor(9)
sub = lambda x, bits: S.frob(x, bits) == x
points, rng = [0, b[0], b[1], b[0] ^ b[1]], random.Random(1)
worst = 0
for _ in range(3):
    y = next(y for y in iter(lambda: rng.getrandbits(16), None) if not sub(y, 8))
    u = [S.mul(a, f) for a in S.lagrange(points, y) for f in (1, b[1])]
    bad = 0
    for x in range(2**16):
        x2 = S.mul(x, x)
        powers = (1, x, x2, S.mul(x2, x))
        bad += bit_rank((S.mul(a, p) for p in powers for a in u), 16) < 16
    worst = max(worst, bad)
print(f"small field: at most {worst} of 65,536 challenges fail (R2); there are 4^3 = 64 fractions a/b")

# The tests at full size, on uniform challenges
K = Field(128, 0x87)
b = K.cantor(32)
rng = random.Random(2)
draw = lambda count: [rng.getrandbits(128) for _ in range(count)]


def omega(x):
    v = 0
    for j in range(x.bit_length()):
        if x >> j & 1:
            v ^= b[j]
    return v


points = [omega(d) for d in range(4)]
for trial in range(3):
    x, y, z = draw(3)
    r1 = bit_rank((K.mul(a, e) for a in K.lagrange(points, x) for e in K.eq(draw(6))), 128)
    pairs = [K.mul(a, c) for a in K.lagrange(points, y) for c in K.lagrange(points, z)]
    r2 = bit_rank((K.mul(a, b[j]) for a in pairs for j in range(16)), 128)
    print(f"wallet proof: (R1) rank {r1} of 128, (R2) rank {r2} of 128")

for trial in range(2):
    rows, places, folds, sigma, xi0 = draw(7), draw(6), draw(7), draw(32), draw(1)[0]
    er, ec, zeta = K.eq(rows), K.eq(places), K.eq(folds)
    scale = []
    for j in range(32):
        v = K.mul(sigma[j], K.frob(xi0, j))
        for r, f in zip(rows, folds):
            v = K.mul(v, 1 ^ f ^ K.frob(r, j))
        scale.append(v)
    alpha = []
    for e in ec:
        v = 0
        for j in range(32):
            v, e = v ^ K.mul(scale[j], e), K.mul(e, e)
        alpha.append(v)
    order = sorted(((i, c) for i in range(128) for c in range(64)), key=lambda t: rng.random())
    t2 = bit_rank((K.mul(xi0, K.mul(er[i], ec[c])) << 128 | K.mul(alpha[c], zeta[i]) for i, c in order), 256)
    t3 = bit_rank((K.mul(a, b[j]) for a in zeta for j in range(32)), 128)
    # (T4): the 24 opened points and the four conjugates of the 14 pins, on 80 of the 1,024 low places
    cols, matrix = rng.sample(range(1024), 80), []
    for stratum in range(24):
        x = rng.randrange(2**21)
        w = [omega(x >> j) for j in range(10)]
        row = []
        for c in cols:
            v = 1
            for j in range(10):
                if c >> j & 1:
                    v = K.mul(v, w[j])
            row.append(v)
        matrix.append(row)
    for pin in range(14):
        eta = draw(8) + [omega(pin), omega(pin >> 1)]
        later = K.mul(*(1 ^ v for v in draw(2)))
        for conjugate in range(4):
            lo, hi = K.eq(eta[:5]), K.eq(eta[5:])
            matrix.append([K.mul(later, K.mul(lo[c & 31], hi[c >> 5])) for c in cols])
            eta, later = [K.frob(v, 32) for v in eta], K.frob(later, 32)
    print(f"block proof: (T2) rank {t2} of 256, (T3) rank {t3} of 128, (T4) rank {K.rank(matrix)} of 80")
