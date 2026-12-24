#!/usr/bin/env python3
"""model.py FILE...: computes the last field of each line of vectors anew and compares.

A small model of P-384 and P-521: affine points over Python integers.
It is written to be read, not to be fast, and it is NOT constant time.
A point is a pair (x, y) or None, the point at infinity.
"""
import multiprocessing
import sys


class Curve:
    """y^2 = x^3 - 3x + b over the field of p elements; G has prime order n, the cofactor is 1."""

    def __init__(self, name, p, b, n, gx, gy):
        self.name, self.p, self.b, self.n, self.G = name, p, b, n, (gx, gy)
        self.size = (p.bit_length() + 7) // 8  # bytes of a field element and of a scalar

    # ---- the group

    def rhs(self, x):
        return (x * x * x - 3 * x + self.b) % self.p

    def on_curve(self, x, y):
        return 0 <= x < self.p and 0 <= y < self.p and y * y % self.p == self.rhs(x)

    def add(self, P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        p, (x1, y1), (x2, y2) = self.p, P, Q
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            slope = (3 * x1 * x1 - 3) * pow(2 * y1, -1, p)
        else:
            slope = (y2 - y1) * pow(x2 - x1, -1, p)
        x3 = (slope * slope - x1 - x2) % p
        return x3, (slope * (x1 - x3) - y1) % p

    def mul(self, k, P):
        R = None
        for bit in bin(k % self.n)[2:]:
            R = self.add(R, R)
            if bit == "1":
                R = self.add(R, P)
        return R

    def muladd(self, a, b, P):
        """[a]G + [b]P"""
        return self.add(self.mul(a, self.G), self.mul(b, P))

    # ---- encodings (SEC 1, section 2.3); decoders give None where they refuse

    def i2b(self, v):
        return v.to_bytes(self.size, "big")

    def xy(self, P):
        return self.i2b(P[0]) + self.i2b(P[1])

    def from_xy(self, data):
        if len(data) != 2 * self.size:
            return None
        x, y = b2i(data[: self.size]), b2i(data[self.size :])
        return (x, y) if self.on_curve(x, y) else None

    def sqrt(self, a):
        """A square root of a or None; p is 3 mod 4 for both curves."""
        r = pow(a, (self.p + 1) // 4, self.p)
        return r if r * r % self.p == a % self.p else None

    def lift(self, x, odd):
        y = self.sqrt(self.rhs(x)) if 0 <= x < self.p else None
        if y is None:
            return None
        return x, (y if y & 1 == odd else -y % self.p)

    def decompress(self, data):
        if len(data) != 1 + self.size or data[0] not in (2, 3):
            return None
        return self.lift(b2i(data[1:]), data[0] & 1)

    def decode(self, data):
        """A finite point from its compressed or uncompressed form."""
        if data[:1] == b"\x04":
            return self.from_xy(data[1:])
        return self.decompress(data)

    # ---- ECDH (SEC 1, 3.3.1) and ECDSA (FIPS 186-5, section 6.4)

    def ecdh(self, d, P):
        R = self.mul(d, P)
        return None if R is None else R[0]

    def bits2int(self, digest):
        extra = 8 * len(digest) - self.n.bit_length()
        return b2i(digest) >> max(extra, 0)

    def ecdsa_sign(self, d, k, digest):
        """(r, s), or None where d or k is not in [1, n-1] or r or s comes out 0."""
        n = self.n
        if not (0 < d < n and 0 < k < n):
            return None
        r = self.mul(k, self.G)[0] % n
        s = pow(k, -1, n) * (self.bits2int(digest) + r * d) % n
        return (r, s) if r and s else None

    def ecdsa_verify(self, Q, digest, r, s):
        n = self.n
        if Q is None or not (0 < r < n and 0 < s < n):
            return False
        w = pow(s, -1, n)
        R = self.muladd(self.bits2int(digest) * w, r * w, Q)
        return R is not None and R[0] % n == r


def b2i(data):
    return int.from_bytes(data, "big")


P384 = Curve(
    "p384",
    2**384 - 2**128 - 2**96 + 2**32 - 1,
    0xB3312FA7E23EE7E4988E056BE3F82D19181D9C6EFE8141120314088F5013875AC656398D8A2ED19D2A85C8EDD3EC2AEF,
    0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFC7634D81F4372DDF581A0DB248B0A77AECEC196ACCC52973,
    0xAA87CA22BE8B05378EB1C71EF320AD746E1D3B628BA79B9859F741E082542A385502F25DBF55296C3A545E3872760AB7,
    0x3617DE4A96262C6F5D9E98BF9292DC29F8F41DBD289A147CE9DA3113B5F0B8C00A60B1CE1D7E819D7A431D7C90EA0E5F,
)
P521 = Curve(
    "p521",
    2**521 - 1,
    0x51953EB9618E1C9A1F929A21A0B68540EEA2DA725B99B315F3B8B489918EF109E156193951EC7E937B1652C0BD3BB1BF073573DF883D2C34F1EF451FD46B503F00,
    0x1FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFA51868783BF2F966B7FCC0148F709A5D03BB5C9B8899C47AEBB6FB71E91386409,
    0xC6858E06B70404E9CD9E3ECB662395B4429C648139053FB521F828AF606B4D3DBAA14B5E77EFE75928FE1DC127A2FFA8DE3348B3C1856A429BF97E7E31C2E5BD66,
    0x11839296A789A3BC0045C8A5FB42C7D1BD998F54449579B446817AFBD17273E662C97EE72995EF42640C550B9013FAD0761353C7086A272C24088BE94769FD16650,
)
CURVES = {c.name: c for c in (P384, P521)}


def answer(op, curve, *fields):
    c, f = CURVES[curve], [b"" if x == "-" else bytes.fromhex(x) for x in fields]
    point = lambda P: "inf" if P is None else c.xy(P).hex()
    if op == "base":
        return point(c.mul(b2i(f[0]), c.G))
    if op == "mul":
        P = c.from_xy(f[1])
        return "reject" if P is None else point(c.mul(b2i(f[0]), P))
    if op == "ecdh":
        P = c.decode(f[1])
        x = P and c.ecdh(b2i(f[0]), P)
        return "reject" if P is None else "inf" if x is None else c.i2b(x).hex()
    if op == "check":
        return "ok" if c.from_xy(f[0]) else "reject"
    if op == "sign":
        d, k = b2i(f[0]), b2i(f[1])
        rs = c.ecdsa_sign(d, k, f[2])
        if rs is None:
            return "inf" if 0 < d < c.n and 0 < k < c.n else "reject"
        return (c.i2b(rs[0]) + c.i2b(rs[1])).hex()
    ok = c.ecdsa_verify(c.from_xy(f[0]), f[1], b2i(f[2][: c.size]), b2i(f[2][c.size :]))
    return "ok" if ok else "reject"


def wrong(words):
    return answer(*words[:-1]) != words[-1]


if __name__ == "__main__":
    lines = [w for name in sys.argv[1:] for line in open(name) if len(w := line.split()) > 3 and w[0] != "#"]
    bad = sum(multiprocessing.Pool().map(wrong, lines))
    print(len(lines), "lines,", bad, "differ")
    sys.exit(bad != 0 or not lines)
