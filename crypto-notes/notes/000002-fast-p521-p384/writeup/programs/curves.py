"""P-384 and P-521 for the programs of this note: the affine model of code/small/testdata/model.py
(add, mul, muladd, encodings, ECDH, ECDSA over Python integers), with a few more names and operations.
A point is a pair (x, y) or None, the point at infinity.  Nothing here is constant time.

    sys.path.insert(0, NOTE + "/writeup/programs"); from curves import P384, P521, CURVES
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + "/../../code/small/testdata")
import model
from model import b2i


class Curve(model.Curve):
    def __init__(self, c):
        super().__init__(c.name, c.p, c.b, c.n, *c.G)
        self.a, self.bits, (self.gx, self.gy) = c.p - 3, c.p.bit_length(), c.G

    def neg(self, P):
        return P and (P[0], -P[1] % self.p)

    def multiple(self, k, P=None):
        """[k]P, by default of G; k is any integer, and a fraction a/b is a * pow(b, -1, n)."""
        return self.mul(k, P or self.G)

    def compress(self, P):
        return bytes([2 + (P[1] & 1)]) + self.i2b(P[0])


P384, P521 = Curve(model.P384), Curve(model.P521)
CURVES = {c.name: c for c in (P384, P521)}

if __name__ == "__main__":
    for c in CURVES.values():
        assert c.on_curve(*c.G) and c.add(c.multiple(-1), c.G) is None and c.neg(c.G) == c.multiple(c.n - 1)
        assert c.add(c.multiple(5), c.multiple(-3)) == c.add(c.G, c.G)
        assert c.decompress(c.compress(c.G)) == c.G
    print("ok")
