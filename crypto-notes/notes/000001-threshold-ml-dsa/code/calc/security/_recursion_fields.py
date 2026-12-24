"""Binary fields of the aggregate's two proof systems, for the recursion-*.py models. Standard Python 3.
K = GF(2)[X]/(X^64+X^4+X^3+X+1).  E2 = K[U]/(U^2+XU+1).  E4 = K[Y]/(Y^4+Y^3+(X+1)Y+1).
An element is one integer, with limb i in bits 64 i to 64 i + 63.  Self-test: python3 _recursion_fields.py"""
M64 = (1 << 64) - 1
_PAR = bytes(48 + (i & 1) for i in range(256))
def _spread(a):
    s = format(a, 'b').encode()
    return int.from_bytes(s, 'big') & int.from_bytes(b'\1' * len(s), 'big')
def clmul(a, b):
    """Carry-less product. At most 255 partial products may meet in one bit."""
    if a == 0 or b == 0: return 0
    p = _spread(a) * _spread(b)
    return int(p.to_bytes((p.bit_length() + 7) // 8, 'big').translate(_PAR), 2)
def kred(x):
    for _ in range(2):
        h = x >> 64
        x = (x & M64) ^ h ^ (h << 1) ^ (h << 3) ^ (h << 4)
    return x
def kmul(a, b): return kred(clmul(a, b))
def kx(a): return kred(a << 1)
def mul2(a, b):
    p = clmul((a & M64) | (a >> 64) << 128, (b & M64) | (b >> 64) << 128)
    m = (1 << 128) - 1
    c0, c1, c2 = kred(p & m), kred(p >> 128 & m), kred(p >> 256)
    return (c0 ^ c2) | (c1 ^ kx(c2)) << 64
def _wide4(a): return (a & M64) | (a >> 64 & M64) << 128 | (a >> 128 & M64) << 256 | (a >> 192) << 384
def mul4(a, b):
    # the top bit of b is taken apart, so that no bit of the product sums 256 terms
    wa = _wide4(a); p = clmul(wa, _wide4(b & ~(1 << 255)))
    if b >> 255: p ^= wa << 447
    m = (1 << 128) - 1
    c = [kred(p >> 128 * i & m) for i in range(7)]
    for i in (6, 5, 4):
        c[i - 1] ^= c[i]; c[i - 3] ^= kx(c[i]) ^ c[i]; c[i - 4] ^= c[i]
    return c[0] | c[1] << 64 | c[2] << 128 | c[3] << 192
def power(mul, a, e):
    r = 1
    while e:
        if e & 1: r = mul(r, a)
        a = mul(a, a); e >>= 1
    return r
def inv2(a): return power(mul2, a, (1 << 128) - 2)
def inv4(a): return power(mul4, a, (1 << 256) - 2)
CB = [0] * 64
CB[63] = 0x9dc338f8399031b4
for _i in range(63, 0, -1): CB[_i - 1] = kmul(CB[_i], CB[_i]) ^ CB[_i]
def cm(x):
    r, i = 0, 0
    while x:
        if x & 1: r ^= CB[i]
        x >>= 1; i += 1
    return r
def eq_table(mul, p):
    t = [1]
    for z in p:
        hi = [mul(v, z) for v in t]
        t = [v ^ h for v, h in zip(t, hi)] + hi
    return t
class Span:
    """A span over GF(2), with the combination that gives each member."""
    def __init__(self): self.piv = {}
    def add(self, v, tag):
        while v:
            b = v.bit_length()
            if b not in self.piv: self.piv[b] = (v, tag); return True
            v ^= self.piv[b][0]; tag ^= self.piv[b][1]
        return False
    def solve(self, v):
        tag = 0
        while v:
            b = v.bit_length()
            if b not in self.piv: return None
            tag ^= self.piv[b][1]; v ^= self.piv[b][0]
        return tag
    def rank(self): return len(self.piv)
if __name__ == '__main__':
    import random
    r = random.Random(1)
    assert CB[0] == 1 and CB[1] == 0x19c9369f278adc02 and CB[8] == 0x4087b8cbb37a32ec
    for mul, n in ((mul2, 128), (mul4, 256)):
        a, b, c = (r.getrandbits(n) for _ in range(3))
        assert mul(a, mul(b, c)) == mul(mul(a, b), c) and mul(a, b ^ c) == mul(a, b) ^ mul(a, c)
        assert power(mul, a, (1 << n) - 1) == 1 and power(mul, a, (1 << n // 2) - 1) != 1
        full = (1 << n) - 1; assert mul(full, power(mul, full, (1 << n) - 2)) == 1
    print('fields pass; control: a^(2^128-1) = 1 in E4 is', power(mul4, r.getrandbits(256), (1 << 128) - 1) == 1, '(must be False)')
