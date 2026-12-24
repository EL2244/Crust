"""Fields, sharings and covers for the toy of proofs/seed-engine-packed.md. E = GF(32), K = GF(2^320), and L = K tensor E as five elements of K."""
import hashlib
import random
from itertools import combinations

POLY = (1 << 320) | 0b11011
MASK = (1 << 320) - 1
EM = [[0] * 32 for _ in range(32)]
for _a in range(32):
    for _b in range(32):
        _p = 0
        for _i in range(5):
            _p ^= (_a << _i) * (_b >> _i & 1)
        for _i in (8, 7, 6, 5):
            _p ^= (0b100101 << _i - 5) * (_p >> _i & 1)
        EM[_a][_b] = _p
EI = [0] + [next(b for b in range(32) if EM[a][b] == 1) for a in range(1, 32)]


def eprod(xs):
    o = 1
    for x in xs:
        o = EM[o][x]
    return o


def xor(xs):
    o = 0
    for x in xs:
        o ^= x
    return o


_ONES, _HALF = int.from_bytes(b"\1" * 160, "big"), (1 << 160) - 1
_LOW = bytes(48 + (i & 1) for i in range(256))
_wide = lambda a: int.from_bytes(format(a, "b").encode(), "big") & _ONES
_raw = lambda a, b: int((_wide(a) * _wide(b)).to_bytes(320, "big").translate(_LOW), 2)


def kmul(a, b):
    """Products with no carries are read from integer products on digits of 8 bits, on halves of 160 bits."""
    a0, a1, b0, b1 = a & _HALF, a >> 160, b & _HALF, b >> 160
    lo, hi = _raw(a0, b0), _raw(a1, b1)
    o = lo ^ ((_raw(a0 ^ a1, b0 ^ b1) ^ lo ^ hi) << 160) ^ (hi << 320)
    for _ in range(2):
        h = o >> 320
        o = (o & MASK) ^ h ^ (h << 1) ^ (h << 3) ^ (h << 4)
    return o


def kpow(a, e):
    o = 1
    for bit in bin(e)[2:]:
        o = kmul(o, o)
        o = kmul(o, a) if bit == "1" else o
    return o


def _root():
    for t in range(2, 99):
        g = kpow(t, ((1 << 320) - 1) // 31)
        for e in range(1, 31):
            z = kpow(g, e)
            if g != 1 and kpow(z, 5) ^ kmul(z, z) ^ 1 == 0:
                return z


_z = _root()
_zp = [kpow(_z, i) for i in range(5)]
UP = [xor(_zp[i] for i in range(5) if e >> i & 1) for e in range(32)]
kinv = lambda a: kpow(a, (1 << 320) - 2)
TR = [xor([e, EM[e][e], eprod([e] * 4), eprod([e] * 8), eprod([e] * 16)]) for e in range(32)]
functional = lambda fn: next(t for t in range(32) if all(TR[EM[t][1 << i]] == fn(1 << i) for i in range(5)))
DUAL = [functional(lambda e, i=i: e >> i & 1) for i in range(5)]
_in0 = lambda x: (x & 1) | (((x & 1) ^ (x >> 1 & 1) ^ (x >> 2)) << 1) | ((x >> 2) << 2)      # values at 0 and 1, leading coefficient
_out0 = lambda e: (e & 1) | (bin(e).count("1") % 2 << 1) | ((e >> 4) << 2)
_u = _in0(7)
IN = [EM[_in0(x)][EI[_u]] for x in range(8)]
OUT = [_out0(EM[EM[_u][_u]][e]) for e in range(32)]
THETA = [functional(lambda e, b=b: OUT[e] >> b & 1) for b in range(3)]
OFF = [t for t in range(1, 32) if all(TR[EM[t][x]] == 0 for x in IN)][:2]      # two maps that vanish on the image of IN
KER = [e for e in range(32) if OUT[e] == 0]


def weight(x, node, nodes):
    return EM[eprod(x ^ m for m in nodes if m != node)][EI[eprod(node ^ m for m in nodes if m != node)]]


def at(x, nodes, values): return xor(EM[weight(x, n, nodes)][v] for n, v in zip(nodes, values))


# ---- L = K tensor E
ZERO, ONE = (0,) * 5, (1, 0, 0, 0, 0)
ladd = lambda a, b: tuple(x ^ y for x, y in zip(a, b))
lsum = lambda xs: tuple(xor(c) for c in zip(ZERO, *xs))
ltensor = lambda k, e: tuple(k if e >> i & 1 else 0 for i in range(5))
lk = lambda k, a: tuple(kmul(k, x) if x > 1 else k * x for x in a)
le = lambda e, a: lsum(ltensor(a[i], EM[e][1 << i]) for i in range(5))
trace = lambda a: xor(a[i] for i in range(5) if TR[1 << i])
EPS = lsum(ltensor(UP[1 << i], DUAL[i]) for i in range(5))


def lmul(a, b):
    w = [0] * 9
    for i in range(5):
        for j in range(5):
            if a[i] and b[j]:
                w[i + j] ^= kmul(a[i], b[j]) if a[i] > 1 and b[j] > 1 else a[i] * b[j]
    for i in (8, 7, 6, 5):
        w[i - 3] ^= w[i]
        w[i - 5] ^= w[i]
    return tuple(w[:5])


def fits(nodes, values, degree, scale, add):
    """Whether the values lie on a polynomial of this degree. scale(e, v) multiplies a value by a point."""
    base = nodes[:degree + 1]
    for x, v in list(zip(nodes, values))[degree + 1:]:
        acc = v
        for n, u in zip(base, values):
            acc = add(acc, scale(weight(x, n, base), u))
        if acc not in (0, ZERO):
            return False
    return True


ke = lambda e, k: kmul(UP[e], k)
basis = lambda n, z: [kmul(kinv(_kp(m ^ i for i in range(n) if i != m)), _kp(z ^ i for i in range(n) if i != m)) for m in range(n)]


def _kp(xs):
    o = 1
    for x in xs:
        o = kmul(o, x)
    return o


_small = {}
def small_basis(n, z):
    if (n, z) not in _small:
        _small[n, z] = basis(n, z)
    return _small[n, z]


# ---- streams
def stream(key, *label, n): return hashlib.shake_256(repr((key, label)).encode()).digest(n)
def es(key, *label, n): return [b & 31 for b in stream(key, *label, n=n)]
def ks(key, *label, n): raw = stream(key, *label, n=40 * n); return [int.from_bytes(raw[40 * i:40 * i + 40], "little") for i in range(n)]
def chain(g, *reply): return hashlib.sha3_512(repr((g, reply)).encode()).hexdigest()


# ---- linear algebra over GF(2), rows as integers
def reduce(rows):
    out = {}
    for r in rows:
        while r:
            h = r.bit_length()
            if h not in out:
                out[h] = r
                break
            r ^= out[h]
    return out


def solve(rows, target):
    """A subset of the rows that sums to the target, as a mask, or None."""
    n = len(rows)
    piv = reduce((r << n) | (1 << i) for i, r in enumerate(rows))
    t = target << n
    while t >> n:
        if t.bit_length() not in piv:
            return None
        t ^= piv[t.bit_length()]
    return t


class Layout:
    """k slots, at 0 .. k - 1 unless given, and M parties at the last points that are left."""

    def __init__(s, M, f, k, a=None):
        s.M, s.f, s.k, s.a = M, f, k, list(a or range(k))
        s.x = [e for e in range(32) if e not in s.a][-M:]
        s.L = [[weight(a, x, s.x) for a in s.a] for x in s.x]
        s.lam = [[weight(x, a, s.a) for a in s.a] for x in s.x]
        s.zs = [eprod(x ^ a for a in s.a) for x in s.x]

    def groups(s, size):
        """Anchors of this size: all sets inside the most groups that the count allows."""
        g = max(g for g in range(1, s.M + 1) if s.M - s.f > g * (size - 1)) if size > 1 else s.M
        n = s.f + g * (size - 1) + 1 if size > 1 else s.f + 1
        parts = [list(range(n))[i::g] for i in range(g)]
        return [c for p in parts for c in combinations(p, size)]

    def sets(s, cores): return sorted({tuple(sorted(c + (j,))) for c in cores for j in range(s.M) if j not in c})
    def alpha(s, B, j): return EM[s.zs[j]][eprod(s.x[j] ^ s.x[l] for l in range(s.M) if l not in B)]
    def slots(s, m): return [xor(EM[s.L[j][t]][m[j]] for j in range(s.M)) for t in range(s.k)]
    def image(s, j, e): return sum(OUT[EM[s.L[j][t]][e]] << 3 * t for t in range(s.k))

    def onto(s, R): return len(reduce(s.image(j, 1 << i) for j in R for i in range(5))) == 3 * s.k

    def wide(s, B):
        """A basis of the words on B whose slots lie in the kernel of OUT, each as a dict of points."""
        pos = [(j, i) for j in B for i in range(5)]
        piv = reduce((s.image(j, 1 << i) << len(pos)) | (1 << t) for t, (j, i) in enumerate(pos))
        out = []
        for h, r in piv.items():
            if h <= len(pos):
                out.append({j: r >> 5 * u & 31 for u, j in enumerate(B)})
        return out

    def triples(s):
        """Seven groups of three and one of four, in which each set of three maps onto the 15 bits."""
        good, dead = {c for c in combinations(range(s.M), 3) if s.onto(c)}, set()

        def split(r):
            if not r:
                return []
            if r not in dead:
                for c in combinations(r[1:], 2):
                    if (r[0],) + c in good:
                        t = split(tuple(x for x in r[1:] if x not in c))
                        if t is not None:
                            return [(r[0],) + c] + t
                dead.add(r)
        for four in combinations(range(s.M), 4):
            if all(c in good for c in combinations(four, 3)):
                t = split(tuple(x for x in range(s.M) if x not in four))
                if t:
                    return t + list(combinations(four, 3)), len(good)

    def poly(s, rng, degree, fixed, draw, scale, add, zero):
        """Points of a random polynomial with given values at given slots: fixed maps a slot to its value."""
        nodes = [s.a[t] for t in fixed] + s.x[:degree + 1 - len(fixed)]
        vals = list(fixed.values()) + [draw() for _ in range(degree + 1 - len(fixed))]
        out = []
        for x in s.x:
            acc = zero
            for n, v in zip(nodes, vals):
                acc = add(acc, scale(weight(x, n, nodes), v))
            out.append(acc)
        return out
