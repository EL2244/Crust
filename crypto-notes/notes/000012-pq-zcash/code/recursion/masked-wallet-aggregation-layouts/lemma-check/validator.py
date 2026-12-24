"""The validator of Section S5: it computes the long form from a record and runs the constraints."""

import os
import sys

sys.path.insert(
    0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'masked-wallet-aggregation', 'circuit')
)
from files import NOL, Program

M64 = 2**64 - 1


def mul(a, b):
    """The product in GF(2^128)."""
    table = [0, a]
    for i in range(2, 16):
        table.append(table[i >> 1] << 1 ^ (a if i & 1 else 0))
    r = shift = 0
    while b:
        r ^= table[b & 15] << shift
        b >>= 4
        shift += 4
    for _ in range(2):
        h = r >> 128
        r = r & 2**128 - 1 ^ h ^ h << 1 ^ h << 2 ^ h << 7
    return r


def frobenius(a, n):
    for _ in range(n):
        a = mul(a, a)
    return a


def inverse(a):
    r = 1
    for _ in range(127):
        a = mul(a, a)
        r = mul(r, a)
    return r


ROTATIONS = [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]
ROUND_CONSTANTS, _s = [], 1
for _ in range(24):
    _c = 0
    for _j in range(7):
        _c |= (_s & 1) << (1 << _j) - 1
        _s = (_s << 1 ^ (_s >> 7) * 0x171) & 255
    ROUND_CONSTANTS.append(_c)


def keccak_f(a):
    rot = lambda v, n: (v << n | v >> 64 - n) & M64
    for rc in ROUND_CONSTANTS:
        c = [a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20] for x in range(5)]
        d = [c[x - 1] ^ rot(c[(x + 1) % 5], 1) for x in range(5)]
        b = [0] * 25
        for i in range(25):
            b[i // 5 + 5 * ((2 * (i % 5) + 3 * (i // 5)) % 5)] = rot(a[i] ^ d[i % 5], ROTATIONS[i])
        a = [b[i] ^ ~b[i - i % 5 + (i + 1) % 5] & b[i - i % 5 + (i + 2) % 5] for i in range(25)]
        a[0] ^= rc
    return a


class Code:
    """A program as plain lists."""

    def __init__(self, P):
        word = lambda a: [lo | hi << 64 for lo, hi in a.tolist()]
        self.ncall, self.nhint, self.npub, self.rec, self.emap = (
            int(x) for x in (P.ncall, P.nhint, P.npub, P.rec, P.emap)
        )
        self.ops, self.zero, self.X = [list(o) for o in P.ops.tolist()], P.az.tolist(), P.X.tolist()
        const, entries = word(P.kc), word(P.mp)
        self.maps = [tuple(entries[i : i + 128]) for i in range(0, len(entries), 128)]
        linear, products = P.L.tolist(), P.P.tolist()
        self.wires = []
        for t, _, kind, _, m, k, src, ln, x0, nx, l0, nl, p0, n in P.w.tolist():
            ln = [int(l) for l in ln]
            if t == 1:
                terms = [(x, 1) for x in self.X[x0 : x0 + nx]] + [(x, const[c]) for x, c in linear[l0 : l0 + nl]]
                self.wires.append(('sum', const[k], terms, [tuple(p) for p in products[p0 : p0 + n]]))
            elif t == 2:
                self.wires.append(('public', k))
            else:
                self.wires.append(('view', m, ln, (kind, k, src, x0) if t == 3 else None))
        self.halves = []  # halves of lane constraints: lanes and constant
        for ln, _, c in P.fx.tolist():
            for h in 0, 1:
                self.halves.append(([int(l) for l in (ln[2 * h], ln[2 * h + 1], ln[4 + h]) if l != NOL], int(c[h])))

    def hint_lane(self, h):
        return 50 * (self.ncall + h // 12) + 4 * (h % 12)


def load(path):
    return Code(Program(open(path, 'rb').read()))


def apply(m, x):
    r = 0
    while x:
        low = x & -x
        r ^= m[low.bit_length() - 1]
        x ^= low
    return r


def solve(basis, z):
    """The coordinates of z in a basis over F_2."""
    pivots = {}
    for j, b in enumerate(basis):
        t = 1 << j
        while b and b.bit_length() in pivots:
            u, v = pivots[b.bit_length()]
            b, t = b ^ u, t ^ v
        if b:
            pivots[b.bit_length()] = b, t
    r = 0
    while z and z.bit_length() in pivots:
        u, v = pivots[z.bit_length()]
        z, r = z ^ u, r ^ v
    return r


def validate(C, record):
    """Returns whether the record passes, and the lanes."""
    if len(record) != C.rec:
        return False, None
    lanes, made = {NOL: 0}, {}
    get = lambda l: lanes.get(l, 0)
    for t, d, a, b, c in C.ops:
        if t == 0:
            lanes[d] = int.from_bytes(record[a : a + c % 16], 'little') & M64 ^ get(b)
        elif t == 1:
            lanes[d] = c ^ get(a) ^ get(b)
        elif t == 2:
            made[d] = [get(50 * d + 2 * i) for i in range(25)]
            lanes.update((50 * d + 2 * i + 1, y) for i, y in enumerate(keccak_f(made[d])))
        elif t == 3 and get(a) >> c & 1:
            for i in 0, 2, 4, 6:
                lanes[d + i], lanes[b + i] = get(b + i), get(d + i)
        elif t == 4 and get(a) != int.from_bytes(record[b : b + 8], 'little'):
            return False, None
        elif t == 5:
            lanes[d] = c ^ (get(a) >> b % 64) & (1 << b // 256) - 1
    values = []
    for w in C.wires:
        if w[0] == 'view' and w[3]:
            kind, k, src, x0 = w[3]
            z = values[src]
            if kind == 1:
                z = inverse(z)
            elif kind == 2:
                z = solve([mul(C.maps[C.emap][j % 16], values[C.X[x0 + j // 16]]) for j in range(128)], z)
            z = apply(C.maps[k], z)
            lanes[w[2][0]], lanes[w[2][2]] = z & M64, z >> 64
        values.append(value(C, w, get, values, record))
    ok = all(made.get(d) == [get(50 * d + 2 * i) for i in range(25)] for d in range(C.ncall))
    return ok and constraints_hold(C, get, record), lanes


def value(C, w, get, values, record):
    if w[0] == 'public':
        return int.from_bytes(record[8 * w[1] : 8 * w[1] + 8], 'little')
    if w[0] == 'view':
        ln = w[2]
        return apply(C.maps[w[1]], get(ln[0]) ^ get(ln[1]) | (get(ln[2]) ^ get(ln[3])) << 64)
    r = w[1]
    for x, c in w[2]:
        r ^= values[x] if c == 1 else mul(values[x], c)
    for x, y in w[3]:
        r ^= mul(values[x], values[y])
    return r


def constraints_hold(C, get, public):
    """C_P at the final lanes."""
    values = []
    for w in C.wires:
        values.append(value(C, w, get, values, public))
    for lanes, c in C.halves:
        for l in lanes:
            c ^= get(l)
        if c:
            return False
    return not any(values[x] for x in C.zero)
