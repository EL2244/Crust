"""Six ways to add up the columns of a comb for [k]G on P-384, run on points and counted.

R is the sum so far, and a column has one entry from each table. A point at scale f is (x f^2, y f^3).
Scalars are random: the exceptional ones, which some of these forms have, are the subject of chapter 6."""
import collections, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + "/../../programs")
from curves import P384 as C
count = collections.Counter()


class E:
    """A field element that counts what is done to it. The plain integer 1 multiplies for nothing."""
    def __init__(self, v, kind=None):
        self.v = v % C.p
        count[kind] += 1

    def __mul__(a, b): return E(a.v * b.v, "products") if isinstance(b, E) else a if b == 1 else E(a.v * b, "linear")
    __rmul__ = __mul__
    def __add__(a, b): return E(a.v + getattr(b, "v", b), "linear")
    def __sub__(a, b): return E(a.v - getattr(b, "v", b), "linear")
    def half(a): return E(a.v * HALF, "linear")


def apart(a, b): return b[0] - a[0], b[0] + a[0], b[1] - a[1], b[1] + a[1]


def chord(m, sx, sy, f0, f1):
    """a + b at the scale times q, from m = q times the slope, the sums of the coordinates, f0 = q^2 / 2 and f1 = q^3 / 2"""
    t = sx * f0
    x = m * m - 2 * t
    return x, m * (t - x) - sy * f1


def halves(q):
    f0 = (q * q).half()
    return f0, q * f0


def onto(d, sx, e, sy, l): return chord(e * l, sx, sy, *halves(d * l))         # at the scale times d l


def pairs(row, z=1):
    """e0 + e1 and e2 + e3 of halved entries (x/2, y/2) at the scale q = g z, then g, q, q^2 and q^3"""
    (d0, *s), (d1, *t) = apart(*row[:2]), apart(*row[2:])
    g = d0 * d1
    q = g * z
    f0 = q * q
    f1 = q * f0
    return chord(s[1] * (d1 * z), s[0], s[2], f0, f1), chord(t[1] * (d0 * z), t[0], t[2], f0, f1), g, q, f0, f1


def double(x, y, zz):
    """2R at the scale times y, and y^2; zz is the square of the scale"""
    m, h = (x - zz) * (x + zz), y * y
    m, s = m + m.half(), x * h
    x = m * m - 2 * s
    return x, m * (s - x) - h * h, h


def two_sums(r, a, b, z, _):
    """R + A and R + B"""
    (d0, *s), (d1, *t) = apart(r, a), apart(r, b)
    q = d0 * d1
    f = halves(q)
    return chord(s[1] * d1, s[0], s[2], *f), chord(t[1] * d0, t[0], t[2], *f), z * q


def level_with_doubling(r, a, b, z, zz):
    """2R and A + B"""
    (x, y), (h, sx, e, sy) = r, apart(a, b)
    t, q = (x - zz) * (x + zz), h * y
    f = q * q
    f0 = f.half()
    f1 = q * f0
    return chord((t + t.half()) * h, x, y, f, 2 * f1), chord(e * y, sx, sy, f0, f1), z * q


def three_and_two(row, z=1):
    """e0 + e1 + e2 by one parabola and e3 + e4, returned as by pairs. Tables 3 and 4 are halved; 0 and 2 hold (-x, y)."""
    (x0, y0), (x1, y1), (x2, y2) = row[:3]
    h2, s02, h1, h3 = x0 - x2, x0 + x2, x1 + x0, x1 + x2       # x2 - x0, -(x0 + x2), x1 - x0, x1 - x2
    p, q = (y1 - y0) * h2, (y2 - y0) * h1
    n, d = p - q, h1 * h2 * h3
    k = q * h3 + n * s02
    h, s, e, r = apart(*row[3:])
    g, l, nz = n * h, h * z, n * z
    f = g if z == 1 else h * nz
    f0 = f * f
    f1 = f * f0
    d, t, v = d * l, f * (k * l), (x1 - s02) * f0
    ee = d * d - 2 * t
    return (ee - v, (y0 + y2 + y1) * f1 + d * (t - ee)), chord(e * nz, s, r, f0, f1), g, f, f0, f1


def held_as_pair(rows, step, level=pairs, last=None):
    """R waits as a pair U, V, so that their sum comes out at the scale of the next column's A and B."""
    if len(rows[0]) == 1:
        (x, y), = rows.pop(0)
        a, b, g, _, f0, f1 = level(rows.pop(0))
        u, v, z = step((2 * x * f0, 2 * y * f1), a, b, g, f0)
    else:
        u, v, z, *_ = level(rows.pop(0))
    for i, row in enumerate(rows):
        yield
        d, *s = apart(u, v)
        a, b, g, q, qq, _ = level(row, z * d)
        u, v, z = (last if last and i == len(rows) - 1 else step)(onto(d, *s, g), a, b, q, qq)
    yield
    d, *s = apart(u, v)
    return *onto(d, *s, 1), z * d


def doubling_and_tree(rows):
    """R lies at the scale z den, where den is the denominator of the next column's sum. The last column is added by two sums."""
    def ahead(row):
        a, b, g, *_ = pairs(row)
        d, *s = apart(a, b)
        return g * d, d, *s
    (x, y), = rows[0]
    den, *s = ahead(rows[1])
    dd = den * den
    x, y, z = 2 * x * dd, 2 * y * (den * dd), 1
    for row in rows[2:]:
        yield
        more = ahead(row) if row is not rows[-1] else [1]
        zo = z * den
        x2, y2, _ = double(x, y, zo * zo)
        d, *t = apart((x2, y2), onto(*s, z * y))
        (x, y), z, (den, *s) = onto(d, *t, more[0]), zo * y * d, more
    a, b, g, q, *_ = pairs(rows[-1], z)
    gg = g * g
    u, v, z = two_sums((x * gg, y * (g * gg)), a, b, q, None)
    d, *s = apart(u, v)
    return *onto(d, *s, 1), z * d


def mixed(x, zz, u, r):
    """What the mixed additions share; u is the entry's x, r the slope's numerator."""
    u = u * zz
    p = x - u
    pp = p * p
    ppp, v = p * pp, u * pp
    x = r * r - 2 * v - ppp
    return x, v - x, p, pp, ppp


def jacobian(rows):
    (x, y), z = rows[0][0], 1
    for row in rows[1:]:
        yield
        (x, y, _), z = double(x, y, z * z), z * y
        for u, s in row:
            zz = z * z
            s = s * (z * zz)
            r = y - s
            x, d, p, _, ppp = mixed(x, zz, u, r)
            y, z = r * d - s * ppp, z * p
    yield
    return x, y, z


def sequential(rows):
    """Z^2 and Z^3 are kept, and y stays the pending sum r d - (y of the entry before) Z^3 until the column ends."""
    (x, y), zz, zzz = rows[0][0], 1, 1
    for row in rows[1:]:
        yield
        x, y2, h = double(x, y, zz)
        zz, zzz, before = zz * h, zzz * (y * h), None
        for u, s in row:
            r = y2 - s * zzz if before is None else r * d - (s + before) * zzz
            x, d, _, pp, ppp = mixed(x, zz, u, r)
            zz, zzz, before = zz * pp, zzz * ppp, s
        y = r * d - before * zzz
    yield
    return x, y, zz, zzz


HALF = (C.p + 1) // 2
FOUR = [(202, 7, 13), (293, 7, 13), (98, 8, 13), (0, 7, 14)]       # first place, teeth, spacing: the comb of code/small/gen/base384x.go
FIVE = [(77 * i, 7, 11) for i in range(5)]
FORMS = {       # the program, the tables and the factors of their stored coordinates
    "a doubling and four mixed additions": (jacobian, FOUR, [(1, 1)] * 4),
    "XYZZ doubling, four sequential additions": (sequential, FOUR, [(1, 1)] * 4),
    "a doubling and a tree": (doubling_and_tree, FOUR, [(HALF, HALF)] * 4),
    "the doubling inside the level": (lambda rows: held_as_pair(rows, level_with_doubling, last=two_sums), FOUR, [(HALF, HALF)] * 4),
    "the doubling as two sums": (lambda rows: held_as_pair(rows, two_sums), FOUR, [(HALF, HALF)] * 4),
    "five tables, a three-point addition": (lambda rows: held_as_pair(rows, two_sums, three_and_two), FIVE, [(-1, 1), (1, 1), (-1, 1), (HALF, HALF), (HALF, HALF)]),
}
POWERS = [C.G]
while len(POWERS) < 385:
    POWERS.append(C.add(POWERS[-1], POWERS[-1]))


def run(name, k):
    """Computes [k]G for odd k, compares it, and gives the counts of the parts: the beginning, the columns, the end."""
    program, tables, factors = FORMS[name]
    signs = (k + (1 << sum(t * s for _, t, s in tables)) - 1) // 2      # k is the sum of 2^i for the ones and -2^i for the zeros
    def entry(j, first, teeth, spacing):
        P = None
        for i in range(first, first + teeth * spacing, spacing):
            P = C.add(P, POWERS[i] if signs >> i + j & 1 else C.neg(POWERS[i]))
        return P
    rows = [[tuple(E(v * f) for v, f in zip(entry(j, *t), c)) for t, c in zip(tables, factors) if j < t[2]] for j in reversed(range(max(t[2] for t in tables)))]
    parts, steps = [], program(rows)
    while True:
        count.clear()
        try:
            next(steps)
        except StopIteration as end:
            x, y, *z = (e.v for e in end.value)
            break
        finally:
            parts.append(dict(count))
    zz, zzz = z if len(z) == 2 else (z[0]**2, z[0]**3)
    assert (x, y) == tuple(v * f % C.p for v, f in zip(C.multiple(k), (zz, zzz))), name
    return parts


def counts(name, tries=8):
    """products and linear operations of a column in the middle, and products of the whole"""
    rnd = random.Random(name)
    parts, = {str(p): p for p in (run(name, rnd.randrange(1, C.n, 2)) for _ in range(tries))}.values()
    middle = parts[len(parts) // 2]
    return middle["products"], middle["linear"], sum(p.get("products", 0) for p in parts)
