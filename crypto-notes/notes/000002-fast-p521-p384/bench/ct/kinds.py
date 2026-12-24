"""Classes of inputs by their kind (steptaint/ops.h), and the tables that the Go sampler and the taint tools read.

A table has groups of MEMBERS records.  In a group one secret input takes values
of one class and all other inputs are random.  REFERENCE groups are random
throughout: all classes are compared with them, and the differences among them
give the error.  Members of a class that is a family of values, and all random
values, are drawn anew for each process.

Inputs of kind N get the narrow set: general patterns, lengths in bits and the classes of comb.py.
"""
import random
import re
import struct

import comb

MEMBERS, REFERENCE = 8, 16
# name: (delay byte of the sampler, delay in steps, share of the calls that get it)
DELAYS = {"delay:+1": (1, 1, 1.0), "delay:+4": (2, 4, 1.0), "delay:-16": (4, -16, 1.0), "delay:+64": (16, 64, 1.0),
          "delay:late": (8, 64, 1 / 16)}


class Curve:
    def __init__(self, size, p, n, b, gx, gy):
        self.size, self.p, self.n, self.b, self.g = size, p, n, b, (gx, gy)
        assert self.lift(gx) in (gy, p - gy) and self.mul(n, self.g) is None

    def lift(self, x):
        """A y with y^2 = x^3 - 3x + b, or None."""
        r = (x * x * x - 3 * x + self.b) % self.p
        y = pow(r, (self.p + 1) // 4, self.p)
        return y if y * y % self.p == r else None

    def with_y(self, y):
        """The point with this y if x^3 - 3x + b - y^2 has exactly one root, else None."""
        p, c = self.p, (self.b - y * y) % self.p

        def mul(u, v):  # polynomials of degree 2 modulo the cubic
            t = [sum(u[i] * v[k - i] for i in range(3) if 0 <= k - i < 3) for k in range(5)]
            return [(t[0] - c * t[3]) % p, (t[1] + 3 * t[3] - c * t[4]) % p, (t[2] + 3 * t[4]) % p]
        g = [1, 0, 0]
        for bit in bin(p)[2:]:
            g = mul(g, g)
            g = mul(g, [0, 1, 0]) if bit == "1" else g
        g0, g1, g2 = g[0], g[1] - 1, g[2]  # x^p - x; the root is that of the cubic modulo it
        if g2 == 0:
            return None
        s, t = g1 * pow(g2, -1, p) % p, g0 * pow(g2, -1, p) % p
        lead = (s * s - t - 3) % p
        x = -(c + s * t) * pow(lead, -1, p) % p if lead else 0
        return (x, y) if (x * x * x - 3 * x + c) % p == 0 else None

    def add(self, a, b):
        p = self.p
        if a is None or b is None:
            return a or b
        if a[0] == b[0] and (a[1] + b[1]) % p == 0:
            return None
        s = (3 * a[0] * a[0] - 3) * pow(2 * a[1], -1, p) if a == b else (b[1] - a[1]) * pow(b[0] - a[0], -1, p)
        x = (s * s - a[0] - b[0]) % p
        return x, (s * (a[0] - x) - a[1]) % p

    def mul(self, k, a):
        r = None
        for bit in bin(k)[2:]:
            r = self.add(r, r)
            r = self.add(r, a) if bit == "1" else r
        return r


CURVES = {
    "P-384": Curve(
        48, 2**384 - 2**128 - 2**96 + 2**32 - 1,
        0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFC7634D81F4372DDF581A0DB248B0A77AECEC196ACCC52973,
        0xB3312FA7E23EE7E4988E056BE3F82D19181D9C6EFE8141120314088F5013875AC656398D8A2ED19D2A85C8EDD3EC2AEF,
        0xAA87CA22BE8B05378EB1C71EF320AD746E1D3B628BA79B9859F741E082542A385502F25DBF55296C3A545E3872760AB7,
        0x3617DE4A96262C6F5D9E98BF9292DC29F8F41DBD289A147CE9DA3113B5F0B8C00A60B1CE1D7E819D7A431D7C90EA0E5F),
    "P-521": Curve(
        66, 2**521 - 1,
        2**521 - 0x5AE79787C40D069948033FEB708F65A2FC44A36477663B851449048E16EC79BF7,
        0x051953EB9618E1C9A1F929A21A0B68540EEA2DA725B99B315F3B8B489918EF109E156193951EC7E937B1652C0BD3BB1BF073573DF883D2C34F1EF451FD46B503F00,
        0x0C6858E06B70404E9CD9E3ECB662395B4429C648139053FB521F828AF606B4D3DBAA14B5E77EFE75928FE1DC127A2FFA8DE3348B3C1856A429BF97E7E31C2E5BD66,
        0x11839296A789A3BC0045C8A5FB42C7D1BD998F54449579B446817AFBD17273E662C97EE72995EF42640C550B9013FAD0761353C7086A272C24088BE94769FD16650),
}


def patterns(m, r, recoded=False):
    """Classes of integers in [1, m-1]: name -> function that draws a member."""
    bits = m.bit_length()
    below = lambda v: v if v < m else v & ((1 << (bits - 1)) - 1)
    repeat = lambda d, w: below(sum(d << i for i in range(0, bits, w)) & ((1 << bits) - 1))
    sparse = lambda: sum(1 << i for i in r.sample(range(bits - 1), 8))
    fixed = r.randrange(1, m)
    c = {
        "random": lambda: r.randrange(1, m),  # the null class
        "fixed": lambda: fixed,               # dudect's fixed class
        "1": lambda: 1, "2": lambda: 2, "3": lambda: 3,
        "-1": lambda: m - 1, "-2": lambda: m - 2,
        "1/2": lambda: (m + 1) // 2, "-1/2": lambda: (m - 1) // 2,
        "1/3": lambda: pow(3, -1, m),
        "one-bit": lambda: 1 << r.randrange(bits - 1),
        "ones-below": lambda: (1 << r.randrange(8, bits)) - 1,
        "sparse": sparse, "dense": lambda: m - sparse(),
        "short-64": lambda: r.randrange(1, 1 << 64),
        "short-half": lambda: r.randrange(1, 1 << (bits // 2)),
        "top-64-zero": lambda: r.randrange(1, 1 << (bits - 64)),
        "low-half-zero": lambda: r.randrange(1, m >> (bits // 2)) << (bits // 2),
        "bytes-equal": lambda: repeat(r.randrange(1, 256), 8),
        "words-equal": lambda: repeat(r.randrange(1, 1 << 64), 64),
        "0101": lambda: repeat(1, 2),
    }
    for w in (48, 52, 58):  # limbs of the field formats
        c[f"limbs-{w}-equal"] = lambda w=w: repeat(r.randrange(1, 1 << w), w)
    block = lambda: ((1 << r.randrange(64, 117)) - 1) << r.randrange(32, bits - 160)
    c["block-zero"] = lambda: r.randrange(1, m) & ~block()
    c["block-ones"] = lambda: below(r.randrange(1, m) | block())
    if not recoded:
        c["digits"] = lambda: repeat(r.randrange(1, 16), r.randrange(4, 8))
        return c
    # Scalars of multiplications.  Most recodings take the odd one of k and n - k, and some work on
    # k + (2^bits - 1 - n) / 2, in which a pattern v appears for k = 1/2 + v.
    runs = lambda s: below(sum(((1 << s) - 1) << i for i in range(0, bits, s) if r.getrandbits(1)) & ((1 << bits) - 1))
    half = lambda v: ((m + 1) // 2 + (v & ((1 << (bits - 2)) - 1))) % m
    for w in (4, 5, 6, 7, 10):  # equal digits of windowed methods
        c[f"digits-{w}"] = lambda w=w: repeat(r.randrange(1, 1 << w) | 1, w)
    for s in (4, 6, 8, 12, 13, 14, 19, 20):  # equal columns of combs
        c[f"runs-{s}"] = lambda s=s: below((runs(s) << 1 | 1) & ((1 << bits) - 1))
        c[f"1/2+runs-{s}"] = lambda s=s: half(runs(s))
    for name in ("one-bit", "sparse", "low-half-zero", "bytes-equal", "words-equal"):
        c[name + "+1"] = lambda f=c[name]: f() | 1
    for name in ("digits-4", "digits-5", "digits-6", "bytes-equal", "sparse", "short-half"):
        c["1/2+" + name] = lambda f=c[name]: half(f())
    c["small"], c["-small"] = lambda: r.randrange(4, 256), lambda: m - r.randrange(3, 256)
    for name in ("sparse", "low-half-zero", "bytes-equal", "words-equal", "limbs-48-equal", "limbs-52-equal", "limbs-58-equal"):
        del c[name]
    return c


def classes(kind, cv, r, multiplies=True):
    """Classes of one input: name -> function that draws its bytes."""
    size, p, n = cv.size, cv.p, cv.n
    if kind in "PQ":
        def near(draw):  # the point with the next x at or above a drawn value
            x = draw()
            while (y := cv.lift(x % p)) is None:
                x += 1
            return x % p, y if r.getrandbits(1) else p - y
        x = patterns(p, r)
        fixed, g, g2 = near(x["random"]), cv.g, cv.add(cv.g, cv.g)
        walk = [near(x["random"]) for _ in range(9)]

        def step():  # a random walk: cheaper than square roots
            walk[0] = cv.add(walk[0], walk[r.randrange(1, 9)])
            return walk[0]
        c = {"random": step, "fixed": lambda: fixed,
             "G": lambda: g, "-G": lambda: (g[0], p - g[1]), "2G": lambda: g2,
             "x=0": lambda: near(lambda: 0),
             "x-small": lambda: near(lambda: r.randrange(256)), "x-large": lambda: near(lambda: p - r.randrange(32, 256))}
        for name in ("one-bit", "sparse", "short-half", "low-half-zero", "bytes-equal", "words-equal",
                     "limbs-48-equal", "limbs-58-equal", "block-zero", "block-ones"):
            c["x-" + name] = lambda name=name: near(x[name])
        for name, f in (("small", lambda: r.randrange(1, 256)), ("large", lambda: p - r.randrange(1, 256)), ("sparse", x["sparse"])):
            c["y-" + name] = lambda f=f: next(q for q in iter(lambda: cv.with_y(f()), 0) if q)
        if kind == "Q":
            c["off-curve"] = lambda: (r.randrange(p), r.randrange(p))
            c["zeros"] = lambda: (0, 0)
            c["x=p"] = lambda: (p, near(lambda: 0)[1])
            c["ones"] = lambda: (256**size - 1, 256**size - 1)
        return {k: lambda f=f: b"".join(v.to_bytes(size, "big") for v in f()) for k, f in c.items()}
    size *= 2 if kind == "W" else 1
    c = patterns({"K": n, "D": n, "N": n, "S": n, "F": p}.get(kind, 256**size), r, kind in "KN" and multiplies)
    for b in ((384, 383, 376, 368, 352, 336, 320, 256), (521, 520, 513, 512, 505, 474, 464, 448, 384))[size == 66] if kind == "N" else ():
        c[f"bits-{b}"] = lambda b=b: r.randrange(1 << b - 1, min(n, 1 << b))  # lengths at the edges of bytes, limbs and words
    if kind != "N":
        c["0"] = lambda: 0
    if kind in "KDEW":
        c["n"] = lambda: n
        c["n+1"] = lambda: n + 1
        c["all-ones"] = lambda: 256**size - 1
    if kind in "EW":
        for name in ("1/2", "-1/2", "1/3", "-1", "-2", "3"):
            del c[name]
        c["random"] = lambda: r.randrange(256**size)
    return {k: lambda f=f: f().to_bytes(size, "big") for k, f in c.items()}


def relations(kinds, cv, r):
    """Classes that relate several inputs: name -> function that draws all inputs."""
    size, p, n = cv.size, cv.p, cv.n
    num = lambda v: v.to_bytes(size, "big")
    point = lambda q: num(q[0]) + num(q[1])
    draw = lambda: r.randrange(1, n)
    if re.fullmatch("[KN][KN][PQ]", kinds):  # [a]G + [b]P
        def halves(sign):
            b, t = draw(), draw()
            return [num(sign * b * t % n), num(b), point(cv.mul(t, cv.g))]
        return {"aG=bP": lambda: halves(1), "aG=-bP": lambda: halves(-1)}
    if re.fullmatch("[PQ][PQ]", kinds):  # P + Q
        def pair(sign):
            q = classes("P", cv, r)["random"]()
            return [q, q[:size] + num(sign * int.from_bytes(q[size:], "big") % p)]
        return {"P=Q": lambda: pair(1), "P=-Q": lambda: pair(-1)}
    if re.fullmatch("FF|KK|NN|DD", kinds):
        m = p if kinds == "FF" else n
        def pair(f):
            a = r.randrange(1, m)
            return [num(a), num(f(a))]
        return {"a=b": lambda: pair(lambda a: a), "a=-b": lambda: pair(lambda a: m - a),
                "ab=1": lambda: pair(lambda a: pow(a, -1, m))}
    if re.fullmatch("[DN][KN][Ee]", kinds):  # ECDSA with key d, nonce k and digest e
        def s_is(s):
            e, k = num(draw()), draw()
            read = e[:64]  # a digest of SHA-512
            return [num((s * k - int.from_bytes(read, "big")) * pow(cv.mul(k, cv.g)[0], -1, n) % n), num(k), e]
        c = {"s=0": lambda: s_is(0), "s=1": lambda: s_is(1), "d=k": lambda: [num(draw())] * 2 + [num(draw())]}
        return {k: f for k, f in c.items() if kinds[0] == "D" or k != "s=0"}
    return {}


def table(curve, inputs, seed, lib="", only=""):
    """Returns the table's bytes and the list of group names; record i is in group i // MEMBERS.
    only: a regular expression; classes that do not match are left out."""
    cv, r = CURVES[curve], random.Random(f"{curve} {inputs} {seed}")
    args = [(int(count or 1), kind) for count, kind in re.findall(r"(\d?)([A-Za-z])", inputs)]
    shape, at = comb.of(curve, cv, lib) if "N" in inputs else (None, None)
    cl = [classes(kind.upper(), cv, r, at in (None, i)) for i, (_, kind) in enumerate(args)]
    for name, f in comb.scalars(shape, r).items() if shape else ():
        cl[at]["comb-" + name] = lambda f=f: f().to_bytes(cv.size, "big")
    plain = lambda: [[c["random"]() for _ in range(count)] for (count, _), c in zip(args, cl)]
    names, records = [], []

    def group(name, delay, draw):
        if not re.search(only, name) and not name.startswith(("ref:", "delay:")):
            return
        names.append(name)
        records.extend(bytes([delay]) + b"".join(b"".join(a) for a in draw()) for _ in range(MEMBERS))

    def special(i, f, everywhere):
        a = plain()
        if everywhere:
            a[i] = [f()] * len(a[i])
        else:
            a[i][r.randrange(len(a[i]))] = f()
        return a

    for i in range(REFERENCE):
        group(f"ref:{i}", 0, plain)
    for name, (delay, _, _) in DELAYS.items():
        group(name, delay, plain)
    for i, (count, kind) in enumerate(args):
        for name, f in cl[i].items() if kind.isupper() else ():
            group(f"{kind}{i}:{name}", 0, lambda: special(i, f, False))
            if count > 1 and name in ("random", "fixed", "0", "1", "-1", "G", "bytes-equal", "bytes-equal+1"):
                group(f"{kind}{i}:all-{name}", 0, lambda: special(i, f, True))
    if sum(kind.isupper() for _, kind in args) > 1:  # every input fixed
        one = plain()
        group("all:fixed", 0, lambda: one)
    for name, f in relations(inputs, cv, r).items():
        group("rel:" + name, 0, lambda: [[v] for v in f()])
    for name, f in comb.points(shape, r).items() if inputs == "Np" else ():
        group("rel:" + name, 0, lambda: (lambda d, q: [[v.to_bytes(cv.size, "big")] for v in (d, *q)])(*f()))
    assert len({len(x) for x in records}) == 1
    return struct.pack("<II", len(records), len(records[0]) - 1) + b"".join(records), names
