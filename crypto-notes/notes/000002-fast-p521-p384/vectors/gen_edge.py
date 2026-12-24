#!/usr/bin/env python3
"""gen_edge.py [--check]: edge cases, with the answers of code/small/testdata/model.py.  Writes further.txt (the operations add, check, decompress, muladd
and sc), or compares with it; the cases of the other operations have to be in code/small/testdata/edge_*.txt."""
import glob
import itertools
import json
import multiprocessing
import os
import random
import sys

here = os.path.dirname(os.path.abspath(__file__))
data = os.path.join(here, "..", "code", "small", "testdata")
sys.path.insert(0, data)
import model
from model import CURVES, Curve, b2i

Curve.neg = lambda c, P: P and (P[0], -P[1] % c.p)
Curve.compress = lambda c, P: bytes([2 + (P[1] & 1)]) + c.i2b(P[0])
FURTHER = ("add", "check", "decompress", "muladd", "sc")


def answer(op, curve, *fields):
    c = CURVES[curve]
    if op == "sc":
        a, *b = (int(x, 16) for x in fields[1:])
        return c.i2b({"add": lambda: a + b[0], "mul": lambda: a * b[0], "wide": lambda: a, "inv": lambda: pow(a, c.n - 2, c.n)}[fields[0]]() % c.n).hex()
    if op not in ("add", "decompress", "muladd"):
        return model.answer(op, curve, *fields)
    f = [b"" if x == "-" else bytes.fromhex(x) for x in fields]
    P = [c.decompress(f[0])] if op == "decompress" else [c.from_xy(x) for x in f[2 * (op == "muladd"):]]
    if None in P:
        return "reject"
    R = P[0] if op == "decompress" else c.add(*P) if op == "add" else c.muladd(b2i(f[0]), b2i(f[1]), P[0])
    return "inf" if R is None else c.xy(R).hex()


def complete(line):
    return line + " " + answer(*line.split()) + "\n"


RADICES = (64, 62, 58, 56, 54, 52, 51, 48, 47, 44, 43, 32, 30, 29, 28, 26)


def selected(c):
    """The scalars for which one of the schedules selects a stored or separately computed result."""
    files = glob.glob(os.path.join(here, "..", "proofs", "tools-schedule", "schedules", c.name + "_*.json"))
    assert files
    return sorted({min(int(k), c.n - int(k)) for f in files for k in json.load(open(f)).get("except", [])})


def some(rng, items, count):
    items = list(items)
    return items if len(items) <= count else rng.sample(items, count)


def runs(rng, bits):
    """A number made of long runs of zeros and ones."""
    v, at = 0, 0
    while at < bits:
        length = rng.choice((1, 2, 7, 30, 64, 130))
        length = rng.randint(1, length)
        v |= rng.getrandbits(1) * ((1 << length) - 1) << at
        at += length
    return v % (1 << bits)


def limbs(rng, bits):
    """A number whose limbs in some radix are at or near their extremes."""
    w = rng.choice(RADICES)
    pick = lambda: rng.choice((0, 1, 2, 2**w - 1, 2**w - 2, 2 ** (w - 1), 2 ** (w - 1) - 1, rng.getrandbits(w)))
    return sum(pick() << i for i in range(0, bits, w)) % (1 << bits)


def residues(rng, m, count):
    """Elements below m that stress carries and the reduction."""
    bits = m.bit_length()
    fixed = [0, 1, 2, 3, m - 1, m - 2, m - 3, m // 2, m // 2 + 1, 2 ** (bits - 1), 2 ** (bits - 1) - 1, 2**bits - m, 2**bits - m - 1]
    edges = [s * (2**k + e) for w in RADICES for k in range(w, bits, w) for e in (-1, 0, 1) for s in (1, -1)]
    more = some(rng, sorted(set(edges)), count // 3)
    more += [runs(rng, bits) for _ in range(count // 3)] + [limbs(rng, bits) for _ in range(count // 3)]
    return list(dict.fromkeys(v % m for v in fixed + more))


def near(m, top):
    """Numbers that agree with m down to some word and differ there: a comparison has to look at every word."""
    for w in (64, 58, 32):
        for at in range(0, m.bit_length(), w):
            for step in (-1, 1):
                for low in (0, 2**at - 1, m % 2**at):
                    v = ((m >> at) + step << at) + low
                    if v >> at + w == m >> at + w and 0 <= v < top:
                        yield v


def last_window(c):
    """Odd K whose last addition in a left-to-right method with odd signed digits of w bits is a doubling."""
    for w in range(2, 14):
        d = (2**w - c.n) % 2 ** (w + 1)
        for e in (d, d - 2 ** (w + 1)):
            yield c.n + 2 * e


def last_comb(c):
    """Odd K = n + 2e, e the value of K's own lowest teeth in a comb with digits +-1, for many shapes of combs."""
    bits = c.n.bit_length()
    for spacing in range(1, 70):
        for teeth in range(2, 9):
            if spacing * (teeth - 1) + 1 < bits:
                for signs in itertools.product((1, -1), repeat=teeth):
                    K = c.n + 2 * sum(s << spacing * t for t, s in enumerate(signs))
                    if all(2 * (K >> spacing * t + 1 & 1) - 1 == s for t, s in enumerate(signs)):
                        yield K


def scalars(rng, c, scale):
    """(those that are always kept, the families that are thinned)"""
    n, top = c.n, 256**c.size
    bits = n.bit_length()
    keep = [s * j for j in range(70) for s in (1, -1)]
    keep += [s * K for K in last_window(c) for s in (1, -1)]
    keep += [n // 2 + j for j in range(-2, 4)] + [n // 3, n // 4, 2 ** (bits - 1) - 1, 2 ** (bits - 1), 2 ** (bits - 1) + 1]
    keep = [k % n for k in keep]
    keep += [k for j in (1, 2, 3, 63, 64, 65, 127, 128) for e in (-1, 0, 1, 2) if (k := j * n + e) < top]
    keep += [top - 1, top - 2, 2**bits - 1, c.p - 1, c.p, c.p + 1, top // 2, top // 2 - 1]
    fam = [some(rng, {s * K % n for K in last_comb(c) for s in (1, -1)}, 120 * scale)]
    fam.append(some(rng, (s * (2**k + e) % n for k in range(bits) for e in (-1, 0, 1) for s in (1, -1)), 150 * scale))
    same = (sum(d << i for i in range(0, bits, w)) % 2**bits for w in range(3, 11) for d in range(1, 2**w))
    fam.append(some(rng, same, 120 * scale))  # one digit in every window
    ext = lambda w: sum(rng.choice((0, 1, 2 ** (w - 1) - 1, 2 ** (w - 1), 2**w - 1)) << i for i in range(0, bits, w)) % 2**bits
    fam.append([ext(rng.randint(3, 10)) for _ in range(60 * scale)])
    fam.append([s * j % n for j in some(rng, range(70, 4200), 40 * scale) for s in (1, -1)])
    fam.append([runs(rng, bits) for _ in range(40 * scale)])
    fam.append([rng.getrandbits(8 * c.size) for _ in range(20 * scale)] + [rng.randrange(n) for _ in range(30 * scale)])
    return list(dict.fromkeys(k for k in keep if k < top)), list(dict.fromkeys(itertools.chain(*fam)))


def with_y(c, y):
    """A point with this y, if the cubic x^3 - 3x + b - y^2 has exactly one root."""
    p, k = c.p, (y * y - c.b) % c.p  # x^3 = 3x + k

    def mul(f, g):
        h = [0] * 5
        for i, j in itertools.product(range(3), repeat=2):
            h[i + j] += f[i] * g[j]
        return [(h[0] + k * h[3]) % p, (h[1] + 3 * h[3] + k * h[4]) % p, (h[2] + 3 * h[4]) % p]

    f = [1, 0, 0]
    for bit in bin(p)[2:]:
        f = mul(f, f)
        if bit == "1":
            f = mul(f, [0, 1, 0])
    f[1] = (f[1] - 1) % p  # x^p - x modulo the cubic: a common root is a root in the field
    if f[2] == 0:
        return None
    i = pow(f[2], -1, p)
    u, v = f[1] * i % p, f[0] * i % p  # x^2 = -u x - v, so x^3 - 3x - k = (u^2 - v - 3) x + (u v - k)
    if (u * u - v - 3) % p == 0:
        return None
    x = (k - u * v) * pow(u * u - v - 3, -1, p) % p
    return (x, y) if c.on_curve(x, y) else None


def points(rng, c, scale):
    """(points of the curve, pairs of numbers that are not)"""
    p, top = c.p, 256**c.size
    good = [c.mul(k, c.G) for k in (1, -1, 2, -2, 3, (c.n + 1) // 2, c.n // 2)]
    xs = list(range(12)) + [p - j for j in range(1, 12)] + residues(rng, p, 90 * scale)
    good += [P for x in xs if (P := c.lift(x, rng.getrandbits(1)))]
    ys = list(range(1, 16)) + [p - j for j in range(1, 8)] + residues(rng, p, 30 * scale)
    good += [P for y in ys if y and (P := with_y(c, y))]
    good = list(dict.fromkeys(good))
    bad = [(0, 0), (0, 1), (1, 0), (p, 0), (0, p), (p, p), (top - 1, top - 1), (p - 1, p - 1), (c.G[1], c.G[0])]
    for x, y in good:
        bad += [(x + p, y), (x, y + p), (x + p, y + p)]  # right modulo p
    bad = bad[:9] + some(rng, [q for q in bad[9:] if max(q) < top], 40 * scale)
    for x, y in some(rng, good, 12 * scale):
        bad += [(x, y ^ 1 << rng.randrange(8 * c.size)), (x ^ 1 << rng.randrange(8 * c.size), y), (x, (y + 1) % p), (x, 0)]
        for m in (p, p + 1):  # spare bits of the top byte
            j = rng.choice((1, 2, 64, 127))
            bad += [q for q in ((x + j * m, y), (x, y + j * m)) if max(q) < top]
    bad += [(x, c.sqrt(-c.rhs(x))) for x in some(rng, [x for x in xs if not c.lift(x, 0)], 12 * scale)]  # the twist
    return good, [q for q in dict.fromkeys(bad) if not c.on_curve(*q)]


def questions(c, scale):
    rng = random.Random("edge " + c.name)
    n, name, h = c.n, c.name, lambda v: c.i2b(v).hex()
    xy = lambda P: h(P[0]) + h(P[1])
    keep, fam = scalars(rng, c, scale)
    good, bad = points(rng, c, scale)
    rnd = lambda: rng.randrange(1, n)
    any_k = lambda: rng.choice((keep, fam))[rng.randrange(len(keep))]
    far = [(d := rnd(), c.mul(d, c.G)) for _ in range(4)]

    group = [f"base {name} {h(k)}" for k in keep + fam]
    group += [f"mul {name} {h(k)} {xy(rng.choice(good))}" for k in keep + some(rng, fam, 120 * scale)]
    group += [f"mul {name} {h(k)} {xy(P)}" for P in good for k in (rnd(),)]
    group += [f"mul {name} {h(any_k())} {xy(q)}" for q in bad]
    group += [f"ecdh {name} {h(k)} 04{xy(rng.choice(good))}" for k in keep[:20] + keep[-40:] + some(rng, fam, 30 * scale)]
    group += [f"ecdh {name} {h(any_k())} 04{xy(q)}" for q in some(rng, bad, 40 * scale)]
    # shared secrets that are special numbers: [k] ([1/k] P) = P
    group += [f"ecdh {name} {h(k)} 04{xy(c.mul(pow(k, -1, n), P))}" for P in some(rng, good, 30 * scale) for k in (rnd(),)]
    group += [f"check {name} {xy(q)}" for q in good + bad]
    xs = [x for x, _ in good[:7]] + [x for x, _ in bad if x >= c.p] + residues(rng, c.p, 150 * scale)
    group += [f"decompress {name} 0{t}{h(x)}" for x in xs for t in (2, 3)]
    group += [f"decompress {name} {t:02x}{h(c.G[0])}" for t in (0, 1, 4, 5, 6, 7, 0x12, 0x82, 0xFF)]

    for P in some(rng, good, 25 * scale):
        group += [f"add {name} {xy(P)} {xy(Q)}" for Q in (P, c.neg(P), rng.choice(good), c.add(P, P), c.neg(c.add(P, P)))]
        group.append(f"add {name} {xy(P)} {xy(c.add(rng.choice(good[:5]) if P not in good[:5] else far[0][1], c.neg(P)))}")
        group += [f"add {name} {xy(P)} {xy(rng.choice(bad))}", f"add {name} {xy(rng.choice(bad))} {xy(P)}"]
    group += [f"add {name} {xy(q)} {xy(q)}" for q in bad[:9]]

    # [a]G + [b]P: halves that are zero, equal or opposite
    pairs = []
    small = [0, 1, 2, n - 2, n - 1, n, n + 1]
    for d, P in far[:1]:
        pairs += [(a, b, P) for a in small for b in small]
    for d, P in far:
        for b in [1, 2, 3, n - 1, n - 2] + [any_k() for _ in range(3 * scale)]:
            pairs += [((s * b * d + e) % n, b, P) for s in (1, -1) for e in (0, 1, -1)]
    for j in (1, -1, 2, -2, (n + 1) // 2):
        P = c.mul(j, c.G)
        pairs += [(a, b, P) for a in (0, 1, 2, n - 1) for b in (0, 1, 2, n - 1)]
        pairs += [(rnd(), rnd(), P) for _ in range(2 * scale)]
    pairs += [(any_k(), any_k(), rng.choice(far)[1]) for _ in range(60 * scale)]
    pairs += [(rnd(), any_k(), P) for P in some(rng, good[7:], 40 * scale)]
    # results that are special points
    pairs += [(a, b, c.mul(pow(b, -1, n), c.add(R, c.mul(-a, c.G)))) for R in some(rng, good, 20 * scale) for a, b in ((rnd(), rnd()),)]
    pairs += [(any_k(), any_k(), q) for q in some(rng, bad, 30 * scale)] + [(1, 0, q) for q in bad[:9]]
    group += [f"muladd {name} {h(a)} {h(b)} {xy(P)}" for a, b, P in pairs]

    # ECDSA
    digests = [b"", b"\0", b"\1", bytes(32), bytes(64), b"\xff" * 20, b"\xff" * 47, b"\xff" * 48, b"\xff" * 49, b"\xff" * 64,
               b"\xff" * 65, b"\xff" * 66, b"\xff" * 67, b"\xff" * 100]
    shift = 8 * c.size - n.bit_length()
    as_digest = lambda e: c.i2b(e << shift)  # the digest whose leftmost bits are e
    digests += [as_digest(e) for e in (1, n - 1, n, n + 1, 2 ** n.bit_length() - 1)]
    digests += [rng.randbytes(size) for size in (1, 7, 8, 9, 20, 28, 31, 32, 33, 47, 48, 49, 63, 64, 65, 66, 67, 72, 128)]
    hx = lambda b: b.hex() or "-"
    sign = [(rnd(), rnd(), m) for m in digests]
    sign += [(rnd(), k, rng.choice(digests)) for k in some(rng, keep, 50) + some(rng, fam, 30 * scale)]
    sign += [(d, rnd(), rng.choice(digests)) for d in some(rng, keep, 50) + some(rng, fam, 30 * scale)]
    sign += [(d, k, bytes(48)) for d in (0, 1, n - 1, n, n + 1) for k in (0, 1, n - 1, n, n + 1)]
    for s in [0] * 4 + residues(rng, n, 20 * scale):  # the digest is solved for s
        d, k = rnd(), rnd()
        sign.append((d, k, as_digest((s * k - c.mul(k, c.G)[0] % n * d) % n)))
    ecdsa = [f"sign {name} {h(d)} {h(k)} {hx(m)}" for d, k, m in sign]
    for d, k, m in some(rng, sign, 70 * scale):
        if rs := c.ecdsa_sign(d, k, m):
            r, s = rs
            Q = c.mul(d, c.G)
            line = lambda Q=Q, m=m, r=r, s=s: f"verify {name} {xy(Q)} {hx(m)} {h(r)}{h(s)}"
            wrong = [line(r=r ^ 1 << rng.randrange(8 * c.size)), line(s=s ^ 1 << rng.randrange(8 * c.size)), line(Q=c.neg(Q)),
                     line(m=m + b"\0"), line(r=s, s=r), line(r=0), line(s=0), line(r=n), line(s=n), line(r=n - r), line(Q=rng.choice(bad))]
            if max(r, s) + n < 256**c.size:
                wrong += [line(r=r + n), line(s=s + n)]
            ecdsa += [line(), line(s=n - s)] + some(rng, wrong, 2)
    for x in itertools.islice((x for x in range(n - 40, n + 40) if x != n and c.lift(x, 0)), 30):  # R's x next to n
        r, s, m = x % n, rnd(), rng.randbytes(48)
        Q = c.mul(pow(r, -1, n), c.add(c.mul(s, c.lift(x, 0)), c.mul(-c.bits2int(m), c.G)))
        ecdsa += [f"verify {name} {xy(Q)} {m.hex()} {h(v)}{h(s)}" for v in dict.fromkeys((r, x, (x + c.p - n) % n))]

    v = residues(rng, c.p, 60 * scale)
    arith = [f"fe {name} {f} {h(a)}" for a in v for f in ("sqr", "inv")]
    arith += [f"fe {name} {f} {h(a)} {h(b)}" for a in v for b in (rng.choice(v),) for f in ("add", "sub", "mul")]
    arith += [f"fe {name} mul {h(a)} {h(b * pow(a, -1, c.p) % c.p)}" for a in v if a for b in (rng.choice(v),)]  # a special product
    v = residues(rng, n, 75 * scale) + [k for k in keep if k >= n]
    arith += [f"sc {name} inv {h(a)}" for a in v]
    arith += [f"sc {name} {f} {h(a)} {h(b)}" for a in v for b in (rng.choice(v),) for f in ("add", "mul")]
    arith += [f"sc {name} mul {h(a)} {h(b * pow(a, -1, n) % n)}" for a in v if a % n for b in (rng.choice(v),)]
    arith += [f"sc {name} add {h(a)} {h((e - a) % n)}" for a in some(rng, v, 10) for e in (-1, 0, 1)]
    arith += [f"sc {name} wide {h(a)}{h(b)}" for a in v for b in (rng.choice(v),)]
    most = 256 ** (2 * c.size) // n  # multiples of n and their neighbours
    for j in [1, 2, most - 1, most] + [runs(rng, most.bit_length() - 1) for _ in range(10 * scale)]:
        arith += [f"sc {name} wide {(j * n + e) % 256 ** (2 * c.size):0{4 * c.size}x}" for e in (-1, 0, 1)]

    # comparisons with p and n; r and s are both chosen where r is the x of a point
    top = 256**c.size
    for x in dict.fromkeys(near(c.p, top)):
        P = c.lift(x % c.p, 0) or c.G
        group += [f"check {name} {h(x)}{h(P[1])}", f"decompress {name} 02{h(x)}"]
        if P := with_y(c, x % c.p):
            group.append(f"check {name} {h(P[0])}{h(x)}")
    for v in dict.fromkeys(near(n, top)):
        m, k = rng.randbytes(32), rnd()
        ecdsa += [f"sign {name} {h(v)} {h(k)} {m.hex()}", f"sign {name} {h(k)} {h(v)} {m.hex()}"]
        for R, r, s in ((far[0][1], far[0][1][0] % n, v), (c.lift(v % n, 0), v, k)):
            if R and r % n and (Q := c.mul(pow(r, -1, n), c.add(c.mul(s, R), c.mul(-c.bits2int(m), c.G)))):
                ecdsa.append(f"verify {name} {xy(Q)} {m.hex()} {h(r)}{h(s)}")
        arith += [f"sc {name} add {h(v)} {h(0)}", f"sc {name} wide {h(0)}{h(v)}"]
    # code without branches computes with a stand-in where a scalar is 0: the other half may meet it
    for t in (1, 2, c.G[0] % n, c.G[1] % n):
        for s in (1, -1):
            d, P = far[1]
            group += [f"muladd {name} {h(0)} {h(s * t * pow(d, -1, n) % n)} {xy(P)}", f"muladd {name} {h(s * t * d % n)} {h(0)} {xy(P)}"]
            r = c.mul(t, c.G)[0] % n  # e = 0, R = +-[t]G
            ecdsa.append(f"verify {name} {xy(P)} 00 {h(r)}{h(s * r * d * pow(t, -1, n) % n)}")
    for x in range(-12, 24):  # r + n is next to p or to a power of two, and x(R) = r + n if that is taken for a field element
        for m in (c.p, 2 ** c.p.bit_length()):
            r, s, e = x + m - n, rnd(), rng.randbytes(40)
            for at in dict.fromkeys(((r + n) % c.p, x % c.p)):
                if R := c.lift(at, x & 1):
                    Q = c.mul(pow(r, -1, n), c.add(c.mul(s, R), c.mul(-c.bits2int(e), c.G)))
                    ecdsa.append(f"verify {name} {xy(Q)} {e.hex()} {h(r)}{h(s)}")
    # scalars for which a schedule selects a stored or separately computed result, and their relatives in other layouts:
    # flipping the bits of n above the places of the last summand makes the last addition a doubling
    own = selected(c) + [18, 102]
    special = len(own)
    own += [K + e for K in own for e in (-1, 1)]
    for spacing in (24, 32, 48, 64, 96, 128, 192) if c.size == 48 else (33, 44, 66, 88, 105, 131, 132, 174, 261):
        own += [n ^ sum(2**w - 1 << at + 1 for at in range(0, n.bit_length() - w - 1, spacing)) for w in range(2, 3 + 4 * min(scale, 2))]
    for i, K in enumerate(own):
        for k in dict.fromkeys(v for v in (K % n, -K % n, K % n + n) if v < top):
            group += [f"base {name} {h(k)}", f"mul {name} {h(k)} {xy(far[3][1])}"]
            if i < special:
                group += [f"ecdh {name} {h(k)} 04{xy(c.G)}", f"muladd {name} {h(k)} {h(rnd())} {xy(far[3][1])}", f"muladd {name} {h(rnd())} {h(k)} {xy(far[3][1])}"]
                ecdsa.append(f"sign {name} {h(far[2][0])} {h(k)} {bytes(range(48)).hex()}")
    # points with the same or the opposite y and another x
    for a in range(3, 3 + 16 * scale):
        x, y = A = c.mul(a, far[0][1])
        if (root := c.sqrt(12 - 3 * x * x)) is not None:
            for B in ((root - x) * pow(2, -1, c.p) % c.p, y), ((-root - x) * pow(2, -1, c.p) % c.p, c.p - y):
                b = rnd()
                group += [f"add {name} {xy(A)} {xy(B)}", f"muladd {name} {h(a * far[0][0] % n)} {h(b)} {xy(c.mul(pow(b, -1, n), B))}"]
    big = (n - 1, n, n + 1, top - 1, top - 2, top - n, 2 ** n.bit_length() - 1)
    arith += [f"sc {name} {f} {h(a)} {h(b)}" for f in ("add", "mul") for a in big for b in big]
    # numbers whose inversion takes many steps of a binary gcd
    for line in open(os.path.join(here, "slow_inputs.txt")):
        if line[0] != "#" and (len(line) > 100) == (c.size > 48):
            v = int(line, 16)
            arith += [f"fe {name} inv {h(v % c.p)}", f"sc {name} inv {h(v % n)}"]
            ecdsa.append(f"sign {name} {h(far[2][0])} {h(v % n)} {bytes(range(32)).hex()}")
    if c.size > 48:  # r at a point of order 5 or 7 of the twist; a multiple of R in the chain has x = -1
        rng, tw = random.Random(521), Curve("twist", c.p, -c.b % c.p, 2 * c.p + 2 - n, 0, 0)
        for m in (5, 7) * 4:
            T = None
            while not T:
                T = tw.lift(rng.randrange(c.p), 0)
                T = T and tw.mul(tw.n // m, T)
            ecdsa.append(f"verify {name} {xy(c.mul(rng.randrange(1, n), c.G))} {rng.randbytes(64).hex()} {h(-T[0] % c.p)}{h(rng.randrange(1, n))}")
        for w in range(2, 18, 2):
            u, v, e = rng.getrandbits(258) | 1, rng.getrandbits(258) | 1, rng.randbytes(64)
            R = c.mul(pow(v >> 10 * w | 1, -1, n), c.lift(c.p - 1, 0))
            s = R[0] * v * pow(u, -1, n) % n
            ecdsa.append(f"verify {name} {xy(c.mul(pow(R[0], -1, n), c.add(c.mul(s, R), c.mul(-c.bits2int(e), c.G))))} {e.hex()} {h(R[0] % n)}{h(s)}")
    # signatures on which the variable-time sums meet a doubling
    rng, sums, half = random.Random("fallbacks " + name), [], (n + 1) // 2
    for _ in range(2):
        x, y = (rng.randrange(n >> 18) << 16 for _ in range(2))
        sums += [(x + 1, y, (1 - x) * pow(y, -1, n)), (x, y + 1, x * pow(1 - y, -1, n))]  # lists of steps: the last one adds G to G, or Q to Q
        sums += [(b * d, b, d) for d in (1, half) for odd in (0, 1) for b in (rng.randrange(n >> 3) * 2 + odd,)]  # columns: the same digits for G or G / 2 and Q
        if c.size > 48:  # a comb of eight lanes joined by H = 2 H + A: H = A in the last lane
            a, b = rng.randrange(n), rng.randrange(1, n)
            A = half * sum(2 * (a + (2**528 - 1 - n) // 2 >> i & 1) - 1 << i for i in range(0, 528, 8))
            sums.append((a, b, (3 * A - a) * pow(b, -1, n)))
    for a, b, d in sums:
        Q, r = c.mul(d, c.G), c.mul(a + b * d, c.G)[0] % n
        group.append(f"muladd {name} {h(a % n)} {h(b)} {xy(Q)}")
        for v in (r, r ^ 1):  # the second is false, with the same sum
            s = v * pow(b, -1, n) % n
            ecdsa.append(f"verify {name} {xy(Q)} {as_digest(a * s % n).hex()} {h(v)}{h(s)}")
    return {"group": group, "ecdsa": ecdsa, "arith": arith}


if __name__ == "__main__":
    with multiprocessing.Pool() as pool:
        both = pool.starmap(questions, [(c, 1) for c in CURVES.values()])
        lines = pool.map(complete, list(dict.fromkeys(l for part in both[0] for q in both for l in q[part] if l[:3] != "fe ")), 8)
    text = "# written by gen_edge.py\n" + "".join(l for l in lines if l.split()[0] in FURTHER)
    have = {l for f in glob.glob(data + "/edge_*.txt") for l in open(f)}
    missing = [l for l in lines if l.split()[0] not in FURTHER and l not in have]
    if sys.argv[1:] != ["--check"]:
        open(here + "/further.txt", "w").write(text)
    print(len(lines), "cases,", len(missing), "not in", os.path.relpath(data))
    sys.exit(bool(missing) or text != open(here + "/further.txt").read())
