"""Arrays over the kernels of _lasting_modules_full.c. A residue modulo Q is three words on the last axis, and a signed integer of 128 bits is two."""
import ctypes
import hashlib
import subprocess
import tempfile
from pathlib import Path

import numpy as np

from _lasting_modules import DEG, PRIME, Q

with tempfile.TemporaryDirectory() as _folder:
    subprocess.run(["cc", "-O3", "-march=native", "-shared", "-fPIC", "-o", _folder + "/k.so", str(Path(__file__).with_suffix(".c")), "-lm"], check=True)
    C = ctypes.CDLL(_folder + "/k.so")
C.count_of.restype = ctypes.c_longlong
U, L = np.uint64, ctypes.c_long
at = lambda x: None if x is None else x.ctypes.data_as(ctypes.c_void_p)      # it keeps the array alive
tight = np.ascontiguousarray
HASHED = [0]


def digest(size, *parts):
    h = hashlib.shake_256()
    for p in parts:
        b = p if isinstance(p, bytes) else tight(p).tobytes() if isinstance(p, np.ndarray) else repr(p).encode()
        h.update(len(b).to_bytes(8, "little") + b)
        HASHED[0] += len(b) + 8
    return h.digest(size)


seed = lambda *label: np.frombuffer(digest(32, *label), U).copy()
words = lambda xs, n: np.array([[int(x) >> 64 * i & 2**64 - 1 for i in range(n)] for x in xs], U).reshape(-1, n)
fe = lambda xs: words([int(x) % Q for x in xs], 3)
ints = lambda x: np.array([int.from_bytes(r, "little") for r in tight(x).reshape(-1, 3).view("V24").reshape(-1).tolist()], object)
wide = lambda x: np.array([int.from_bytes(r, "little", signed=True) for r in tight(x).reshape(-1, 2).view("V16").reshape(-1).tolist()], object)
widen = lambda x: np.stack([x.astype(np.int64).view(U), (x.astype(np.int64) >> 63).view(U)], -1)
zeros = lambda *shape: np.zeros((*shape, 3), U)
square = lambda x: int(sum(v * v for v in wide(x)))


def two(name):
    def run(x, y):
        x, y = tight(x), tight(y)
        assert x.shape == y.shape
        o = np.empty_like(x)
        getattr(C, name)(at(x), at(y), at(o), L(x.size // x.shape[-1]))
        return o
    return run


add, sub, mul, wadd, wsub = map(two, ("v_add", "v_sub", "v_mul", "w_add", "w_sub"))


def one(name, x, shape, kind, *more):
    x = tight(x)
    o = np.empty(shape, kind)
    getattr(C, name)(at(x), *more, at(o), L(o.size // (shape[-1] if kind is U else 1)))
    return o


of = lambda x: one("v_of", x, (*x.shape[:-1], 3), U)
of64 = lambda x: one("v_of64", x.astype(np.int64), (*x.shape, 3), U)
cut = lambda x, c: one("v_cut", x, (*x.shape[:-1], 2), U, c)
read = lambda x, c, count: one("v_read", x, (*x.shape[:-1], 3), U, c, count)
real = lambda x: one("w_float", x, x.shape[:-1], np.float64)


def centre(x):
    x = tight(x)
    o = np.empty((*x.shape[:-1], 2), U)
    assert not C.v_centre(at(x), at(o), L(x.size // 3))
    return o


def rounded(x, c):
    x = tight(x)
    o, rest = np.empty(x.shape[:-1], np.int64), np.empty(x.shape[:-1])
    C.v_round(at(x), c, at(o), at(rest), L(o.size))
    return o, rest


def axpy(o, c, x):
    assert o.flags.c_contiguous and o.shape == x.shape
    C.v_axpy(at(fe([c])), at(tight(x)), at(o), L(o.size // 3))
    return o


def times(c, x): return axpy(np.zeros_like(x), c, x)


def dot(x, y):
    x, y, o = tight(x), tight(y), zeros(1)
    assert x.shape == y.shape
    C.v_dot(at(x), at(y), at(o), L(x.size // 3))
    return ints(o)[0]


def chain(spec, count, *label):
    o = np.empty((count, 2), U)
    C.d_chain(at(seed(*label)), spec[0], at(words([spec[1]], 2)), at(o), L(count))
    return o


def small(count, *label):
    o = np.empty(count, np.int64)
    C.d_small(at(seed(*label)), at(o), L(count))
    return o


def stream(o, sign, *label):
    C.d_stream(at(seed(*label)), sign, at(o), L(o.size // 3))
    return o


uniform = lambda count, *label: stream(zeros(count), 1, *label)
ROOT = next(y for y in (pow(a, (Q - 1) // 2048, Q) for a in range(2, 99)) if pow(y, 1024, Q) == Q - 1)


def powers(x, n, c=1):
    out = [c % Q]
    while len(out) < n:
        out.append(out[-1] * x % Q)
    return fe(out)


PSI = pow(ROOT, 4, Q)
UP, DOWN, TWIST, UNTWIST = powers(PSI * PSI, 256), powers(pow(PSI, -2, Q), 256), powers(PSI, 256), powers(pow(PSI, -1, Q), 256, pow(256, -1, Q))


def ntt(x, n, pw, before=None, after=None):
    x = np.array(x)
    C.v_ntt(at(x), L(x.size // 3 // n), n, at(pw), at(before), at(after))
    return x


forward = lambda x: ntt(x, 256, UP, before=TWIST)
backward = lambda x: ntt(x, 256, DOWN, after=UNTWIST)
flip = lambda x: np.concatenate([x[..., :1, :], sub(np.zeros_like(x[..., 1:, :]), x[..., :0:-1, :])], -2)      # const(u v) = <flip(u), v>


def matvec(B, turned, x):
    x = tight(x)
    o = np.empty_like(x)
    C.v_matvec(at(B), B.shape[0], turned, at(x), at(o), L(x.shape[0]))
    return o


def pairs(left, Y, X, right, a, b):
    a, b, o = np.array(a, np.int32), np.array(b, np.int32), zeros(len(a), DEG)
    keep = [None if x is None else tight(x) for x in (left, Y, X, right)]
    C.v_pairs(*map(at, keep), next(x for x in keep if x is not None).shape[1], at(a), at(b), L(len(a)), at(o))
    return o


class Signs:
    """The matrix of projections."""

    def __init__(p, width, *label):
        p.width, p.m = width, np.empty((256, width), np.int8)
        C.d_signs(at(seed(*label)), at(p.m), L(p.m.size))

    def on(p, x, parts):
        x, z = tight(x).reshape(-1, 2), np.empty((256, 2), U)
        C.p_project(at(p.m), L(p.width), at(x), L(len(x)), parts, at(z))
        return z

    def back(p, chi, n):
        g = zeros(n)
        C.p_back(at(p.m), L(p.width), at(tight(chi)), L(n), at(g))
        return g

    def gram(p, a, b):
        pack = lambda v: tight(np.packbits(np.pad(p.m[:, a:b] == v, ((0, 0), (0, -(b - a) % 64))), axis=1)).view(U)
        up, down, o = pack(1), pack(-1), np.empty((256, 256), np.int64)
        C.p_gram(at(up), at(down), L(up.shape[1]), at(o))
        return o


class Code:
    """Points and places of a matrix of length k. They are cosets of a subgroup of order h, k / h for the points and 8k / h for the places."""

    def __init__(c, k, t):
        c.k, c.t, c.h = k, t, min(k, 2048)
        w = pow(ROOT, 2048 // c.h, Q)
        c.pw, c.back, c.shift = powers(w, c.h), powers(pow(w, -1, Q), c.h), [pow(3, i + 1, Q) for i in range(9 * k // c.h)]
        c.top, c.first = [pow(g, c.h, Q) for g in c.shift], k // c.h
        assert len(set(c.top)) == len(c.top)
        c.up, c.down = [powers(g, c.h) for g in c.shift], [powers(pow(g, -1, Q), c.h, pow(c.h, -1, Q)) for g in c.shift]

    def fit(c, v, first):
        """Coefficients, in blocks of h, from values on the cosets that start at this number. v: (lines, cosets, h)."""
        n = v.shape[1]
        part = [ntt(v[:, j], c.h, c.back, after=c.down[first + j]) for j in range(n)]
        out, tops = zeros(*v.shape[:3]), c.top[first:first + n]
        for j, x in enumerate(tops):      # the coefficients of the polynomial that is 1 at x and 0 at the other tops
            poly, den = [1], 1
            for y in tops[:j] + tops[j + 1:]:
                poly, den = [(a - y * b) % Q for a, b in zip([0] + poly, poly + [0])], den * (x - y) % Q
            for e, a in enumerate(poly):
                out[:, e] = axpy(tight(out[:, e]), a * pow(den, -1, Q), part[j])
        return out

    def value(c, f, j):
        """Values on coset number j."""
        x = tight(f[:, 0]).copy()
        for e in range(1, f.shape[1]):
            axpy(x, pow(c.top[j], e, Q), tight(f[:, e]))
        return ntt(x, c.h, c.pw, before=c.up[j])

    def places(c, f): return np.concatenate([c.value(f, j) for j in range(c.first, len(c.top))], 1)
    def spread(c, weights): return c.places(c.lines(weights, zeros))
    def total(c, f): return sum(c.h * int(a) * pow(x, e, Q) for x in c.top[:c.first] for e, a in enumerate(ints(f[0, :, 0]))) % Q

    def lines(c, v, spare):
        """Values in lines of k - t, with the spare residues at the last t points."""
        n = -(-len(v) // (c.k - c.t))
        x = np.concatenate([v, zeros(n * (c.k - c.t) - len(v))]).reshape(n, -1, 3)
        return c.fit(np.concatenate([x, spare(n * c.t).reshape(n, c.t, 3)], 1).reshape(n, c.first, c.h, 3), 0)


def tree(leaves, name):
    levels = [leaves]
    while len(levels[-1]) > 1:
        x = levels[-1]
        levels.append([digest(64, name, len(levels), i, x[2 * i] + x[2 * i + 1]) for i in range(len(x) // 2)])
    return levels


def climb(known, depth, name, sibling):
    """The root from the opened leaves. sibling(level, index) gives a node that they do not fix."""
    for level in range(depth):
        known = {i: digest(64, name, level + 1, i, b"".join(known[j] if j in known else sibling(level, j) for j in (2 * i, 2 * i + 1))) for i in sorted({j // 2 for j in known})}
    return known[0]


def pack(v):
    v = tight(v)
    o = np.empty((v.shape[1], (v.shape[0] * 33 + 1) // 2 + 1), np.uint8)
    flat = np.empty(o.size, np.uint8)
    C.m_pack(at(v), L(v.shape[0]), L(v.shape[1]), at(flat))
    return flat[:v.shape[1] * (o.shape[1] - 1)].reshape(v.shape[1], -1)


class Matrix:
    """A commitment to values, with its answer and its opening."""

    def __init__(m, code, values, name, secret):
        m.c, m.name, k = code, name, code.k
        m.f = code.lines(values, lambda n: uniform(n, secret, "spare"))
        m.m0, m.m1 = uniform(k, secret, "m0").reshape(1, -1, code.h, 3), uniform(2 * k, secret, "m1").reshape(1, -1, code.h, 3)
        m.m1[0, -1, -1] = 0
        m.m1[0, 0, 0] = fe([ints(m.m1[0, 0, 0])[0] - code.total(m.m1) * pow(k, -1, Q)])[0]
        m.v = np.concatenate([code.places(m.f), code.places(m.m0), code.places(m.m1)])
        m.salt, raw = [digest(32, secret, "salt", i) for i in range(8 * k)], pack(m.v)
        m.levels = tree([digest(64, name, i, m.salt[i], raw[i]) for i in range(8 * k)], name)
        m.root = m.levels[-1][0]

    def answer(m, gamma, w):
        """w holds the polynomials of the weights at all places."""
        c, q0, n = m.c, m.m0.copy(), 2 * m.c.first
        for g, line in zip(gamma, m.f):
            axpy(q0, g, line[None])
        y = tight(m.v[-1, :n * c.h]).copy()
        for a, b in zip(w, m.v):
            C.v_fma(at(a), at(b), at(y), L(n * c.h))
        q1 = c.fit(y.reshape(1, n, c.h, 3), c.first).reshape(-1, 3)
        assert not q1[-1].any()
        return q0.reshape(-1, 3), q1[:-1]

    def open(m, places):
        nodes = {}
        climb({i: m.levels[0][i] for i in places}, len(m.levels) - 1, m.name, lambda level, j: nodes.setdefault((level, j), m.levels[level][j]))
        return tight(m.v[:, places]), [m.salt[i] for i in places], list(nodes.values())


def sum_fits(code, answer, claimed): return code.total(np.concatenate([answer[1], zeros(1)]).reshape(1, -1, code.h, 3)) == claimed % Q


def places_fit(code, name, root, gamma, w, answer, places, opening):
    """The tests on the opened places: the paths, and then both formulas."""
    v, salts, nodes = opening
    left, raw = iter(nodes), pack(v)
    if climb({i: digest(64, name, i, s, x) for i, s, x in zip(places, salts, raw)}, (8 * code.k).bit_length() - 1, name, lambda *_: next(left)) != root:
        return "path"
    q0, q1 = (code.places(np.concatenate([x, zeros(-len(x) % code.h)]).reshape(1, -1, code.h, 3))[0, places] for x in answer)
    a, b = tight(v[-2]).copy(), tight(v[-1]).copy()
    for g, x, y in zip(gamma, v, w[:, places]):
        axpy(a, g, x)
        b = add(b, mul(x, y))
    return "first formula" if (a != q0).any() else "second formula" if (b != q1).any() else None


def pick(n, t, *label):
    out, i = [], 0
    while len(out) < t:
        x, i = int.from_bytes(digest(4, *label, i), "little") % n, i + 1
        out += [x] * (x not in out)
    return sorted(out)
