"""Sizes, rows, the relation and the test of shortness for glaze_lean_inputs.py (proofs/glaze-lean.md, sections 2 and 3), at a small size.

The prime has 31 bits, the ring has degree 64 and a direction 65 entries. One cut bears halves, and two cuts bear denominators up to 7.
"""
import os
import re
from math import erf, exp, isqrt, log, sqrt
from types import SimpleNamespace as NS

from _inputs_kit import *

P, I8 = 15 * 2 ** 27 + 1, np.int64      # K = F_P[X]/(X^2 - 11)
NR, DIM, TAU, SPREAD, R, LINK, TIE, COMBOS, DEG = 64, 65, 25, 22, 130, 4, 2, 3, 3
LN2 = P // 40
NAT = LN2 / log(2)
LOW, HIGH = np.array([72, 120, 128, 136]), np.array([121, 129, 137, 200])      # four shells of the radius, in sixteenths
WIDE, CHAIN = int(3.5 * NAT), 5
text = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../proofs/glaze-lean.md")).read()
TRUE = [int(x) for x in re.search(r"\x60{3}text\n(.*?)\x60{3}", text, re.S).group(1).split()]
COMBS = {64: np.array([x * LN2 // (3 * 2 ** 37) for x in TRUE]), 4: np.array([round(log(1 / (1 - (j + .5) / 8)) * NAT) for j in range(4)] * 16)}
PSI = pow(31, (P - 1) // 128, P)
ROOTS = np.array([[pow(PSI, (2 * j + 1) * t % 128, P) for t in range(NR)] for j in range(NR)], I8)      # row 63 - j is the inverse of row j
HAT = (ROOTS[:32, :32] + np.concatenate([np.zeros((32, 1), I8), ROOTS[:31:-1, 1:32]], 1)) % P      # kappa_0..31 to its values at 32 roots
inv = lambda x: pow(int(x) % P, -1, P)
cent = lambda x: (np.asarray(x, I8) + P // 2) % P - P // 2


def kmul(a, b): return np.stack([(a[..., 0] * b[..., 0] + 11 * (a[..., 1] * b[..., 1] % P)) % P, (a[..., 0] * b[..., 1] % P + a[..., 1] * b[..., 0] % P) % P], -1)
def lift(x): return np.stack([np.asarray(x, I8) % P, np.zeros(np.shape(x), I8)], -1)
def scal(c, x): return np.asarray(c, I8).reshape(np.shape(c) + (1,) * (x.ndim - np.ndim(c))) % P * x % P


def lin(M, x):
    """M x modulo P, on the first axis of x."""
    M, y = np.asarray(M, I8) % P, np.asarray(x, I8).reshape(len(x), -1) % P
    return ((M @ (y >> 16) % P << 16) + M @ (y & 65535)).reshape(M.shape[:-1] + np.shape(x)[1:]) % P


def below(count, *name):
    x = np.frombuffer(flow(8 * count, "below", name), np.uint64)
    return (x % np.uint64(P)).astype(I8)


def residues(x, *shape): return isinstance(x, np.ndarray) and x.shape == shape and x.dtype == I8 and bool(((0 <= x) & (x < P)).all())
def full(k): return np.concatenate([k, [0], -k[:0:-1]])      # the 64 coefficients of a self-adjoint element
def negacyclic(c): return np.array([np.concatenate([-c[NR - t:], c[:NR - t]]) for t in range(NR)]).T
TWIST = np.exp(1j * np.pi * np.arange(NR) / NR)
def values(x): return np.fft.ifft(x * TWIST) * NR
def admissible(c): return ((abs(values(c)) ** 2 - TAU) ** 2).mean() <= SPREAD ** 2


class Range:
    """A sum of weighted bits or balanced digits of radix 3, and an offset."""

    def __init__(g, w, off, trit): g.w, g.off, g.trit, g.n = np.array(w, I8), off, trit, len(w)

    def split(g, v):
        v -= g.off
        if not g.trit:
            out = []
            for w in g.w:
                out.append(int(v >= w))
                v -= w * out[-1]
            return out if v == 0 else None
        for top in (0, 1, -1):
            x, out = v - top * int(g.w[-1]), []
            for _ in g.w[:-1]:
                out.append((x + 1) % 3 - 1)
                x = (x - out[-1]) // 3
            if x == 0:
                return out + [top]


def bits(top, off=0): return Range([(top + 2 ** i) // 2 ** (i + 1) for i in range(top.bit_length())], off, False)
def trits(n, zero=False, last=None): return Range([3 ** i for i in range(n - 1)] + [last or 3 ** (n - 1)], 3 ** n // 2 * zero, True)


@functools.lru_cache(None)
def gauss(s):
    x = np.arange(-6 * s, 6 * s + 1)
    p = np.exp(-x * x / (2 * s * s))
    return x, np.floor(np.cumsum(p / p.sum()) * 2 ** 16)[:-1]


@functools.lru_cache(None)
def make(form, link=4, comb=64, B=300, level=2000, K=6, ring=False, wide=()):
    """The numbers that a row fixes. wide names the ranges that a build has left at their plain top weight, or with more digits."""
    r = NS(form=form, link=link, comb=comb, B=B, level=int(level * NAT / 1000), K=K, ring=ring, name=(form, link, comb, B, level, K, ring), hash=form in ("hash", "own"))
    r.D1, r.split, r.m0 = (1797, 1, 5) if r.hash else (243, 8, 5)
    r.D = r.D1 * r.split
    r.S = r.D * NAT / 2 ** 20 / r.m0
    r.b, r.far = int(r.S * B / 1000), (r.level + WIDE // 2 + P // 2) % P
    r.half = round((r.b / r.S) ** 2 / 2 * NAT)
    r.m, r.s, r.g, r.M, r.dmax = (10, 16, 4, 6, 2) if r.hash else (6, 32, 3, 2, 7)
    r.sigma = r.g * r.s * R
    if r.hash:
        n1 = 2 ** 19 if "cut" in wide else 272200
        r.range = dict(gap=bits(2047), rlo=bits(127), rhi=bits(127), sg=bits(8191), x=bits(16383), x2=bits(16383), n1=bits(2 * n1 - ("cut" in wide), -n1), n0=bits(1796, -898), sl=bits(2 ** 21 - 1, -2 ** 20))
        r.slack, r.krange = 2 ** 20, (trits(8), trits(4))
        parts = [("khat", 32), ("nu", TIE), ("a", DIM), ("j", 1), ("E", link), ("mu", LINK), ("y", r.m), ("H", 4)] + [(k, x.n) for k, x in r.range.items()] + [("phi", 32), ("whole", 4)]
    else:
        r.range = dict(gap=trits(7, True), rlo=trits(4, True), rhi=trits(4, True), sg=trits(9, True), x=trits(9, True), x2=trits(9, True), n1=trits(14 if "cut" in wide else 13), n0=trits(5), n2=trits(10), n0b=trits(7),
                       sl=trits(14, last=None if "slack" in wide else 100000))
        r.slack, r.krange = 3 ** 13 // 2 + 100000, (trits(7, True), trits(4))
        parts = [("kd", 7 + 31 * 4), ("a", DIM), ("j", 2), ("E", link), ("mu", LINK), ("y", r.m), ("e", 1)] + [(k, x.n) for k, x in r.range.items()]
    ends = np.cumsum([0] + [n for _, n in parts])
    r.at = {k: slice(a, b) for (k, _), a, b in zip(parts, ends, ends[1:])}
    r.n0, r.n1, r.n2 = r.at["a"].start, r.at["y"].start, ends[-1]      # the leaf is n0 to n1, and the later entries n1 to n2
    r.nd = r.m + (not r.hash)
    k0, kt = r.krange
    r.kw = np.zeros((32, k0.n + 31 * kt.n), I8)
    r.kw[0, :k0.n] = k0.w
    for t in range(1, 32):
        r.kw[t, k0.n + (t - 1) * kt.n:k0.n + t * kt.n] = kt.w
    r.koff = np.array([k0.off] + [0] * 31)
    return r


def digits(row, kappa):
    out = [g.split(int(x)) for g, x in zip([row.krange[0]] + [row.krange[1]] * 31, cent(kappa))]
    return None if None in out else np.concatenate(out)


def key_check(rest, row):
    """The first condition of the key check, on the scale of the row. A rest is given by the real coefficients of its element."""
    kappa = np.rint(rest * row.S).astype(I8)
    kappa[1:] = np.clip(kappa[1:], -40, 40)
    kappa[0] += int(np.ceil((values(full(rest * row.S)) - values(full(kappa))).real.max())) + 1
    sq = values(full(kappa)).real ** 2
    return kappa if TAU * sq.mean() + SPREAD * sq.std() <= row.b ** 2 and digits(row, kappa) is not None else None


@functools.lru_cache(4096)
def turn(toss, i, k):
    """The rotation of member i and attempt k at 9 bits, the coins u and the shift."""
    r = np.random.default_rng(list(flow(16, "turn", toss, i, k)))
    q, t = np.linalg.qr(r.standard_normal((DIM, DIM)))
    return np.floor(q * np.sign(np.diag(t)) * 512 + r.random((DIM, DIM))).astype(I8), r.integers(0, 8, (DIM, DIM)), int(r.integers(4))


def cuts(row, O, u): return (O,) if row.hash else ((O + u) // 8, O - 8 * ((O + u) // 8))


def matrix(row, prefix, d, m=None):
    x, table = gauss(row.s)
    m = row.m if m is None else m
    return x[np.searchsorted(table, np.frombuffer(hashlib.shake_256(prefix + np.asarray(d, I8).tobytes()).digest(2 * m * DIM), np.uint16), "right")].reshape(m, DIM)


def bound(row, m=None): return 441 * (row.m if m is None else m) * row.sigma ** 2 // 400


def inner(row, kap, c, mats, a):
    """From kappa (its values at the roots in the hash-based form) to the integer root and the inner products of the cuts, as centred residues."""
    f = [lin(M, a) for M in mats]
    if row.hash:
        cz = lin(ROOTS, c)
        cc = cz[:32] * cz[:31:-1] % P * inv(32) % P
        norm, fz = int((cc * (kap * kap % P) % P).sum() % P), lin(ROOTS, f[0][:NR])
        phi = (cz[:32] * fz[:31:-1] % P + cz[:31:-1] * fz[:32] % P) * inv(64) % P
        part = [int((kap * phi % P).sum())]
    else:
        kc, phi = lin(negacyclic(c), full(cent(kap))), None
        norm, part = int((kc * kc % P).sum() % P), [int((kc * x[:NR] % P).sum()) for x in f]
    room = (row.b ** 2 - norm) % P
    sg = isqrt(room)
    return room, sg, [int(cent((x + sg * int(y[NR])) % P)) for x, y in zip(part, f)], phi, int(f[0][NR])


def near(x, D): return (2 * x + D) // (2 * D)


def later(row, kap, leaf, c, mats, shift, radius, slack, n1=None):
    """The later entries but y and e, and the proved score. None if a range is missed. n1: a value that a cheater puts in place of the true one."""
    a, j = leaf[:DIM], int(leaf[DIM]) if row.hash else int(leaf[DIM] + 2 * leaf[DIM + 1])
    room, sg, ip, phi, last = inner(row, kap, c, mats, a)
    shell, true = (j + shift) % 4, near(ip[0], row.D1)
    n1 = true if n1 is None else n1
    v = dict(gap=(R * R - int((a * a % P).sum())) % P, rlo=radius - LOW[shell], rhi=HIGH[shell] - radius, sg=sg, x=room - sg * sg, x2=2 * sg - room + sg * sg, n1=n1, n0=ip[0] - row.D1 * true, sl=slack)
    n2 = 0 if row.hash else near(ip[1], row.D)
    row.hash or v.update(n2=n2, n0b=ip[1] - row.D * n2)
    out = {k: g.split(int(v[k])) for k, g in row.range.items()}
    if None in out.values() or not 0 <= j < 4:
        return None
    out["n0"][int(np.argmin(row.range["n0"].w))] += row.D1 * (true - n1)
    w = [np.eye(4, dtype=I8)[shell]] * row.hash + list(out.values()) + ([phi, [sg, last, radius, n1]] if row.hash else [])
    return np.concatenate(w) % P, -row.half - row.m0 * radius * (n1 + n2) + slack


def relation(row, pub, w, one, off=()):
    """The values of all constraints, each made homogeneous by one. w has the shape (places, points, 2). off names constraints that are left out."""
    at, two = lambda k: w[row.at[k]], kmul(one, one)
    dot = lambda x, y: kmul(x, y).sum(0) % P
    con = lambda c: scal(np.asarray(c), np.broadcast_to(one, np.shape(c) + one.shape))
    val = {k: (lin(g.w, at(k)) + con(g.off)) % P for k, g in row.range.items()}
    d1, d2, d3, a = [], [], [], at("a")
    small = [at(k) for k in row.range if not (k == "n0" and "digits" in off)]
    f = [lin(M, a) for M in pub["mats"]]
    d2.append(dot(a, a) + kmul(val["gap"] - con(R * R), one))
    shifted = lambda table: table[(np.arange(4) + pub["shift"]) % 4]
    if row.hash:
        b, H, (sg, last, rad, n1) = np.concatenate(small + [at("H")]), at("H"), at("whole")
        d2 += list(kmul(b, b - one))
        cz, fz, kap = lin(ROOTS, pub["c"]), lin(ROOTS, f[0][:NR]), at("khat")
        d1 += [H.sum(0) - one, lin((np.arange(4) - pub["shift"]) % 4, H) - at("j")[0], rad - lin(LOW, H) - val["rlo"], lin(HIGH, H) - rad - val["rhi"], sg - val["sg"], last - f[0][NR], n1 - val["n1"]]
        d1 += list(scal(inv(64), scal(cz[:32], fz[:31:-1]) + scal(cz[:31:-1], fz[:32])) - at("phi"))
        norm, part = dot(scal(cz[:32] * cz[:31:-1] % P * inv(32) % P, kap), kap), [dot(kap, at("phi")) + kmul(sg, last)]
        d1 += [] if "tie" in off else list(at("nu") + lin(pub["Y"], kap) - con(pub["t"]))
        d1 += list(at("y")[:len(pub["z"])] + lin(pub["G"], a) - con(pub["z"]))
        score = kmul(kmul(rad, n1), one)
    else:
        b, j, e = np.concatenate(small + [at("kd")]), at("j"), at("e")[0]
        d3 += list(kmul(b, kmul(b, b) - two))
        d2 += list(kmul(j, j - one)) + ([] if "sign" in off else [kmul(e, e) - two])
        kap, sg = lin(row.kw, at("kd")) + con(row.koff), val["sg"]
        kc = lin(negacyclic(pub["c"]), np.concatenate([kap, 0 * kap[:1], -kap[:0:-1]]))
        pick = np.stack([kmul(j[0] if t & 1 else one - j[0], j[1] if t & 2 else one - j[1]) for t in range(4)])
        lo = lin(shifted(LOW), pick)
        d2.append(lin(shifted(HIGH), pick) - lo - kmul(val["rlo"] + val["rhi"], one))
        norm, part = dot(kc, kc), [dot(kc, x[:NR]) + kmul(sg, x[NR]) for x in f]
        d2.append(part[1] - kmul(scal(row.D, val["n2"]) + val["n0b"], one))
        d2 += list(kmul(at("y")[:len(pub["z"])] - con(pub["z"]), one) + kmul(lin(pub["G"], a), e))
        score = kmul((lo + kmul(val["rlo"], one)) % P, (val["n1"] + val["n2"]) % P)
    d2 += [norm + kmul(sg, sg) + kmul(val["x"] - con(row.b ** 2), one), part[0] - kmul(scal(row.D1, val["n1"]) + val["n0"], one)]
    d1.append(2 * sg - val["x"] - val["x2"])
    d1 += list(at("mu") + lin(pub["lam"].T, at("E")) - con(pub["share"]))
    d3.append(scal(row.m0, score) + kmul((con(pub["o"] + row.half) - at("E")[pub["place"]] - val["sl"]) % P, two))      # the last constraint is the score
    return np.concatenate([kmul(np.array(d1) % P, two), kmul(np.array(d2) % P, one), np.array(d3) % P])


def key_relation(row, w, Y, t):
    """The key block: nu, then the digits of kappa."""
    nu, d = w[:TIE], w[TIE:]
    return np.concatenate([(d * d % P * d - d) % P, (nu + lin(Y, lin(HAT, lin(row.kw, d) + row.koff)) - t) % P])


ONE = lift(np.ones(1, I8))
def plainly(row, pub, w, off=()): return relation(row, pub, lift(w)[:, None], ONE, off)[:, 0, 0]


def short(row, a):
    """The rational vector behind residues, as numerators and denominator, or None."""
    for d in range(1, row.dmax + 1):
        x = cent(d * a % P)
        if (x.astype(float) ** 2).sum() < P:
            return x, d


def keep(row, y, v, e, coin, reject=True):
    """Step 3 of the test, in floating point."""
    z = y + e * v
    s2 = 2.0 * row.sigma ** 2
    ratio = exp(min(((y * y).sum() - (z * z).sum()) / s2, 50)) if row.hash else exp((v * v).sum() / s2) / np.cosh(2 * (z * v).sum() / s2)
    return (coin < ratio / row.M or not reject) and (z * z).sum() <= bound(row) and abs(z).max() <= 4 * row.sigma
