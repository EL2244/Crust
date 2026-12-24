"""Profiles for large_engine_inputs.py: rings, domains, aims, codes, the mix, and tests of rows A2, A3, A5, A6 and A9 in proofs/seed-engine-large.md.

Rings: E (bits, points in GF(256)), R (values modulo 16, points in GR(16, 8)) and F (residues). A profile and a program are plain data, which each party forms or tests itself.
"""
from functools import lru_cache

import numpy as np

from _large import blocks
from _large_engine import Geo, Ring, echelon, mm, Q
from _large_forms import BIG, KK, ORDER, RINGS as OLD, Big, gpow

N4 = 4
R16 = Ring("R", 1 << N4); R16.e, R16.my = 3, [1, 1, 0]      # y^3 + y + 1 stays irreducible over GF(256)
R16.eps = np.zeros((8, 3, 8), np.int64); R16.eps[:, 0, :] = R16.dual.T


class Flat(Big):
    """The check ring over GR(16, 8), on 24 coordinates."""

    def __init__(s, R):
        s.R, s.bin, s.e, s.w, I = R, False, 24, 8, np.eye(24, dtype=np.int64).reshape(24, 3, 8)
        s.T = R.lm(I[:, None], I[None]).reshape(576, 24).astype(np.float32)
        s.one, s.eps = s.up(R.one), s.pack(R.eps)

    def pack(s, x): return x.reshape(x.shape[:-2] + (24,)) % 16
    def bits(s, a): return a.reshape(a.shape[:-1] + (3, 8))
    def rnd(s, shape, *label): return s.R.rnd(tuple(shape) + (24,), *label)
    def lm(s, a, b): x = a[..., :, None] * b[..., None, :] % 16; return (x.reshape(x.shape[:-2] + (576,)).astype(np.float32) @ s.T).astype(np.int64) % 16
    def inv(s, a): return s.power(a, (2 ** 24 - 1) * 8 - 1)


RINGS, BIGS = dict(E=OLD["E"], F=OLD["F"], R=R16), dict(E=BIG["E"], F=BIG["F"], R=Flat(R16))
BENT = Ring("E", 2); BENT.OUT = BENT.OUT.copy(); BENT.OUT[:, 0] = (BENT.OUT[:, 0] + BENT.off[:, 0]) % 2      # reads in(x) rightly, and products not
SUMS = (Q, 23, 2, 30)      # modulus, bits of N, sums, bits of a quotient
GAMMA = [(1 << u) - (1 << u - 10 if u >= 10 else 0) for u in range(23)]
I = lambda n: np.eye(n, dtype=np.int64)


class Profile(dict):
    """Terms that a caller gives. A play may give faulty ones."""

    def __init__(s, **a):
        super().__init__(M=7, f=2, K=2, ids=tuple("abcdefg"), moved=(), bent=False, info=(), xs=None, ys=None, dealers=None, cols=(), forms="abcd", end="blind", dealer="D", rules=(), power=1, kb=SUMS[3])
        s.update(a); M, f = s["M"], s["f"]
        s["xs"], s["ys"], s["dealers"] = s["xs"] or tuple(range(M - f)), s["ys"] or tuple(range(M - f, M)), s["dealers"] or tuple(range(M))
        s.M, s.f, s.K, s.D, s.shape = M, f, s["K"], f + s["K"] - 1, (M, f, s["K"], s["moved"], s["bent"])

    def G(s, r): return geo(r, *s.shape)
    def ring(s, r): return s.G(r).R
    def base(s, r, dom, single): return domain(r, dom, single, s.shape)[0]
    def dual(s, r, dom, single): return domain(r, dom, single, s.shape)[1]
    def off(s, r, dom, single): return domain(r, dom, single, s.shape)[2]
    def system(s, r, kind, p): return system(r, kind, p, s.shape, dict(s["info"]).get((r, kind, p)))
    def mix(s, r): return mix(r, s["xs"], s["ys"])
    def vals(s, r, dom, single, x): return np.einsum("...sw,vsw->...v", s.G(r).slots(x).reshape(x.shape[:-2] + (s.K, -1)), s.dual(r, dom, single)) % RINGS[r].mod
    def over(s, r, panel): return over(r, tuple(panel), s.shape)

    def In(s, r, slots, single=False):
        """The points of the public wire with these slots. A single wire takes a constant."""
        g = s.G(r); slots = np.atleast_2d(slots) % g.R.mod
        return np.tile(slots[:, None], (1, s.M, 1)) if single else mm(slots, g.through(s.K, ()), g.R.mod).reshape(-1, s.M, g.R.w)


@lru_cache(None)
def geo(r, M, f, K, moved, bent):
    g = Geo(BENT if bent and r == "E" else RINGS[r], M, f, K)
    for j, at in moved if r == "F" else ():
        g.p[j] = at % Q; g.L = g.R.lagrange(g.p, g.a); g.read = g.R.big(g.L)
    return g


@lru_cache(None)
def over(r, panel, shape): g = geo(r, *shape); return g.R.lagrange(g.p[list(panel)], g.a)


@lru_cache(None)
def domain(r, dom, single, shape):
    """A basis of the domain on the slots, the maps that read its coordinates, and the rows of the domain."""
    g = geo(r, *shape); R, n = g.R, 1 if single else g.k
    B = dict(lanes=np.kron(I(n), R.IN), whole=I(n * R.w), plain=np.kron(I(n), R.one[None]), equal=np.tile(R.one, n)[None], same=np.tile(I(R.w), n))[dom]
    U = dict(lanes=np.kron(I(n), R.OUT.T), whole=B, plain=B, equal=I(n * R.w)[:1], same=I(n * R.w)[:R.w])[dom]
    wide = lambda A: np.c_[A, np.zeros((len(A), (g.k - n) * R.w), np.int64)].reshape(len(A), g.k, R.w) % R.mod
    return B, wide(U), wide(echelon(np.c_[B.T, I(n * R.w)], R.mod, range(len(B)))[0][len(B):, len(B):])


def aims(r, name, shape):
    """The wires of a bundle: the map from the slots of the cover, the domain, and whether the wire is single."""
    g = geo(r, *shape); l, m = g.R.l, g.R.mod
    if name == "cut": return [(mm(g.out[:, l * s:l * s + l], g.R.IN, m), "lanes", True) for s in range(g.k)]
    if name == "one": return [(mm(g.out[:, :l], g.R.IN, m), "lanes", True)]
    if name == "copy": return [(mm(g.out[:, :1], np.tile(g.R.one, g.k)[None], m), "equal", False)]
    if name == "half": return [(mm(g.out[:, :l], g.inn[:l], m), "lanes", False)]
    if name == "stray": return [(mm(g.out, g.inn, m), "equal", False)]
    return [(mm(g.out[:, np.roll(np.arange(g.V), int(name == "turn"))], g.inn, m), "lanes", False)]


@lru_cache(None)
def code(r, kind, shape):
    g = geo(r, *shape)
    if kind[0] == "src":
        B, T = domain(r, kind[1], kind[2], shape)[0], g.through(*g.free(kind[2]))
        return np.r_[mm(B, T[:B.shape[1]], g.R.mod), T[B.shape[1]:]]
    return g.code("cover whole" if kind[1] else "cover") if kind[0] == "zero" else g.code("bundle", [(A, single) for A, _, single in aims(r, kind[1], shape)])


@lru_cache(None)
def system(r, kind, p, shape, info):
    """The word of dealer p as a function of the streams on I_p, the owner of each column, the columns that it lists, and the parity check on the columns in use."""
    g, G = geo(r, *shape), code(r, kind, shape)
    if info is None:
        S, piv, who = g.systematic(kind, G, p)
    else:
        S, piv = echelon(G, g.R.mod, info); S, who = S[:len(piv)], np.arange(G.shape[1]) // g.R.w % g.M
    left = np.array([c for c in range(len(who)) if who[c] != p and c not in piv], int)
    use = np.array(sorted(set(piv) | set(left.tolist())), int)
    Hc = np.zeros((len(left), len(who)), np.int64); Hc[np.arange(len(left)), left] = 1; Hc[:, piv] = -S[:, left].T % g.R.mod
    return S, list(piv), who, left, use, Hc[:, use]


@lru_cache(None)
def mix(r, xs, ys):
    B = RINGS["E" if r != "F" else r]
    return np.c_[I(len(xs) * B.w), np.block([[B.mat(B.inv((B.at(x) - B.at(y)) % B.mod)) for y in ys] for x in xs])]


def table_a(s, pf):
    """The tests on a profile."""
    R = pf.ring("E"); vs = np.array([[v >> i & 1 for i in range(4)] for v in range(16)])
    rank = lambda r, kind, cols: len(echelon(code(r, kind, pf.shape), RINGS[r].mod, cols)[1]) == len(cols) == len(code(r, kind, pf.shape))
    s.need(degree=pf.K >= 2 and pf.M >= 2 * pf.D + 1,
           slots_apart=all(len({tuple(x) for x in np.r_[pf.G(r).a, pf.G(r).p]}) == pf.M + pf.K for r in "EF"),
           embedding=(R.mul((vs @ R.IN % 2)[:, None], (vs @ R.IN % 2)[None]) @ R.OUT % 2 == vs[:, None] * vs[None]).all(),
           order_of_w=all((gpow([pf["power"] * (ORDER // t) % ORDER])[0] != KK.one).any() for t in (3, 5, 7, 13, 17, 19, 37, 73, 109, 241, 433, 38737)),
           width_of_quotients=pf["kb"] in (SUMS[3], 43),      # 43 bits are those of the text
           information_sets=all(rank(r, kind, cols) for (r, kind, p), cols in pf["info"]),
           points_of_the_mix=len(set(pf["xs"] + pf["ys"])) == len(pf["xs"] + pf["ys"]),
           rows_of_the_mix=len(pf["ys"]) == pf.f,
           dealers_of_the_mix=len(set(pf["dealers"])) == len(pf["dealers"]) == len(pf["xs"] + pf["ys"]))
