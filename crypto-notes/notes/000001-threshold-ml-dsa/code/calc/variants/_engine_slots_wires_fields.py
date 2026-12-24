"""Fields, layouts and programs for engine_slots_wires.py. E = GF(32), K = GF(2^20), and L = K tensor E as five elements of K."""
import functools
from itertools import combinations

from _inputs_kit import flow
from _seed_packed import DUAL, EI, EM, IN, OFF, OUT, THETA, TR, at, eprod, reduce, solve, weight, xor as xs

ORD = (1 << 20) - 1
EXP, LOG, _v = [0] * (2 * ORD), [0] * (ORD + 1), 1
for _i in range(ORD):
    EXP[_i] = EXP[_i + ORD] = _v
    LOG[_v] = _i
    _v = _v << 1 ^ (0x100009 if _v >> 19 else 0)
assert _v == 1 and LOG[1] == 0


def km(a, b): return EXP[LOG[a] + LOG[b]] if a and b else 0
def ki(a): return EXP[ORD - LOG[a]]


_z = next(z for e in range(1, 31) for z in [EXP[ORD // 31 * e]] if EXP[LOG[z] * 5 % ORD] ^ km(z, z) ^ 1 == 0)
UP = [xs(EXP[LOG[_z] * i % ORD] for i in range(5) if e >> i & 1) for e in range(32)]
ke = lambda e, k: km(UP[e], k)
kprod = lambda v: functools.reduce(km, v, 1)
ZERO, ONE = (0,) * 5, (1, 0, 0, 0, 0)
ladd = lambda a, b: tuple(x ^ y for x, y in zip(a, b))
lsum = lambda v: tuple(xs(c) for c in zip(ZERO, *v))
ltensor = lambda k, e: tuple(k if e >> i & 1 else 0 for i in range(5))
lk = lambda k, a: tuple(km(k, x) for x in a)
_ROW = [[[i for i in range(5) if EM[e][1 << i] >> t & 1] for t in range(5)] for e in range(32)]
le = lambda e, a: tuple(xs(a[i] for i in r) for r in _ROW[e])
trace = lambda a: xs(a[i] for i in range(5) if TR[1 << i])
whole = lambda pts: xs(km(UP[e], 1 << i) for i, e in enumerate(pts))                       # four points of E give a point of K
tensor = lambda pts: tuple(sum((e >> t & 1) << i for i, e in enumerate(pts)) for t in range(5))      # twenty give a point of L


def lmul(a, b):
    w = [0] * 9
    for i in range(5):
        if a[i]:
            for j in range(5):
                w[i + j] ^= km(a[i], b[j])
    for i in (8, 7, 6, 5):
        w[i - 3] ^= w[i]
        w[i - 5] ^= w[i]
    return tuple(w[:5])


@functools.cache
def W(x, nodes): return tuple(weight(x, n, nodes) for n in nodes)
def read(x, nodes, vals, scale=lambda e, v: EM[e][v], total=xs): return total(scale(w, v) for w, v in zip(W(x, tuple(nodes)), vals))
def kread(x, nodes, vals): return read(x, nodes, vals, ke)
def lread(x, nodes, vals): return read(x, nodes, vals, le, lsum)
def fit(nodes, vals, d, rd): return all(rd(x, nodes[:d + 1], vals[:d + 1]) == v for x, v in list(zip(nodes, vals))[d + 1:])
def lag(n, z): return [km(kprod(z ^ i for i in range(n) if i != m), ki(kprod(m ^ i for i in range(n) if i != m))) for m in range(n)]
def coins(g, what, n): raw = flow(3 * n, "coin", g, what); return [int.from_bytes(raw[3 * i:3 * i + 3], "little") & ORD for i in range(n)]


# the part of an element of E that lies off the image of IN, on a fixed complement
_C = next((0, u, v, u ^ v) for u in range(1, 32) for v in range(1, 32) if len({i ^ c for i in IN for c in (0, u, v, u ^ v)}) == 32)
PART = [next(c for c in _C if e ^ c in IN) for e in range(32)]


class Layout:
    """Points, slots, weights and wide words for one list of preparers."""

    def __init__(s, points, slots, prep):
        s.a, s.P, s.x, s.k = tuple(slots), tuple(prep), {j: points[j] for j in prep}, len(slots)
        s.xs = tuple(s.x[j] for j in prep)
        s.L = {j: [W(a, s.xs)[u] for a in s.a] for u, j in enumerate(prep)}
        s.lam = {j: W(s.x[j], s.a) for j in prep}
        s.zs = {j: eprod(s.x[j] ^ a for a in s.a) for j in prep}
        s.memo = {}

    def over(s, panel, j, t): return W(s.a[t], tuple(s.x[l] for l in panel))[list(panel).index(j)]
    def spread(s, j, e): return xs(EM[s.lam[j][t]][IN[e[t]]] for t in range(s.k))
    def slots(s, m): return [xs(EM[s.L[j][t]][m[j]] for j in s.P) for t in range(s.k)]
    def image(s, j, e, narrow=False): return sum((EM[s.L[j][t]][e] if narrow else OUT[EM[s.L[j][t]][e]]) << 5 * t for t in range(s.k))
    def onto(s, O): return len(reduce(s.image(j, 1 << i) for j in O for i in range(5))) == 3 * s.k

    def words(s, B, narrow=False):
        """A basis of the words on B whose slots lie in the kernel of OUT, or are zero."""
        if (B, narrow) not in s.memo:
            pos = [(j, i) for j in B for i in range(5)]
            piv = reduce((s.image(j, 1 << i, narrow) << len(pos)) | (1 << t) for t, (j, i) in enumerate(pos))
            s.memo[B, narrow] = [{j: r >> 5 * u & 31 for u, j in enumerate(B)} for h, r in sorted(piv.items()) if h <= len(pos)]
        return s.memo[B, narrow]


layout = functools.cache(Layout)


def family(prof):
    more = prof["named"] or range(prof["N"])
    return sorted({tuple(sorted(O + (j,))) for O in prof["anchors"] for j in more if j not in O})


def program(prof, req):
    """Sources as (name, owner, degree, slots with a domain, elements), by the rule of the profile."""
    f, k, P, n = prof["f"], prof["k"], req["prep"], req["attempts"]
    D, every = f + k - 1, tuple(range(k))
    src = [(("K", v), v, D, (), 4) for v in P] if req["kind"] == "key" else []
    for t in range(n):
        src += [(("a", t), P[req["turn"]], D, every, 1)] + [((w, t), None, D, every, 1) for w in ("b", "b2", "m1", "m2", "m3")]
        if prof["exit"] == "unpack":
            src += [(("u", t, s), None, f, (s,), 1) for s in every]
        elif prof["tags"]:
            src += [(("z", t, g), None, D, (), 4) for g in range(-(-len(req["S"]) // k))]
    src += [(("v", i, s), None, f, (s,), 1) for i in range(len(req["blocks"])) for s in every]
    src += [(("x0",), None, D, (), 20), (("y0",), None, D, (), 20), (("r",), None, D - 1, (), 20), (("blind",), None, D, (), 4)]
    return src + [(("lv", i, m), None, f, (), 4) for i in range(2) for m in range(1, 7)]


def search(M, k, f, spare=0):
    """Slots, points and f + 1 disjoint pairs that pass the test of rank among the first M points."""
    for top in range(2, 32):
        a = (0, 1, top)[:k]
        x = [e for e in range(32) if e not in a]
        for shift in range(len(x) - M - spare):
            pts = tuple(x[shift:shift + M + spare])
            L = layout(pts, a, tuple(range(M)))
            good = [c for c in combinations(range(M), 2) if L.onto(c)]
            for pick in combinations(good, f + 1):
                if len(set(sum(pick, ()))) == 2 * f + 2:
                    return a, pts, pick, [c for c in combinations(range(M), 2) if c not in good]
