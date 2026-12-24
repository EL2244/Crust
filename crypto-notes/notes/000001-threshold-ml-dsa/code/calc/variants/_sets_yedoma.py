"""Circuits and counts of Yedoma for the three parameter sets (proofs/other-sets-yedoma.md). ML-DSA-65 takes the circuits of _exact_gates.py."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import prod

import _exact_gates as EG
from _exact_gates import CODES, ONE, ZERO, Q, Circuit, circulant, columns, entered, fold, fresh, lines, sort, tail, tally
from _sets import Set

for key, (M, f, s, bins) in {(23, 8): (23, 8, 13, [(21, -1), (17, -1), (13, 1)]), (14, 6): (13, 6, 2, [(4, 1), (9, 1), (6, 1)])}.items():
    CODES.setdefault(key, circulant(M, f, s, [], bins))       # two codes of names_costs.py


class Par:
    """parts: places, test slots, bits of the two digits. near: values that take a slot, of y and (at most) of the low part in a cell."""
    ROWS = {65: dict(p=1021, nb=20, b=10, parts=dict(w=(1536, 26, 6, 5), K=(768, 17, 5, 5), F=(512, 15, 5, 4)), near=(1024, 1024), level=77, width=(10, 11), rows=(3, 3), stages=("w", "KF")),
            87: dict(p=509, nb=20, b=8, parts=dict(w=(2048, 22, 6, 5), K=(1280, 16, 6, 5), F=(512, 12, 5, 4)), near=(512, 512), level=77, width=(9, 10), rows=(3, 3), stages=("wF", "K")),
            44: dict(p=509, nb=18, b=9, parts=dict(w=(1024, 28, 5, 5), K=(512, 19, 5, 4), F=(512, 19, 5, 4)), near=(512, 559), level=77, width=(9, 14), rows=(3, 18), stages=("wF", "K"))}

    def __init__(s, name, **more):
        s.S, s.name, s.form = Set(name), name, name; s.__dict__.update(s.ROWS[name]); s.__dict__.update(more)
        S = s.S; s.n, s.G, s.Y, s.fail = s.p.bit_length(), 2 * S.G2, 2 * S.G1, 2 * S.BETA + 1
        s.nw, s.ny, s.top = 256 * S.K, 256 * S.L, 256 * S.K * S.W1BITS
        s.keep_q = (2**23 - s.Y) / Q
        s.chance = {"y": (s.near[0] - s.fail) / (s.Y - s.fail), "w": (s.near[1] - s.fail) / (s.G - s.fail)}      # a flag at a place that passes
        s.low, s.zed = (S.CELLS * (s.G - s.fail) / Q) ** s.nw, ((s.Y - s.fail) / s.Y) ** s.ny
        part = lambda x: s.low if x == "w" else ((s.Y - s.fail) / s.Y) ** s.parts[x][0]
        s.p1, s.p2 = (prod(part(x) for x in ps) for ps in s.stages)      # chances that the two stages pass
        s.table = 2 ** (s.n - 5) + 2                           # rows of the table of a slot
        s.key = (name, s.form, s.p, s.b, s.level, tuple(s.parts.items()), s.stages)
    def __hash__(s): return hash(s.key)
    def __eq__(s, o): return s.key == o.key
    def rows_of(s, ps): return sum(s.rows[x == "w"] * s.parts[x][1] for x in ps)      # products of Mark
    def shape(s, x): n, J, b0, _ = s.parts[x]; return J, n >> b0, 1 << b0      # test slots, values of h, values of iota


def plain87(J=(32, 21, 16), stages=("w", "KF"), b=10):
    """ML-DSA-87 on the circuits for ML-DSA-65, with p = 1021: the least change of the code."""
    return Par(87, form=65, p=1021, near=(1024, 1024), width=(10, 11), b=b, stages=stages, parts=dict(w=(2048, J[0], 6, 5), K=(1280, J[1], 6, 5), F=(512, J[2], 5, 4)))


# ---- the nonce
def opened_top(c, L, first, nb):
    c.part = "nonce top"; out = [c.show(first)]
    for i in range(nb, 22): out.append(c.show(c.xor(L[i + 1], (L[i][0] & ~out[-1][0] & c.all, out[-1][1]))))      # a carry is linear once the digit below it is public
    c.part = "nonce flag"
    return out


def nonce(c, T, P):
    assert len(T) <= 23 + P.nb - 13
    m = fold(c, T, 23, P.nb + 1)
    return m[:P.nb], opened_top(c, T, m[P.nb], P.nb), c.equal(m[P.n - 1 + (c.fault == "flag"):P.nb]), 8191


def nonce_first(c, ops, P):
    K, nb = sum(n[1] for n in ops) >> 23, P.nb
    over = lambda c0: [[n[0][i] for n in ops if i < len(n[0])] for i in range(c0, 30)]
    c0 = max((x for x in range(13, nb) if len(ops) * 2**x + 8191 * (K + 1) + 99 <= 2**nb - 8191), default=None)
    if c0 is None or sum(map(len, over(23))): return None       # leaders only
    R, up = c.add(over(c0)[:23 - c0], 23 - c0, spill=True)
    X = [[] for _ in range(nb + 1)]; X[0] = [c.no(x) for x in up]; X[13] = up + [ONE]
    m = c.add([([n[0][i] for n in ops] if i < c0 else [R[i - c0]]) + X[i] for i in range(nb + 1)], nb + 1, True)
    return m[:nb], opened_top(c, [None] * c0 + R, m[nb], nb), c.equal(m[P.n - 1 + (c.fault == "flag"):nb]), 8192 + len(up)


# ---- the rounding on 16 cells, with 512 near values
def high(c, L, K, k):
    lo = c.add([[L[13 + i]] + K[i:i + 1] for i in range(k)], k + 1); c4, U = lo[k], L[13 + k:]
    equ, su = c.equal(U[1:]), U[-1]; n = c.mul(U[0], c4); n1 = c.mul(su, n)
    return lo, U, equ, c.mul(equ, n1), n1, (c.xor(ONE, lo[k - 1], su), c.xor(ONE, U[0], c4, su, n, n1))


def rounding87(c, T, plus=False, spread=False):
    """Gives w1, the flag and the payload (l4 .. l11, b4, side). spread: at f = 1 each digit of w1 is a kept place."""
    L, K = T[:23], T[23:]; c.part = "rounding high"
    if plus:
        t, H = K[0], L[13:]; eq, sig, H0 = c.equal(H[1:]), H[9], H[0]
        e = c.mul(eq, c.mul(sig, H0)); zt = c.mul(e, t) if c.fault != "once more" else ZERO
        c.part = "rounding low"; l = c.add([[L[i], zt] + [c.no(t)] * (i == 0) for i in range(13)], 14); cy = l[13]
        c.part = "rounding flags"; a, b = c.mul(e, cy), c.mul(zt, cy); side, lone = c.xor(sig, b), c.xor(a, zt)
        flag = c.place([(eq, c.mul(c.xor(H0, cy, t), c.xor(ONE, l[12], side)))], [lone])
        w1 = [c.xor(l[0], zt, b)] + [c.place([(zt, cy)], [l[i], zt]) if spread else c.xor(l[i], zt, b) for i in (1, 2, 3)]
        return w1, flag, [c.xor(x, a, b) for x in l[4:12]] + [lone, side]
    k = max(len(K), 2); assert k <= 6
    lo, U, equ, t0, _, pair = high(c, L, K, k); sig, H0 = lo[k - 1], lo[0]
    eq = c.every([equ, c.equal(lo[1:k]), c.mul(*pair)]); a1 = c.mul(sig, H0); zt = c.mul(eq, a1) if c.fault != "once more" else ZERO
    c.part = "rounding low"
    l = c.add([[L[i], c.no(K[i]) if i < len(K) else ONE] + [c.xor(ONE, t0 if c.fault != "t0" else ZERO, zt)] * (i == 0) for i in range(13)], 14); beta = c.no(l[13])
    c.part = "rounding flags"
    flag = c.mul(eq, c.place([(c.xor(l[12], beta), c.xor(ONE, H0, a1))], [ONE, sig, H0])); u = c.mul(zt, beta)
    w1, b = [], u if c.fault != "wrap" else ZERO
    for i in range(4): w1.append(c.xor(l[i], b)); b = c.mul(b, l[i])
    return w1, flag, l[4:12] + [b, c.xor(sig, zt, u)]


def trim87(c, nu, pay, ok, kind):
    """A = 256 (1 - side) + low + b4. The zone is A <= 508. Gives nu', lone and the summands of the mask."""
    c.part = "slot trim"; low, side, b4 = pay[:8], pay[-1], pay[8] if kind == "w" else ZERO
    z, pp = c.every(low[2:] + [ok]), c.mul(low[0], low[1])
    cut = c.mul(z, c.mul(c.no(side), c.xor(low[0], low[1], pp))) if c.fault != "trim" else ZERO
    lone = c.mul(z, c.mul(b4, pp)) if c.fault != "lone" else ZERO
    return c.xor(nu, cut, lone), lone, [(low + [c.no(side)], 511)] + [([b4], 1)] * (kind == "w")


# ---- a sum modulo 11: five columns, since 32 = -1
def _last():
    """Six bits of weights 1, 1, 2, 4, 8, 16 give four bits that name their sum modulo 11, in six places."""
    var = [sum(1 << x for x in range(64) if x >> i & 1) for i in range(6)]; ALL = 2**64 - 1
    val = [sum(w for i, w in enumerate((1, 1, 2, 4, 8, 16)) if x >> i & 1) % 11 for x in range(64)]
    xor = lambda ix, ws: __import__("functools").reduce(int.__xor__, [ws[i] for i in ix])
    steps, ws = [([([2, 0, 3], [4, 3]), ([5, 1, 3], [5, 0, 4])], [], 0), ([([0, 1], [2, 0])], [], 0)], list(var)
    for pairs, _, _ in steps: ws.append(xor(range(len(pairs)), [xor(a, ws) & xor(b, ws) for a, b in pairs]))
    sets = (990, 992, 651, 582)
    for s in sets:
        want = sum(1 << x for x in range(64) if s >> val[x] & 1)
        terms = [((), ALL)] + [((i,), w) for i, w in enumerate(ws)] + [((i, j), ws[i] & ws[j]) for i, j in combinations(range(len(ws)), 2)]
        piv = {}
        for n, (_, v) in enumerate(terms):
            t = 1 << n
            while v and v.bit_length() in piv: a, b = piv[v.bit_length()]; v, t = v ^ a, t ^ b
            if v: piv[v.bit_length()] = v, t
        v, t = want, 0
        while v: a, b = piv[v.bit_length()]; v, t = v ^ a, t ^ b
        use = [terms[n][0] for n in range(len(terms)) if t >> n & 1]
        steps.append(([([i], [x[1] for x in use if len(x) == 2 and x[0] == i]) for i in sorted({x[0] for x in use if len(x) == 2})], [x[0] for x in use if len(x) == 1], () in use)); ws.append(want)
    return steps, {sum((s >> r & 1) << i for i, s in enumerate(sets)): r for r in range(11)}
LAST, NAMES = _last(); assert len(NAMES) == 11


def mod11(c, items):
    """items: (wire, e, sign) at the weight sign * 2^e. Gives four wires and the table from their value to the sum modulo 11 (-1: no name)."""
    cols, const = [[] for _ in range(5)], 0
    def put(w, e, sg):
        nonlocal const
        if e % 10 >= 5: sg = -sg
        if sg < 0: w, const = c.no(w), const - 2**(e % 5)
        cols[e % 5].append(w)
    for x in items: put(*x)
    while sum(map(len, cols)) > 6:
        j = min((j for j in range(5) if len(cols[j]) > 2), key=lambda j: sorted(w[1] for w in cols[j])[2], default=None)
        half = j is None
        if half: j = next(j for j in range(5) if len(cols[j]) == 2 == len(cols[(j + 1) % 5]))
        cols[j].sort(key=lambda w: w[1]); a, b, d = cols[j][:2] + [ZERO if half else cols[j][2]]; cols[j] = cols[j][3 - half:] + [c.xor(a, b, d)]
        put(c.place([(c.xor(a, d), c.xor(b, d))], [d]), j + 1, 1)
    j = next(j for j in range(5) if len(cols[j]) == 2); assert all(cols)
    ws = list(cols[j])
    for i in range(1, 5):
        w = cols[(j + i) % 5][0]
        if j + i >= 5: w, const = c.no(w), const + 2**(j + i - 5)      # x 2^m = 2^m - (1 - x) 2^m, and -2^m = 2^(m + 5)
        ws.append(w)
    for pairs, lin, one in LAST: ws.append(c.place([(c.xor(*[ws[i] for i in a]), c.xor(*[ws[i] for i in b])) for a, b in pairs], [ws[i] for i in lin] + [ONE] * one))
    return ws[-4:], [(NAMES[v] * 2**j + const) % 11 if v in NAMES else -1 for v in range(16)]


def rounding44(c, T, plus=False, spread=False):
    """T is the line for x = (q - 1)/2 - 44 w. Gives six wires for w1, the flag and the payload (l2 .. l12, b2, parity, side). c.names decodes the upper four wires."""
    L, K = T[:23], T[23:]; c.part = "rounding high"
    if plus:
        t, H, t0 = K[0], L[13:], ZERO; eq2, sig = c.equal(H[2:]), H[9]; top = [(h, 1 + i, 1) for i, h in enumerate(H)]
        low = [[L[i]] + [c.no(t)] * (i == 0) for i in range(13)]
    else:
        k = max(len(K), 4); assert k <= 5
        H, U, equ, t0, n1, pair = high(c, L, K, k); sig = H[k - 1]
        eq2 = c.every([equ, c.equal(H[2:k]), c.place([pair, (c.no(sig), n1)])]); top = [(h, 1 + i, 1) for i, h in enumerate(H)] + [(h, 1 + k + i, 1) for i, h in enumerate(U)]
        low = [[L[i], c.no(K[i]) if i < len(K) else ONE] + [c.no(t0 if c.fault != "t0" else ZERO)] * (i == 0) for i in range(13)]
    eq1 = c.mul(eq2, c.xor(ONE, H[1], sig)); e, e0 = c.mul(sig, eq1), c.place([(sig, eq2)], [eq1])
    c.part = "rounding low"; l = c.add(low, 14); beta = c.xor(c.no(t), l[13]) if plus else c.no(l[13])
    c.part = "rounding flags"
    g = c.place([(H[0], beta), (t0, c.xor(ONE, H[0], beta))], [ONE, sig, H[0]]); flag, z = c.place([(e0, g)], [e]), c.mul(e, g)
    if c.fault == "wrap": z = ZERO
    b1 = c.mul(z, c.no(l[0])); b2 = c.mul(b1, c.no(l[1]))
    c.part = "rounding eleven"
    j = 13 if plus else {4: 12, 5: 9}[k]                       # digits from j up are read before the borrow, which stands at j
    rest = [(beta, 11, -1)] if j == 13 else [(c.xor(l[j], L[j]), j - 2, -1)] + [(L[i], i - 2, 1) for i in range(j, 13)]
    four, c.names = mod11(c, top + rest + [(l[i], i - 2, 1) for i in range(2, j)] + [(b2, 0, -1)] * (c.fault != "borrow") + [(ZERO, 0, 1)] * (c.fault == "borrow"))
    return [c.xor(l[0], z), c.xor(l[1], b1)] + four, flag, l[2:13] + [b2, c.xor(H[0], beta, t0), c.xor(sig, z)]


def trim44(c, nu, pay, ok, kind):
    """A = (l >> 2) - b2 + 2048 i for the window i = 0, 1, 2. The zone is A >= 545."""
    if kind == "y": return trim87(c, nu, pay, ok, kind)
    c.part = "slot trim"; x, b2, r0, side = pay[:11], pay[11], pay[12], pay[13]; n = [c.no(w) for w in x]
    i0 = c.mul(side, c.no(r0)); p1, z86 = c.every(n[:5]), c.every(n[6:9])
    q1 = c.place([(x[5], p1)], [n[5]]); less = c.mul(n[10], c.place([(x[9], c.mul(z86, q1))], [n[9]]))
    cut = c.every([less, c.xor(side, i0), ok]) if c.fault != "trim" else ZERO
    lone = c.every([c.xor(p1, q1, n[5]), z86, n[9], n[10], b2, ok] + [c.no(r0)] * (c.fault == "parity")) if c.fault != "lone" else ZERO
    up = [x[9], x[10], i0, c.no(side)]
    return c.xor(nu, cut, lone), lone, [(x[:9], 511), (up, 11), ([ZERO] + up, 22), ([c.no(b2)], 1)]


def trim65(c, nu, pay, ok, kind):
    root, lone = EG.trim(c, nu, pay[:9], pay[-1], pay[9] if kind == "w" else ZERO, ok)
    return root, lone, [(pay[:9] + [c.no(pay[-1])], 1023)] + [([c.no(pay[9])], 1)] * (kind == "w")


def absorb(P, kind):
    """What the mask of a slot absorbs, so that n = a - zeta, or 11 a + (w1 >> 2) - zeta for the low part on ML-DSA-44."""
    return {65: dict(w=-516, y=-514), 87: dict(w=-259, y=-258), 44: dict(w=-4100, y=-258)}[P.form][kind]


def rounding(c, T, P, plus=False, spread=False): return EG.rounding(c, T, plus) if P.form == 65 else (rounding87 if P.form == 87 else rounding44)(c, T, plus, spread)
def trim(c, nu, pay, ok, kind, P): return {65: trim65, 87: trim87, 44: trim44}[P.form](c, nu, pay, ok, kind)


def tables(c, eta, root, P):
    c.part = "slot tables"; n = P.n
    lo, hi = c.onehot(eta[:5]), c.onehot(eta[5:n], root); x = c.mul(root, eta[n]); y = c.mul(x, eta[5])
    return lo, [c.xor(hi[0], x, y), c.xor(hi[1], y)] + hi[2:] + [c.xor(x, y), y]


def window(P, bits, top):
    """The lowest of the digits that open first: a second name lies under 3 (top + 1), and its fold must show zeros."""
    assert top <= 19
    return 5 if P.p == 509 and 0 < bits <= 5 and top <= 8 else 6


def digit(c, T, bits, P, win):
    m = fold(c, T, P.n, P.n); c.part = "digit top"
    top = [c.show(x) for x in m[win:]]; t = max(x[1] for x in top)
    return m[:bits], [c.show((x[0], max(x[1], t))) for x in m[bits:win]] + top


# ---- counts
pad = lambda T, n: T + [ZERO] * (n - len(T))
def keep_p(P, win): return (2**P.n - 2**win) / P.p


@lru_cache(None)
def place_counts(P, code, spread=False, make=None):
    """As in _exact_gates.py. With make, it also gives the circuits, which then count by round."""
    m, out, best, new = CODES[code], {}, None, make or (lambda: Circuit(1))
    nflag = P.nb - P.n - 1
    for first in (False, True):
        c, x = new(), ()
        for T in lines(c, m, fresh(m, 23), 2**23 - 1, raw=first):
            c.part = ""; x = nonce_first(c, T, P) if first else nonce(c, pad(T[0], 24), P); c.part = ""
            if x is None: break
        if x is None: continue
        t = tally(c, m["k"]); t["kept"] -= nflag; t["products"] -= nflag
        if best is None or t["kept"] < best[0]["kept"]: best = t, first, x[1][-1][1], x[2][1], c
    t = Counter({k: v / P.keep_q for k, v in best[0].items()}); t["kept"] += nflag; t["products"] += nflag; t["in_q"] = 23 * entered(m) / P.keep_q
    out["nonce"] = dict(t, first=best[1], top=best[2], flag=max(best[3], best[2]), c=best[4])
    c, cols = new(), len(columns(m)); late = m["k"] if "circ" in m else cols
    for T, _, _ in lines(c, m, [[(0, 1 if i < late else -99)] * 23 for i in range(cols)], 2**23 - 1): c.part = ""; w1, near, pay = rounding(c, pad(T, 24), P, code == (3, 1), spread); c.part = ""
    out["rounding"] = dict(tally(c, m["k"]), in_q=23 * entered(m), open_q=int(not m.get("set")), flag=near[1], last=max(w[1] for w in w1 + pay), pay=max(w[1] for w in pay), c=c)
    for bits in (4, 5, 6):
        c = new()
        for T, hi, _ in lines(c, m, fresh(m, P.n), 2**P.n - 1): c.part = ""; win = window(P, bits, hi >> P.n); d, h = digit(c, pad(T, P.n), bits, P, win); c.part = ""
        t, keep = tally(c, m["k"]), keep_p(P, win); t["open1"] -= win - bits
        t = Counter({k: v / keep for k, v in t.items()}); t["open1"] += win - bits
        out["digit", bits] = dict(t, in_p=P.n * entered(m) / keep, prod_p=2**bits - 2, last=max(x[1] for x in h) + bits, keep=keep, win=win, c=c)
    for kind in "wy":
        c = new(); root, lone, ex = trim(c, (0, 0), [(0, 0)] * P.width[kind == "w"], (0, 0), kind, P); one = Counter({k[1]: v for k, v in c.count.items()}); c.part = ""
        for T, hi, _ in lines(c, m, fresh(m, P.n, -99), 2**P.n - 1, [ex] * m["k"]):
            assert hi >> P.n <= 19
            c.part = ""; lo, hi = tables(c, fold(c, T, P.n, P.n + 1), root, P); c.part = ""
        t = tally(c); out["mask", kind] = dict({k: (v - one[k]) / m["k"] + one[k] for k, v in t.items()}, in_p=P.n * entered(m), last=max(x[1] for x in lo + hi), c=c)
    return out


FANS = dict(EG.FANS)
FANS[2048] = [(8, (2, 4, 4, 8)), (8, (4, 4, 4, 4)), (8, (2, 2, 2, 4, 8)), (8, (2, 2, 4, 4, 4)), (8, (2, 2, 2, 2, 4, 4)), (8, (2, 2, 2, 2, 2, 8)), (8, (2, 2, 4, 2, 8)), (8, (4, 2, 4, 8))]
FANS[1024] = [(16, (4, 4, 4)), (8, (2, 4, 4, 4)), (8, (2, 2, 4, 8)), (8, (2, 2, 2, 4, 4)), (8, (4, 4, 8)), (16, (2, 2, 4, 4)), (8, (2, 2, 2, 2, 8))]


def caps_for(n, chance, J, g, fan, bits):
    least = lambda size, nodes: next(c for c in range(size + 1) if nodes * tail(size, chance, c) <= 2.0**-bits)
    caps, size = [], g
    for m in fan: caps.append(min(least(size, n // size), J)); size *= m
    return caps, [min(least(n // fan[-1] * (k + 1), fan[-1]), J) for k in range(fan[-1] - 1)] + [J]


@lru_cache(None)
def _sort(n, J, chance, width, bits, make=None):
    best = None
    for g, fan in FANS[n]:
        caps, late = caps_for(n, chance, J, g, fan, bits); c = make() if make else Circuit(1)
        ok, slots = sort(c, [(0, 0)] * n, [[(0, 0)] * width] * n, J, g, list(fan), caps, late); t = tally(c)
        t["rows"] = t["products"] - (J * g * (width + 1) - 2) * (n // g)
        x = dict(t, g=g, fan=fan, caps=caps, late=late, last=max(w[1] for s in slots for w in s[2]), c=c)
        if best is None or x["kept"] < best["kept"]: best = x
    return best
def sort_counts(P, x, make=None): kind = "w" if x == "w" else "y"; return _sort(*P.parts[x][:2], P.chance[kind], P.width[kind == "w"], P.level, make)


def overflow(P, x):
    """A union bound on an overflow of any cap, given a pass."""
    s, n, p = sort_counts(P, x), P.parts[x][0], P.chance["w" if x == "w" else "y"]; d, size = 0.0, s["g"]
    for cap, m in zip(s["caps"], s["fan"]): d += n // size * tail(size, p, cap); size *= m
    return d + sum(tail(n // s["fan"][-1] * (k + 1), p, cap) for k, cap in enumerate(s["late"]))


def part_counts(P, code, x):
    pc, s, (n, J, *d) = place_counts(P, code), sort_counts(P, x), P.parts[x]
    keys, slot = ("kept", "open1", "open2", "products", "in_p", "prod_p"), Counter()
    for b in d: slot.update({k: pc["digit", b].get(k, 0) for k in keys})
    slot["open1"] += sum(d); mask = pc["mask", "w" if x == "w" else "y"]
    return dict(sort=dict(kept=s["kept"], products=s["products"], rows=s["rows"]), fetch={k: J * v for k, v in slot.items()}, masks={k: J * mask.get(k, 0) for k in keys}, rounds=s["last"] + mask["last"])


def key_counts(P, code):
    """For one coefficient. On five values: a trit and a bit modulo q, one of six dropped, and bits for seven at a time."""
    m, (per, bits, prods) = CODES[code], (5, 4, 4) if P.S.ETA == 4 else (7, 3, 4.8); c = Circuit(1)
    for T, _, _ in lines(c, m, fresh(m, 23), 2**23 - 1): fold(c, pad(T, 24), 23, per * bits)
    t = Counter({k: v / per for k, v in tally(c, m["k"]).items()}); c = Circuit(1)
    for T, _, _ in lines(c, m, fresh(m, P.n), 2**P.n - 1, [[([(0, 1)] * bits, 2**bits - 1)]] * m["k"]): c.part = ""; digit(c, pad(T, P.n), 0, P, 6)
    t.update(tally(c, m["k"])); t.update(prod_q=prods, open_q=1 / per, in_q=23 * entered(m) / per, in_p=P.n * entered(m)); keep = keep_p(P, 6)
    return {k: (v - 6) / keep + 6 if k == "open1" else v / keep for k, v in t.items()}
