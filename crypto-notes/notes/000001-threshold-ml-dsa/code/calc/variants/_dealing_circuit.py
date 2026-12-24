"""The circuit of the seedless form on shares, for stateless_dealing_inputs.py. A circuit is a generator. It yields what it needs from the engine and is sent the result."""
from _seeded_circuit import *

P8, ARC, cat = (Q - 1) // 8, 523579, np.concatenate


class Dims(Size):
    def __init__(p, full, spare=1):
        super().__init__(full, spare)
        p.arc, p.omega, p.rank = (ARC, OMEGA, 61) if full else (400000, 1, 2)

    def hint(p, rho, t, ct, w1, z): return high_bits(p.A(rho, z) - p.turn(p.ball(ct), power2round(t)[0] << D)) != w1

    def seal(p, rho, t, ct, w1, z):
        h = p.hint(rho, t, ct, w1, z)
        if h.sum() <= p.omega and np.abs(z).max() < G1:
            return sig_encode(ct, z, h.reshape(6, 256)) if p.full else (ct, tuple(z.tolist()), tuple(h.tolist()))


def comb(g, v, B=2048):
    """The sum of g^i v[i - 1], in blocks."""
    n = -(-len(v) // B)
    if n < 2:
        return v @ powers(g, len(v)) % Q if len(v) else 0 * g
    pw = powers(g, B)
    S = np.append(v, zeros(n * B - len(v))).reshape(n, B) @ pw % Q
    return (S[0] + kmul(powers(pw[-1], n - 1), S[1:]).sum(0)) % Q


def mul(*pairs, plain=None):
    """One level of masked products, with plain values beside it."""
    v = [x * y % Q for x, y in pairs]
    got, opened = yield ("mul", cat([x.ravel() for x in v]), zeros(0) if plain is None else plain % Q)
    out = [x.reshape(y.shape) for x, y in zip(np.split(got, np.cumsum([y.size for y in v])[:-1]), v)]
    return out + [opened] * (plain is not None)


def show(v): return (yield ("mul", zeros(0), v % Q))[1]


def both(g, h):
    """Two circuits of products, level by level."""
    gens, out, sent = [g, h], [None, None], [None, None]
    while True:
        ops = {}
        for k, x in enumerate(gens):
            try:
                ops[k] = x and x.send(sent[k])
            except StopIteration as e:
                gens[k], out[k], ops[k] = None, e.value, None
        live = [k for k in ops if ops[k]]
        if not live:
            return out
        got, _ = yield ("mul", cat([ops[k][1] for k in live]), zeros(0))
        for k, x in zip(live, np.split(got, np.cumsum([len(ops[k][1]) for k in live])[:-1])):
            sent[k] = (x, zeros(0))


def reduce(B, plain, top):
    """The bits of the sum of three numbers of 23 bits modulo q, by full adders and sums less k q for k = 0 to top. plain opens beside the first level."""
    a, b, c = B[:, 0], B[:, 1], B[:, 2]
    ab, opened = yield from mul((a, b), plain=plain)
    t = (a + b - 2 * ab) % Q
    tc, = yield from mul((t, c))
    s = (t + c - 2 * tc) % Q
    X, Y = np.pad(s, ((0, 0), (0, 2))), np.pad((a + b + c - s) * HALF % Q, ((0, 0), (1, 1)))
    xy, = yield from mul((X, Y))
    K = np.array([(2 ** 25 - k * Q) % 2 ** 25 >> np.arange(25) & 1 for k in range(top + 1)])[:, None]
    u = (X + Y - 2 * xy) % Q
    s, c = np.where(K, 1 - u, u) % Q, np.pad(np.where(K, X + Y - xy, xy) % Q, ((0, 0), (0, 0), (1, 0)))
    g, = yield from mul((s, c[..., :25]))
    p0 = p = (s + c[..., :25] - 2 * g) % Q
    for d in (1, 2, 4, 8, 16):
        i = np.flatnonzero(np.arange(25) // d % 2)
        j = i // d * d - 1
        got = yield from mul((p[..., i], g[..., j]), *[(p[..., i], p[..., j])] * (d < 16))
        g, p = g.copy(), p.copy()
        g[..., i], p[..., i] = (g[..., i] + got[0]) % Q, got[-1]
    into = np.pad(g[..., :22], ((0, 0), (0, 0), (1, 0)))
    pc, = yield from mul((p0[..., :23], into))
    ge = cat([np.ones_like(a[None, :, 0]), (c[1:, :, 25] + g[1:, :, 24]) % Q, 0 * a[None, :, 0]])
    out, = yield from mul(((ge[:-1] - ge[1:])[..., None] % Q, (p0[..., :23] + into - 2 * pc) % Q))
    return out.sum(0) % Q, opened


def leaves(b, pair, th):
    """For 11 pairs of bits and the top bit: above and equal, against the same bits of th."""
    lo, hi = b[:, 0:22:2], b[:, 1:22:2]
    one, d = [(1 - hi - lo + pair) % Q, (lo - pair) % Q, (hi - pair) % Q, pair], th[:, None] >> np.arange(0, 22, 2) & 3
    top = (th >> 22 & 1)[:, None]
    return cat([sum(np.where(v > d, one[v], 0) for v in range(4)) % Q, np.where(top, 0, b[:, 22:])], 1), cat([np.choose(d, one), np.where(top, b[:, 22:], 1 - b[:, 22:]) % Q], 1)


def compare(b, pair, th):
    """[R > th] and [R = th], in four levels."""
    gt, eq = leaves(b, pair, th)
    while gt.shape[1] > 1:
        n = gt.shape[1] // 2 * 2
        x, y = yield from mul((eq[:, 1:n:2], gt[:, 0:n:2]), (eq[:, 1:n:2], eq[:, 0:n:2]))
        gt, eq = cat([(gt[:, 1:n:2] + x) % Q, gt[:, n:]], 1), cat([y, eq[:, n:]], 1)
    return gt[:, 0], eq[:, 0]


def under(s, n, places, v, early=False, known=None):
    """A dealing of n slots, the opening of v less their residues, their bits and the products of pairs of bits."""
    B, R = yield ("bits", places, early)
    b, o = yield from reduce(B, v - (R if known is None else known(R)), s.form("reduce all", 3, 2))
    pair, = yield from mul((b[:, 0:22:2], b[:, 1:22:2]))
    return b, pair, o, R


def rounded(s, c, st):
    """One attempt: the rounded nonce, the rounding of the commitment and the secret tests."""
    p, zeta = s.net.p, st["zeta"]
    b, pair, Dv, R1 = yield from under(s, p.nl, np.arange(p.nl), zeta - 1)
    def three():
        x, y, w = yield from mul((b[:, 0], b[:, 2]), (b[:, 1], b[:, 2]), (pair[:, 0], b[:, 2]))
        lo = [(1 - b[:, 0] - b[:, 1] + pair[:, 0]), b[:, 0] - pair[:, 0], b[:, 1] - pair[:, 0], pair[:, 0]]
        hi = [b[:, 2] - x - y + w, x - w, y - w, w]
        return np.array([a - h for a, h in zip(lo, hi)] + hi) % Q
    (carry, b0), one = yield from both(compare(b, pair, Q - 1 - Dv), three())
    d, v = Dv % 8, np.arange(8)[:, None]
    g0, g1 = (one * (v + d >= 8)).sum(0), (one * (v + d >= 9)).sum(0) - one[0] * (d == 0)
    x, = yield from mul((carry, (g1 - g0) % Q))
    low = d + number(b[:, :3]) - carry - 8 * (g0 + x)
    y = ((zeta - 1 - low + s.form("b0", b0, 0)) % Q * pow(8, -1, Q) - P8 // 2 + c["move"]) % Q
    yield ("check", 1)
    sv = ((Q - 1) // 2 - 16 * p.A(c["rho"], y)) % Q
    late = s.form("slot late", s.form("slot V", False, "streams"), True)      # early as a whole, or in values and streams alone
    b, pair, D2, _ = yield from under(s, p.nk, np.arange(p.nk), sv, late)
    (gt, eq), (z4,) = yield from both(compare(b, pair, Q - 1 - D2), mul(((1 - b[:, 0] - b[:, 1] + pair[:, 0]) % Q, (1 - b[:, 2] - b[:, 3] + pair[:, 1]) % Q)))
    Bv, = yield from mul((gt, z4))
    yield ("check", 2)
    E = yield ("E", packed((number(b[:, :4]) - gt + 16 * Bv) % Q, 16, 5))
    w1 = (D2 + digits(E, 16, 5)[:p.nk]) % 16
    ct = challenge(c["mu"], w1)
    ch = p.ball(ct)
    vals_ = cat([sv - w1 + 16 * p.turn(ch, c["t"] - p.A(c["rho"], c["s1"])), zeta + 8 * p.turn(ch, c["s1"])])
    places = cat([np.arange(p.nk), np.arange(p.nl) + s.form("place whole", p.nk, 0)])
    bare = lambda R: cat([R[:p.nk], s.form("psi slot", s.form("one slot", R[p.nk:], R1), 0 * R1)])
    b, pair, o, _ = yield from under(s, p.nk + p.nl, places, vals_, late, bare)
    e = centre(p.turn(ch, power2round(c["t"])[1]))
    lo, hi = 3152 + 0 * e, Q - 3152 + 0 * e
    g = np.clip(np.where(e > 0, 16 * e, 16 * (2 * G2 + e + (w1 == 0))), lo, hi)
    ends = cat([lo, hi, g, 8 * (P8 // 2 - c["move"] - p.arc) + 1 + zeros(p.nl), 8 * (P8 // 2 - c["move"] + p.arc) + 9 + zeros(p.nl)])
    row = cat([np.arange(p.nk)] * 3 + [np.arange(p.nl) + p.nk] * 2)
    less = s.form("thresholds", True, False)      # the rule for v - R, or the one for v + R
    th = (ends - o[row] if less else o[row] - ends + 1) % Q
    ge = sum((yield from compare(b[row], pair[row], th)))
    within = lambda i, j: (ge[i] - ge[j] + (th[i] > th[j])) % Q if less else (ge[j] - ge[i] + (th[j] > th[i])) % Q
    k, l = np.arange(p.nk), np.arange(p.nl) + 3 * p.nk
    marks = (within(k, k + p.nk) + np.where(e > 0, within(k, k + 2 * p.nk), within(k + 2 * p.nk, k + p.nk))) % Q
    yield ("check", 3)
    one, two = packed(marks, 3, 14), packed(within(l, l + p.nl), 2, 22)
    got = yield from show(cat([one, two]))
    yield ("check", 4)
    bj, ai = digits(got[:len(one)], 3, 14)[:p.nk], digits(got[len(one):], 2, 22)[:p.nl]
    yield ("end", dict(ok=bool(bj.all() and ai.all() and ((bj == 2).sum() <= p.omega or not s.keeps("hints"))), give=(y + p.turn(ch, c["s1"])) % Q, w1=w1, ct=ct))
