"""The engine of tracked Moulin (specs/moulin-tracked.md, section 5) as messages between parties, with the tests of Table C and one play for each row.

Run: python3 moulin_tracked_engine_inputs.py
A real depth-one BGV engine at degree 64 among three parties, with the printed P, rows and repetitions, and with Q, D, widths, ranges and bounds by the rule of gyre/moulin_tracked_engine.py at this degree.
Commitments are salted hashes. A proof is ideal: it records which parts of its statement hold on the committed values, and a reader forms the statement.
In place of the rounding it takes a listed value within (slack + half the sum of limbs) Q/P of the true one. All honest parties get the same replies, and a run counts as passed once their verdicts hold.
The circuit has four checked openings, one of them on an opened value, and five last products of a hidden vector with vectors that stand for the label key of a cheater.
"""
from fractions import Fraction
from math import ceil, floor, log2, pi, sin, sqrt

from _inputs_kit import *

P, n, T, MIX, TOP = 240 * 8380417 * 2 ** 13 + 1, 64, 3, 23, 46      # 44 + beta top bits
S = tuple(range(1, T + 1))
NAMES = "x1 x2 x3 x4 m1 m2 m3 m4 y1 y2 y3 y4 y5 z0 z1 z2".split()
# An opening holds products and linear terms (vector, public factor), where a factor is a number or the rank of an earlier opening.
SHAPE = dict(first=(((("x1", "x2"),), (("m1", -1),)), ((("x3", "x4"),), (("m2", -1),)), ((("x1", "x3"),), (("m3", -1),))),
             second=(((("x4", "x4"),), (("x2", "0"), ("m4", -1))),), last=tuple(("x2", "y%d" % k) for k in range(1, 6)))
M, USES, SQUARES, BETA = n * len(NAMES), 6, 4, next(b for b in range(1, 20) if T / 2 + 2 ** (b - 4) < 2 ** (b - 1))


def prime_below(top, taken):
    x = (top - 1) // (2 * n) * (2 * n) + 1
    while x in taken or x == P or any(pow(a, x - 1, x) != 1 for a in (2, 3, 5, 7, 11, 13)):
        x -= 2 * n
    return x


bits = lambda x: ceil(log2(x))
limbs = lambda b: 1 if b <= 20 else -(-(b + 1) // 11)
lower = lambda b: sum(2 ** (11 * m + 10) for m in range(limbs(b) - 1))
proved = lambda b, top=None: (top or 2 ** (b - 11 * (limbs(b) - 1))) * 2 ** (11 * (limbs(b) - 1)) + lower(b)
OWN, MASK = 10.5 * P * sqrt(M + 20 * sqrt(M) + 180), sqrt(5) * P * (sqrt(M) + 64)
BV = sqrt(1.76 * 256 * T * (MASK ** 2 + OWN ** 2 / 2) / 27.4)
OPEN, SD, SC = sqrt(USES * n / 0.24) * (BV + 2 * sqrt(T) * OWN), 21 * (BV + OWN) * sqrt(187.1 * n / 0.05), P / 2 * sqrt(300 * M)
row = lambda x: 39.72 * sqrt(7 * SQUARES) * (6.7 * x * x / P + sqrt(n))
ONE = 10.5 * P * sqrt(n + 20 * sqrt(n) + 180)
reach = 10.5 * SD + row(ONE)
RD = proved(bits(reach), max(floor((reach + lower(bits(reach))) / 2 ** (11 * (limbs(bits(reach)) - 1))), 1))
RC, RE, RM = proved(bits(14.2 * SC)), proved(bits(28.4 * sqrt(n / 2))), proved(bits(14.2 * MASK))
BD, BC = int(7.45 * sqrt(T) * SD + row(sqrt(T) * ONE)), int(P / 2 * sqrt(M) * BV + P + P * T * RC)
SK, SF = 2.2 * 20 / sin(pi / (2 * n)) * T / sqrt(0.095), sqrt(n / 2) * 3.06 * T * RE / sqrt(0.053)
RK, RF = proved(bits(14.2 * SK + 400 * n)), proved(bits(14.2 * SF * sqrt(n / 2)) + 1)
D = 2 ** max(bits((40 * T * sqrt(n) * 3.06 * T * RE + 3.06 * T * RF) * 32 / 15), bits(256 * sqrt(T) * SF))
BO = T * RK + 400 * n * T * T
NEED = max(14 * (BV * BV + P / 2) + P * (4 * BD + 4 * T * RD + 7 * 2 ** 20 + 2), 4 * BC + 4 * P * T * RC + 2 * P, 16 * P * (8 * sqrt(T) * OPEN + 4 * BV * BV / P), 2 * D * (2 * BO + 1))
Q2 = prime_below(int(P * sqrt((10.5 ** 2 - 1) / 1.64)), ())
SENT = max(ceil(log2(NEED) - log2(Q2) + 0.02), 84)
Q0 = prime_below(2 ** (SENT // 2), (Q2,))
Q = Q0 * prime_below(2 ** (SENT - SENT // 2), (Q2, Q0)) * Q2
RANGE = dict(s=20, u=20, k=RK, mask=RM, e=RE, e2=RE, f=RF, c=RC, d=RD)
weight = lambda R: (lambda k: (R - lower(11 * k - 1)) // 2 ** (11 * (k - 1)) + 1024 * (k - 1))(limbs(floor(log2(R))))
HALF = (40 * n + n * weight(RK) + 256 * (weight(RM) + 2 * weight(RE) + weight(RF)) + 138 * weight(RD) + 3 * weight(RC)) // 2 + 3
WINDOW = (2 ** 12 + 2 ** 13 * (HALF // 2 ** 13 + 1) + HALF) * Q // P
PINV, QINV = pow(P, -1, Q), pow(Q, -1, P)


def vec(x): return np.array([int(v) for v in x], object)
def const(v): return vec([v] + [0] * (n - 1))
def centre(a, m=Q): return (a + m // 2) % m - m // 2
def uniform(count, m, *label): return (lambda b: vec(int.from_bytes(b[24 * i:24 * i + 24], "little") % m for i in range(count)))(flow(24 * count, *label))
def rng(*label): return np.random.default_rng(list(flow(32, *label)))
def ternary(r, rows, cols): return (r.integers(0, 2, (rows, cols)) - r.integers(0, 2, (rows, cols))).astype(float)
def conj(a): return np.concatenate([a[:1], -a[:0:-1]])


def mul(a, b, m=Q):
    big = lambda v: int.from_bytes(b"".join(int(x % m).to_bytes(35, "little") for x in v), "little")
    f = (big(a) * big(b)).to_bytes(70 * n, "little")
    f = vec(int.from_bytes(f[i:i + 35], "little") for i in range(0, 70 * n, 35))
    return (f[:n] - f[n:]) % m


def by_rows(R, x):
    """Ternary rows on a vector modulo Q."""
    x = x % Q
    return sum(vec(R @ np.array((x >> s) % 2 ** 30, float)) << s for s in range(0, 150, 30)) % Q


def gauss(r, count, sigma, cut=None):
    x = r.normal(0, 1, count)
    if sigma < 2 ** 30:
        x = np.rint(x * sigma)
        while cut and (abs(x) > cut).any():
            x = np.where(abs(x) > cut, np.rint(r.normal(0, sigma, count)), x)
        return vec(x)
    while cut and (abs(x) > cut / sigma).any():
        x = np.where(abs(x) > cut / sigma, r.normal(0, 1, count), x)
    unit = int(sigma) >> 30
    return vec(np.floor(x * 2 ** 30)) * unit + vec(r.random(count) * 2 ** 50) * unit // 2 ** 50


def coset(r, at):
    """Gaussian values of deviation 10.5 P on the classes of 'at' modulo the last prime."""
    base, steps = centre(at, Q2), np.arange(-14, 15)
    w = np.exp(-((np.array(base, float)[:, None] + steps * float(Q2)) / (10.5 * P)) ** 2 / 2).cumsum(1)
    return base + vec(steps[(w < r.random(n)[:, None] * w[:, -1:]).sum(1)]) * Q2


A0, A = uniform(n, Q, "a", 0), {x: uniform(n, Q, "a", x) for x in NAMES}
flat = lambda d: np.concatenate([d[x] for x in NAMES])


class Ideal(Net):
    def __init__(g, seed=0, drop=()):
        super().__init__(seed, drop)
        g.proofs, g.memo, g.outlier = {}, {}, None

    def on(g, rule):
        """A rule on how all parties form a value."""
        g.met.add(rule)
        return rule not in g.drop

    def once(g, f, *key):
        key = (f.__name__, H(key))
        if key not in g.memo:
            g.memo[key] = f()
        return g.memo[key]

    def commit(g, salt, values): return H("com", salt, values if g.on("limbs") else {k: v % P for k, v in values.items()})

    def prove(g, pub, j, com1, com2, t, w):
        """Records what holds of the statement on the witness w."""
        opens = com1 == g.commit(w["salt1"], {k: w[k] for k in "s u k mask".split()}) and com2 == g.commit(w["salt2"], {k: w[k] for k in "e e2 f c d".split()})
        holds = {k for k, b in RANGE.items() if max(abs(w[k])) <= b} | ({"opens"} if opens else set()) | ({"slack"} if max(abs(centre(pub.mix(pub.forms(w)) - t))) <= WINDOW else set())
        token = g.rng.bytes(16)
        g.proofs[token] = (H(pub.digest(), j, com1, com2, t), holds)
        return token

    def read(g, token, pub, j, com1, com2, t):
        key, holds = g.proofs.get(token, (None, set()))
        return holds if key == H(pub.digest(), j, com1, com2, t) else set()


class Public:
    """What a party has taken from the request and the replies, and what it forms from them."""

    def __init__(p, net, shape): p.net, p.shape, p.view, p.views, p.opened, p.given = net, shape, H("run", shape), {}, [], {}
    def take(p, r, **reply): p.view = p.views[r] = H(p.view, reply); p.__dict__.update(reply)
    def digest(p): return p.views[9]
    def once(p, f, *k): return p.net.once(f, p.view, *k)
    def openings(p): return p.shape["first"] + p.shape["second"]
    def checked(p): return range(len(p.openings()) - (not p.net.on("all checked")))
    def factor(p, a): return p.opened[int(a)] if isinstance(a, str) else const(a % P)
    def linear(p, terms, v): return sum(mul(p.factor(a), v[x], P) for x, a in terms) % P

    def d(p, x, y):
        def ds(): return mul(p.c[x], p.c[y]), (mul(p.c[x], A[y]) + mul(A[x], p.c[y])) % Q, mul(A[x], A[y])
        return p.given.get((x, y)) or p.net.once(ds, p.views[1], x, y)

    def public(p, prods): return sum((p.d(x, y)[0] + mul(p.d(x, y)[2], p.O) for x, y in prods), const(0)) % Q
    def hidden(p, prods, s, k): return sum((-mul(p.d(x, y)[1], s) - mul(p.d(x, y)[2], k) for x, y in prods), const(0)) % Q
    def norm_rows(p, shares=None):
        on = np.repeat([x[0] != "y" or p.net.on("all vectors") for x in NAMES], n)
        return (lambda c: p.net.once(lambda: ternary(rng(c), 256, M) * on, c))(H("coin", 1, shares or p.coin1))

    def weights(p, shares=None):
        r, out = rng("coin", 2, shares or p.coin2), []
        for _ in range(3):
            w = [sum(const(0) + np.roll(const(int(e)), int(i)) for i, e in zip(r.integers(0, n, 7), r.choice((-1, 1), 7))) for _ in p.openings()]
            out.append(w if p.net.on("own weights") else w[:1] * len(w))
        return out

    def spare(p, r): return "z%d" % (r if p.net.on("spare") else 0)

    def rows(p, shares=None):
        c = H("coin", 3, shares or p.coin3)
        def draw():
            r = rng(c)
            return dict(tau=[uniform(n, P, c, "tau", i) for i in range(3)], scalar=uniform(3, Q, c, "scalar"), rho=[ternary(r, 46, n) for _ in range(3)],
                        om=[uniform(256, 2 ** 45, c, "om", i) for i in range(4)], R=ternary(r, 256, n))
        return p.net.once(draw, c)

    def gamma(p):
        def gam():
            W, out = p.weights(), []
            for r, tau in enumerate(p.rows()["tau"]):
                f = {x: const(int(x == p.spare(r))) for x in NAMES}
                for i in p.checked():
                    for x, a in p.openings()[i][1]:
                        f[x] = f[x] + mul(W[r][i], p.factor(a), P)
                out.append(flat({x: centre(mul(tau, conj(f[x]), P), P) if f[x].any() else f[x] for x in NAMES}))
            return out
        return p.net.once(gam, p.views[8])

    def shares(p, w, noise=True):
        """The parts of the claims (b), (c) and (d) that read the committed values w."""
        g, W, As = p.rows(), p.weights(), {x: mul(A[x], w["s"]) for x in NAMES}
        b = [om @ (w["mask"] - by_rows(p.norm_rows(), flat(As))) % Q for om in g["om"]]
        c = vec(-p.gamma()[r] @ flat(As) + p.net.on("claim b") * g["scalar"][r] * b[r] for r in range(3))
        hid = [p.hidden(o[0], w["s"], w["k"]) for o in p.openings()]
        d = np.concatenate([by_rows(g["rho"][r], sum(mul(W[r][i], hid[i]) for i in p.checked()) + As[p.spare(r)]) for r in range(3)])
        return vec(b[3:]), (c + P * w["c"] * noise) % Q, (d + P * w["d"] * noise) % Q

    def known(p):
        """The public terms of (b), (c) and (d), which the first party adds."""
        def terms():
            g, W = p.rows(), p.weights()
            b = [om @ (by_rows(p.norm_rows(), flat(p.c)) - p.norm) % Q for om in g["om"]]
            c = vec(p.gamma()[r] @ flat(p.c) - g["tau"][r] @ p.lam[r] % P + p.net.on("claim b") * g["scalar"][r] * b[r] for r in range(3))
            d = [by_rows(g["rho"][r], sum(mul(W[r][i], p.public(p.openings()[i][0]) - p.opened[i]) for i in p.checked()) + p.lam[r] - p.c[p.spare(r)]) for r in range(3)]
            return vec(b[3:]), c % Q, np.concatenate(d)
        return p.net.once(terms, p.views[8])

    def forms(p, w):
        R, (b, c, d) = p.rows()["R"], p.shares(w)
        return np.concatenate([by_rows(R, mul(A0, w["s"])) + w["e"], by_rows(R, D * w["s"] - mul(A0, w["u"])) + w["e2"], by_rows(R, mul(w["s"], p.h) + mul(w["u"], p.b) + D * w["k"]) + w["f"], b, c, d]) % Q

    def totals(p):
        R, (b, c, d) = p.rows()["R"], p.known()
        return np.concatenate([by_rows(R, p.b), by_rows(R, p.h), by_rows(R, p.o), -b, p.sc - c, p.sd - d]) % Q

    def chi(p):
        at = p.views[9 if p.net.on("rows read") else 8]
        def draw():
            keep = np.repeat([int(p.net.on("claim " + x)) for x in "a1 a2 a3 b c d".split()], [256, 256, 256, 1, 3, 138]).astype(object)
            return [uniform(910, Q, "combinations", at, i) * keep for i in range(MIX)]
        return p.net.once(draw, at)

    def mix(p, claims): return vec(x @ claims % Q for x in p.chi())


def form(x, count, m):
    if not (isinstance(x, np.ndarray) and x.shape == (count,) and all(0 <= v < m for v in x)):
        raise Refused("form")
    return x


class Signer(Party):
    """One party. All values before the verdict follow from the open seed and the replies, but for commitments and proofs."""

    def __init__(s, net, j, corrupt=False, seed=None):
        super().__init__(net, j, corrupt)
        s.j, s.replay, s.seed, s.stage, s.silent, s.tweak = j, seed is not None, seed or s.fresh(48), 0, False, lambda s, r: None
        s.coins = {k: flow(48, "share", s.seed, k) for k in (1, 2, 3)}

    def turn(s, r, entries=None):
        if s.stage != r or entries is not None and (tuple(entries) != S or not (s.replay or s.corrupt) and plain(entries[s.j]) != plain(s.entry)):
            raise Refused("order or own entry")
        s.stage = None      # a refusal below ends the run

    def done(s, r, entry=None, **sums):
        s.stage, s.entry = r + 1, entry
        return dict(entry=entry, **sums)

    def coin(s, k, shares):
        s.need(coin_hash=all(H("hash", k, j, shares[j]) == s.pub.entries[j]["hashes"][k - 1] for j in S))
        return shares

    @step("k")
    def ask(s, k):
        """A request for a share of a coin before its round."""
        s.need(**{"coin_%d_late" % k: False})
        return s.coins[k]

    @step("shape")
    def start(s, shape):
        s.turn(0)
        s.need(shape=shape == SHAPE)
        s.pub, r, w = Public(s.net, shape), rng("upload", s.seed), {}
        w["s"], w["u"], s.e, s.e2 = gauss(r, n, 2, 20), gauss(r, n, 2, 20), gauss(r, n, 2), gauss(r, n, 2)
        s.k, s.f, w["mask"], w["salt1"], w["salt2"], s.w = gauss(r, n, SK), gauss(r, n, SF), gauss(r, 256, MASK), s.net.rng.bytes(48), s.net.rng.bytes(48), w
        s.tweak(s, 0)
        w.setdefault("k", s.k - centre(mul(w["s"], w["s"])))
        s.f2 = s.f - centre(mul(w["s"], s.e2) + mul(w["u"], s.e))
        As = {x: mul(A[x], w["s"]) for x in NAMES}
        s.v = {x: coset(r, -As[x]) for x in NAMES}
        s.tweak(s, 1)
        com1 = s.net.commit(w["salt1"], {k: w[k] for k in "s u k mask".split()})
        return s.done(0, dict(hashes=tuple(H("hash", k, s.j, s.coins[k]) for k in (1, 2, 3)), com1=com1), b=(mul(A0, w["s"]) + s.e) % Q, h=(D * w["s"] - mul(A0, w["u"]) + s.e2) % Q,
                      c={x: (As[x] + s.v[x]) % Q // Q2 for x in NAMES})

    @step("entries", "b", "h", "c")
    def square(s, entries, b, h, c):
        s.turn(1, entries)
        s.pub.take(1, entries=entries, b=form(b, n, Q), h=form(h, n, Q), c={x: form(c[x], n, Q // Q2) * Q2 for x in NAMES})
        return s.done(1, s.coins[1], o=(mul(s.w["s"], h) + mul(s.w["u"], b) + D * s.w["k"] + s.f2) % Q)

    @step("entries", "o")
    def norm(s, entries, o):
        s.turn(2, entries)
        s.pub.take(2, coin1=s.coin(1, entries), o=form(o, n, Q))
        s.pub.O = (centre(o) + D // 2) // D
        s.need(near=max(abs(centre(o) - D * s.pub.O)) <= D // 32, bound_O=max(abs(s.pub.O)) <= BO)
        return s.done(2, None, norm=(by_rows(s.pub.norm_rows(), flat(s.v)) + s.w["mask"]) % Q)

    def term(s, prods, terms, *use):
        """The term of step 4 on the torus, times P Q."""
        own = sum((centre(mul(s.v[x], s.v[y])) for x, y in prods), const(0))
        X = s.pub.hidden(prods, s.w["s"], s.w["k"]) - own + (s.pub.public(prods) if s.j == S[0] else 0)
        l = own + (s.pub.linear(terms, s.v) if terms else 0)
        return (P * (PINV * X % Q) + Q * (-QINV * l % P) + P * gauss(rng("noise", s.seed, use), n, OPEN)) % (P * Q)

    def open(s, layer): return tuple(s.term(*o, layer, i) * 2 ** TOP // (P * Q) for i, o in enumerate(s.pub.shape[layer]))

    def decode(s, sums, layer):
        for x in (sums[i] for i in range(len(s.pub.shape[layer]))):
            x = (2 * form(x, n, 2 ** TOP) + T) * P
            k = (x + 2 ** TOP) // 2 ** (TOP + 1)
            s.need(decode=max(abs(x - k * 2 ** (TOP + 1))) * 100 <= 49 * 2 ** (TOP + 1))
            s.pub.opened.append(-Q * k % P)

    @step("norm", "d?")
    def first(s, norm, d=None):
        s.turn(3)
        s.pub.given = {} if s.keeps("own products") else d or {}
        s.pub.take(3, norm=form(norm, 256, Q))
        s.need(norm=sum(centre(norm) ** 2) <= 27.4 * BV * BV)
        last = [s.term((xy,), (), "last", i) for i, xy in enumerate(s.pub.shape["last"])]
        s.whole, s.frac = [x // Q for x in last], last[0] % Q
        return s.done(3, None, top=s.open("first"), low=tuple(x % Q * 2 ** BETA // Q for x in last))

    @step("top", "low")
    def second(s, top, low):
        s.turn(4)
        s.pub.take(4, top1=top, low=low)
        s.decode(top, "first")
        s.tags = [-Q * (x + ((2 * form(g, n, P) + T + 2 ** BETA) // 2 ** (BETA + 1) if s.j == S[0] else 0)) % P for x, g in zip(s.whole, low, strict=True)]
        return s.done(4, None, top=s.open("second"))

    @step("top", "opened?")
    def fixed(s, top, opened=None):
        s.turn(5)
        s.pub.take(5, top2=top)
        s.decode(top, "second")
        if not s.keeps("own decode") and opened is not None:
            s.pub.opened[3] = opened
        return s.done(5, s.coins[2])

    @step("entries")
    def weigh(s, entries):
        s.turn(6, entries)
        p = s.pub
        p.take(6, coin2=s.coin(2, entries))
        W = p.weights()
        return s.done(6, None, lam=tuple((sum(mul(W[r][i], p.linear(p.openings()[i][1], s.v), P) for i in p.checked()) + s.v[p.spare(r)]) % P for r in range(3)))

    @step("lam")
    def weighed(s, lam):
        s.turn(7)
        s.pub.take(7, lam=[form(lam[r], n, P) for r in range(3)])
        return s.done(7, s.coins[3])

    @step("entries")
    def claims(s, entries):
        s.turn(8, entries)
        p, w, r = s.pub, s.w, rng("integers", s.seed)
        p.take(8, coin3=s.coin(3, entries))
        g, W = p.rows(), p.weights()
        own = [sum((mul(s.v[x], s.v[y]) for x, y in o[0]), const(0)) for o in p.openings()]
        own = np.concatenate([centre(by_rows(g["rho"][k], sum(mul(W[k][i], own[i]) for i in p.checked()))) for k in range(3)])
        w["c"], w["d"] = gauss(r, 3, SC), gauss(r, 138, SD, 10.5 * SD) - own // P
        w["e"], w["e2"], w["f"] = (centre(by_rows(g["R"], x)) for x in (s.e, s.e2, s.f2))
        if s.net.outlier == s.j:
            w["c"][0] = RC + 1
        s.tweak(s, 8)
        s.need(own_range=all(max(abs(w[k])) <= b for k, b in RANGE.items()))
        _, c, d = p.shares(w)
        _, c0, d0 = p.known() if s.j == S[0] else (0, 0, 0)
        return s.done(8, s.net.commit(w["salt2"], {k: w[k] for k in "e e2 f c d".split()}), sc=(c + c0) % Q, sd=(d + d0) % Q)

    @step("entries", "sc", "sd")
    def listing(s, entries, sc, sd):
        s.turn(9, entries)
        p = s.pub
        p.take(9, com2=entries, sc=form(sc, 3, Q), sd=form(sd, 138, Q))
        s.tweak(s, 9)
        t, coms = p.mix(p.forms(s.w)), getattr(s, "coms", {})
        t = getattr(s, "false", t)
        if s.replay:
            return s.done(9, dict(t=t))
        at = (p, s.j, coms.get("com1", p.entries[s.j]["com1"]), coms.get("com2", entries[s.j]), t)
        proof = s.net.prove(*at, s.w)
        s.silent = True
        s.need(own_proof=len(s.net.read(proof, *at)) == len(RANGE) + 2)
        s.silent = False
        return s.done(9, dict(t=t, proof=proof, **coms))

    def holds(s, j, e):
        com1 = s.pub.entries[j]["com1"] if s.keeps("first commitment") else e.get("com1", s.pub.entries[j]["com1"])
        com2 = s.pub.com2[j] if s.keeps("second commitment") else e.get("com2", s.pub.com2[j])
        return s.net.read(e["proof"], s.pub, j, com1, com2, form(e["t"], MIX, Q))

    @step("entries", "total?", "wanted?")
    def verdict(s, entries, total=None, wanted=None):
        s.turn(10, entries)
        p, holds = s.pub, [s.holds(j, e) for j, e in entries.items()]
        s.need(proofs=all("opens" in h for h in holds), **{"range_" + k: all(k in h for h in holds) for k in (*RANGE, "slack")})
        total = sum(e["t"] for e in entries.values()) % Q if s.keeps("own sum") or total is None else total
        wanted = p.mix(p.totals()) if s.keeps("own totals") or wanted is None else wanted
        c, d = centre(p.sc), centre(p.sd)
        s.need(listed_sum=list(total) == list(wanted), multiple_c=not (c % P).any(), bound_c=max(abs(c)) <= BC, multiple_d=not (d % P).any(), bound_d=max(abs(d)) <= P * BD)
        return s.done(10, True)


STEPS = "start square norm first second fixed weigh weighed claims listing verdict".split()
MODULI = dict(b=Q, h=Q, c=Q // Q2, o=Q, norm=Q, top=2 ** TOP, low=P, lam=P, sc=Q, sd=Q)


def add(xs, m):
    if isinstance(xs[0], dict):
        return {k: add([x[k] for x in xs], m) for k in xs[0]}
    return tuple(add(list(y), m) for y in zip(*xs)) if isinstance(xs[0], tuple) else sum(xs) % m


class Run:
    """The coordinator. lie(run, r, reply) changes the reply to round r, tweak what a cheater holds and talk what it sends."""

    def __init__(w, net, corrupt=(), shape=SHAPE, lie=None, tweak=None, talk=None):
        w.net, w.p, w.sent, w.replies = net, {j: Signer(net, j, j in corrupt) for j in S}, [], [dict(shape=shape)]
        w.good, w.bad, w.judge = [j for j in S if j not in corrupt], list(corrupt), Party(net, "coordinator")
        for j in corrupt:
            w.p[j].tweak = tweak or w.p[j].tweak
        for r, name in enumerate(STEPS):
            w.sent.append({j: getattr(p, name)(**w.replies[r]) for j, p in w.p.items()})
            if talk:
                talk(r, w.sent[r][w.bad[-1]])
            if None in w.sent[r].values() or r == 10:
                break
            m = w.sent[r]
            reply = {k: add([m[j][k] for j in S], MODULI[k]) for k in m[1] if k != "entry"} | ({} if m[1]["entry"] is None else dict(entries={j: m[j]["entry"] for j in S}))
            if lie:
                lie(w, r, reply)
            w.replies.append(reply)
        w.passed = len(w.sent) == 11 and all(w.sent[10][j] for j in w.good)

    @property
    def pub(w): return w.p[(w.bad or w.good)[0]].pub      # public values only
    def plain(w, x): return centre(w.pub.c[x] - mul(A[x], sum(p.w["s"] for p in w.p.values()))) % P
    def true(w, i): return (lambda o, v: (sum((mul(v[x], v[y], P) for x, y in o[0]), const(0)) + w.pub.linear(o[1], v)) % P)(w.pub.openings()[i], {x: w.plain(x) for x in NAMES})
    def false(w): return w.passed and any(list(w.p[w.good[0]].pub.opened[i]) != list(w.true(i)) for i in range(4))

    def named(w):
        """The findings of an honest coordinator after a failed run."""
        if len(w.sent) > 9 and w.judge.keeps("judge proof"):
            p = next(x.pub for x in w.p.values() if 9 in x.pub.views)
            out = [j for j, m in w.sent[9].items() if m and len(w.net.read(m["entry"]["proof"], p, j, w.sent[0][j]["entry"]["com1"], w.sent[8][j]["entry"], m["entry"]["t"])) < len(RANGE) + 2]
            if out:
                return out
        cut = lambda r, m: m and {k: ({a: b for a, b in v.items() if a in ("hashes", "t")} if isinstance(v, dict) else None if r == 8 else v) if k == "entry" else v for k, v in m.items()}
        out = []
        for j, p in w.p.items():
            again = Signer(w.net, j, seed=p.seed)
            if not p.silent and any(plain(cut(r, getattr(again, STEPS[r])(**w.replies[r]))) != plain(cut(r, m[j])) for r, m in enumerate(w.sent[:10])):
                out.append(j)
        return out


def solve(rows, rhs, m):
    """One solution of a linear system modulo m, or None."""
    a, at = np.concatenate([rows, rhs[:, None]], 1) % m, []
    for c in range(rows.shape[1]):
        i = len(at)
        hit = next((k for k in range(i, len(a)) if a[k, c]), None)
        if hit is not None:
            a[[i, hit]] = a[[hit, i]]
            a[i, c:] = a[i, c:] * pow(int(a[i, c]), -1, m) % m
            col = a[:, c].copy()
            col[i] = 0
            a[:, c:] = (a[:, c:] - np.outer(col, a[i, c:])) % m
            at.append(c)
    x = np.zeros(rows.shape[1], object)
    x[at] = a[:len(at), -1]
    return None if a[len(at):, -1].any() else x


def short(cols, want, size, found={}):
    """A z of about 'size' bits with cols z near want modulo Q, by integral LLL and rounding."""
    key = H(cols, want)
    if key in found:
        return found[key]
    k, cut = cols.shape[1], WINDOW.bit_length() - size - 9
    unit, line = 2 ** 9, lambda x: [int(v >> cut) for v in x]
    b = [[0] * k + line(Q * (np.arange(MIX) == i).astype(object)) for i in range(MIX)] + [[unit * (i == j) for j in range(k)] + line(x) for i, x in enumerate(cols.T)]
    b = [x + [0] for x in b] + [[0] * k + line(-want % Q) + [1]]
    N = len(b)
    d, lam = [1] * (N + 1), [[0] * N for _ in b]

    def gram(i):
        for j in range(i + 1):
            u = sum(x * y for x, y in zip(b[i], b[j]))
            for t in range(j):
                u = (d[t + 1] * u - lam[i][t] * lam[j][t]) // d[t]
            if j < i:
                lam[i][j] = u
            else:
                d[i + 1] = u

    def reduce(i, j):
        if 2 * abs(lam[i][j]) > d[j + 1]:
            r = (2 * lam[i][j] + d[j + 1]) // (2 * d[j + 1])
            b[i] = [x - r * y for x, y in zip(b[i], b[j])]
            lam[i][j] -= r * d[j + 1]
            for t in range(j):
                lam[i][t] -= r * lam[j][t]
    gram(0)
    i, top = 1, 0
    while i < N:
        if i > top:
            top = i
            gram(i)
        reduce(i, i - 1)
        if i < N - 1 and 10 * d[i + 1] * d[i - 1] < 9 * d[i] ** 2 - 10 * lam[i][i - 1] ** 2:
            b[i], b[i - 1] = b[i - 1], b[i]
            lam[i][:i - 1], lam[i - 1][:i - 1] = lam[i - 1][:i - 1], lam[i][:i - 1]
            x = lam[i][i - 1]
            B = (d[i - 1] * d[i + 1] + x * x) // d[i]
            for t in range(i + 1, top + 1):
                y = lam[t][i]
                lam[t][i] = (d[i + 1] * lam[t][i - 1] - x * y) // d[i]
                lam[t][i - 1] = (B * y + x * lam[t][i]) // d[i + 1]
            d[i] = B
            i = max(1, i - 1)
        else:
            for j in range(i - 2, -1, -1):
                reduce(i, j)
            i += 1
    found[key] = vec(b[-1][:k]) // unit
    return found[key]


def move(top, eps): return (top + (-QINV * eps % P * 2 ** (TOP + 1) + P) // (2 * P)) % 2 ** TOP
def put(t, i, x): return t[:i] + (x,) + t[i + 1:]
AT = dict(c=slice(769, 772), d=slice(772, 910))


def shifted(net, how, corrupt=()):
    """The coordinator shifts a checked opening. Gives True if a false value passes."""
    eps, st = [0 * const(0), const(-Q if how.startswith("wrap") else 1), const(-1 if how == "pair" else 0), const(0)], {}
    if how == "left out":
        eps[1], eps[3] = eps[3], eps[1]

    def early(w, k): return (lambda x: None if None in x.values() else x)({j: p.ask(k=k) for j, p in w.p.items()})

    def lie(w, r, rep):
        p, x = w.pub, w.p[S[-1]]
        if r == 3 and how == "coin 2" and (sh := early(w, 2)):
            W = p.weights(sh)
            det = lambda c: sum(e * mul(W[0][c[a]], mul(W[1][c[b]], W[2][c[3 - a - b]], P), P) for a, b, e in ((0, 1, 1), (0, 2, -1), (1, 0, -1), (1, 2, 1), (2, 0, 1), (2, 1, -1)))
            eps[:] = [(-1) ** i * det([c for c in range(4) if c != i]) % P for i in range(4)]
        if r in (3, 4):
            rep["top"] = tuple(move(t, eps[i + 3 * (r == 4)]) for i, t in enumerate(rep["top"]))
        if r == 6 and (how in ("c", "multiple c", "range c", "wrap c") or how == "coin 3" and (sh := early(w, 3))):
            lam = [mul(W[1], eps[1], P) for W in p.weights()]
            if how == "coin 3":
                g = p.rows(sh)
                lam = [l + solve(np.vstack([g["rho"][k].astype(int).astype(object), g["tau"][k]]), vec([0] * 46 + [-g["tau"][k] @ l]), P) for k, l in enumerate(lam)]
            rep["lam"] = tuple((a + b) % P for a, b in zip(rep["lam"], lam))
        if r == 8 and how.startswith("wrap"):
            k = how[-1]
            step_ = np.sign(centre(centre(rep["s" + k]) * QINV, P)) * RANGE[k] - x.w[k]
            x.w[k], rep["s" + k] = x.w[k] + step_, (rep["s" + k] + P * step_) % Q
        if r == 8 and how in ("c", "d", "range c", "range d", "proof", "sum", "total", "wanted", "rows", "late", "limbs", "other", "key"):
            k = "c" if how.endswith("c") else "d"
            err = -(centre(rep["s" + k]) % P)
            if how == "rows":
                chi = np.array([uniform(910, Q, "combinations", p.views[8], i)[AT["d"]] for i in range(MIX)])
                err[:16] += P * short(P * chi[:, :16] % Q, -chi @ err % Q, 40)
            rep["s" + k], st["err"] = (rep["s" + k] + err) % Q, np.concatenate([vec([0] * AT[k].start), err, vec([0] * (910 - AT[k].stop))])
            if how.startswith("range"):
                x.w[k] = centre(x.w[k] + err * PINV)
        if r == 8 and how[:4] in ("rang", "wrap"):
            rep["entries"][x.j] = net.commit(x.w["salt2"], {k: x.w[k] for k in "e e2 f c d".split()})
        if r == 9 and how in ("total", "wanted"):
            rep[how] = p.mix(p.totals()) if how == "total" else sum(e["t"] for e in rep["entries"].values()) % Q

    def tweak(s, r):
        if r == 9 and s.j == S[-1] and how in ("proof", "rows", "late", "limbs", "other", "key"):
            s.false = s.pub.mix(s.pub.forms(s.w) + st["err"])
        if r == 9 and s.j == S[-1] and how in ("late", "limbs", "other"):
            k, unit, size = (30, P, 25) if how == "limbs" else (16, 1, 40)
            s.w["d"][:k] += unit * short(P * unit * np.array([x[AT["d"]][:k] for x in s.pub.chi()]) % Q, s.pub.mix(st["err"]), size)
            s.coms = dict(com2=net.commit(s.w["salt2"], {k: s.w[k] for k in "e e2 f c d".split()})) if how == "late" else {}
        if r == 9 and s.j == S[-1] and how == "key":      # it moves k' inside its range once the combinations are known, and commits again
            zero = {k: 0 * v for k, v in s.w.items() if k[:4] != "salt"}
            s.w["k"][:44] += short(np.array([s.pub.mix(s.pub.forms(dict(zero, k=np.roll(const(1), i)))) for i in range(44)]).T, s.pub.mix(st["err"]), 18)
            s.coms = dict(com1=net.commit(s.w["salt1"], {k: s.w[k] for k in "s u k mask".split()}))
    return Run(net, corrupt, lie=lie, tweak=tweak).false()


def ground(net):
    """A cheater picks its share of coin 2 after the others, so that the first byte of the coin is 77."""
    def lie(w, r, rep):
        if r == 5:
            tries = ({**rep["entries"], 3: net.rng.bytes(48)} for _ in iter(int, 1))
            rep["entries"] = next(sh for sh in tries if flow(1, "coin", 2, sh) == bytes([77]))
    w = Run(net, (3,), lie=lie)
    return w.passed and all(flow(1, "coin", 2, w.p[j].pub.coin2) == bytes([77]) for j in w.good)


def bare(net):
    w = Run(net, shape=dict(SHAPE, first=put(SHAPE["first"], 0, ((), (("x1", 1),)))))
    return w.passed and list(w.pub.opened[0]) == list(w.plain("x1"))


def spent(net):
    """Two masked sums of linear parts under one spare vector show a sum on hidden products."""
    w = Run(net)
    p, W = w.pub, w.pub.weights()
    seen = sum(mul(W[0][i] - W[1][i], p.opened[i], P) for i in range(4)) - p.lam[0] + p.lam[1]
    return w.passed and not ((seen - sum(mul(W[0][i] - W[1][i], mul(w.plain(o[0][0][0]), w.plain(o[0][0][1]), P), P) for i, o in enumerate(p.openings()))) % P).any()


def loud(net, how, h):
    """A noise of about Q/P on a vector of last products. The low bits of the honest party then show the top of each coefficient of the hidden vector."""
    st = dict(d={x: const(int(x == "y1")) for x in NAMES})

    def lie(w, r, rep):
        if r == 0:
            if how == "coin 1" and None not in (sh := {j: p.ask(k=1) for j, p in w.p.items()}).values():
                R, at = w.pub.norm_rows(sh).astype(int).astype(object), NAMES.index("y1") * n
                x = solve(R[:, at + n:at + 5 * n], -R[:, at], P)
                st["d"].update({"y%d" % (k + 2): x[k * n:k * n + n] for k in range(4)})
            st["d"] = {x: (2 * Q * v + P * Q2) // (2 * P * Q2) for x, v in st["d"].items()}
            rep["c"] = {x: (rep["c"][x] + st["d"][x]) % (Q // Q2) for x in NAMES}
        if r == 2:
            st["rows"] = by_rows(w.pub.norm_rows(), flat(st["d"]) * Q2)
            rep["norm"] = (rep["norm"] + st["rows"] * (how in ("norm", "coin 1"))) % Q

    def tweak(s, r):
        if r == 8 and how == "mask" and s.j == S[-1]:
            s.w["mask"] = centre(s.w["mask"] - st["rows"])
            s.coms = dict(com1=net.commit(s.w["salt1"], {k: s.w[k] for k in "s u k mask".split()}))
    w = Run(net, [j for j in S if j != h], lie=lie, tweak=tweak)
    if not w.passed:
        return False
    seen = [Fraction(2 * g + 1, 2 ** (BETA + 1)) + Fraction(f, Q) - Fraction(x, P) for g, f, x in zip(w.sent[3][h]["low"][0], sum(w.p[j].frac for j in w.bad), w.plain("x2"))]
    return all(abs(x - round(x)) < Fraction(3, 16) for x in seen)


def keyed(net, how, h):
    """False sums or wide keys of cheaters show the key of the honest party, and with it all its shares."""
    m, m2 = D // 512, int(4 * SK)

    def lie(w, r, rep):
        if r == 0 and how[0] in "bh":
            rep[how[0]] = (rep[how[0]] + const(m)) % Q
        if r == 1 and how[0] == "O":
            rep["o"] = (rep["o"] + const(D if how != "O near" else D // 2 + D // 64)) % Q
        if r in (3, 4) and how[0] == "O":      # it takes the false term out of the openings
            rep["top"] = tuple((t - PINV * sum(w.pub.d(x, y)[2] for x, y in o[0]) % Q * 2 ** TOP // Q) % 2 ** TOP for t, o in zip(rep["top"], SHAPE["first" if r == 3 else "second"]))

    def tweak(s, r):
        last = s.j == max(j for j in S if j != h)
        if r == 0:
            s.w["s"], s.w["u"], s.e, s.e2, s.k, s.f = const(m2 * (last and how[0] == "s")), const(m * (last and how == "u")), const(0), const(0), const(0), const(0)
            if how == "s, O":
                s.w["k"] = const(0)
        if r == 8 and last and how in ("b image", "h image", "O image"):
            k = dict(b="e", h="e2", O="f")[how[0]]
            s.w[k] = s.w[k] + centre(by_rows(s.pub.rows()["R"], const(D if k == "f" else m)))
    w = Run(net, [j for j in S if j != h], lie=lie, tweak=tweak)
    if not w.passed or how[0] == "O":
        return w.passed
    up, sc, uc = w.sent[0][h], sum(w.p[j].w["s"] for j in w.bad), sum(w.p[j].w["u"] for j in w.bad)
    z = centre(w.sent[1][h]["o"] + mul(uc, up["b"]) + mul(sc, up["h"]))
    x = (centre(z, D) + m // 2) // m
    if how[0] == "b":
        x = (centre(up["h"] + mul(A0, x)) + D // 2) // D
    if how == "u":
        x = centre(solve(np.array([mul(A0, np.roll(const(1), i), Q2) for i in range(n)]).T, (up["b"] - x) % Q2, Q2), Q2)
    if how[0] == "s":
        x = (z + D * m2) // (2 * D * m2)
    return max(abs(centre(up["c"]["x1"] * Q2 - mul(A["x1"], x)) - w.p[h].v["x1"])) == 0


def handed(net):
    """The reply names the factors of last products. Their low bits then show the key of a party."""
    w = Run(net, lie=lambda w, r, rep: r == 2 and rep.update(d={xy: (const(0), const(Q * 2 ** k // 41), const(0)) for k, xy in enumerate(SHAPE["last"])}))
    read = lambda cells: next((x for x in range(-20, 21) if x and all(-x * 2 ** k % 41 * 2 ** BETA // 41 == g for k, g in enumerate(cells))), 0)
    return w.passed and [read(c) for c in zip(*w.sent[3][2]["low"])] == list(w.p[2].w["s"])


def copied(net): return Run(net, lie=lambda w, r, rep: r == 4 and rep.update(opened=const(1))).false()


def unnamed(net):
    """A cheater follows its seed and proves on another commitment. The coordinator is honest."""
    w = Run(net, (3,), tweak=lambda s, r: r == 9 and s.w.update(salt1=bytes(48)))
    return not w.passed and not w.named()


def framed(net):
    """An integer of an honest party leaves its range, an event that the play forces."""
    net.outlier = 2
    return 2 in Run(net).named()


def half(net):
    return Run(net, lie=lambda w, r, rep: r == 3 and rep.update(top=put(rep["top"], 1, (rep["top"][1] + 2 ** TOP // (2 * P)) % 2 ** TOP))).false()


def honest(net):
    w = Run(net)
    return w.passed and not w.false() and all(list(sum(p.tags[k] for p in w.p.values()) % P) == list(mul(w.plain(x), w.plain(y), P)) for k, (x, y) in enumerate(SHAPE["last"])) and not w.named()


def known(net):
    """A false sum of low bits and a small shift of a ciphertext pass, and move a last product by values that the coordinator knows."""
    def lie(w, r, rep):
        if r == 0:
            rep["c"]["y1"] = (rep["c"]["y1"] + const(3)) % (Q // Q2)
        if r == 2:
            rep["norm"] = (rep["norm"] + by_rows(w.pub.norm_rows(), flat({x: const(3 * Q2 * (x == "y1")) for x in NAMES}))) % Q
        if r == 3:
            rep["low"] = put(rep["low"], 0, rep["low"][0] + 5 * 2 ** BETA)
    w = Run(net, lie=lie)
    return w.passed and list(sum(p.tags[0] for p in w.p.values()) % P) == list((mul(w.plain("x2"), w.plain("y1"), P) - 5 * Q) % P)


def liar(r0, key):
    def talk(r, m):
        if r == r0:
            x = m[key][0] if isinstance(m[key], tuple) else m[key]
            x[0] = (x[0] + MODULI[key] // 3) % MODULI[key]
    return lambda net: (lambda w: not w.passed and w.named() == [3])(Run(net, (3,), talk=talk))


def other(net):
    w = Run(net, (3,), tweak=lambda s, r: r == 8 and s.w.update(e=s.w["e"] + 1))
    return not w.passed and w.named() == [3]


def pick(seed): return list(MODULI)[seed % 10], (1, P, Q // P, D, D // 64, 2 ** TOP // P, Q // 2, 2 ** BETA)[seed // 10]


def free(seed):
    """One free sum moves by a value from a list. Gives whether the run passed, and whether a false value did."""
    net, (key, by) = Ideal(seed), pick(seed)

    def lie(w, r, rep):
        if key in rep and (key != "top" or r == 3):
            x = rep[key]["x1"] if key == "c" else rep[key][0] if isinstance(rep[key], tuple) else rep[key]
            x[seed % 3] = (x[seed % 3] + by) % MODULI[key]
    w = Run(net, lie=lie)
    return w.passed, w.false()


def check(text, ok): print(("ok    " if ok else "FAIL  ") + text, flush=True)
def sh(how, *corrupt): return [lambda net: shifted(net, how, corrupt)]
def both(f, how): return [lambda net, h=h: f(net, how, h) for h in (1, 2)]


TABLE = (("shape", "the circuit is formed: a request opens a hidden vector", [bare]),
         ("coin 1 late", "coin 1 follows the sums of the upload: a hidden vector shows in part", both(loud, "coin 1")[:1]), ("norm", "the norm: the same", both(loud, "norm")), ("claim b", "claim (b): the same", both(loud, "b")),
         ("all vectors", "the rows of the norm cover all vectors: the same", both(loud, "b")),
         ("first commitment, range mask", "the first commitment and the range of its mask: the same", both(loud, "mask")),
         ("claim a1", "claim (a) on b: the key of the honest party shows", both(keyed, "b")), ("claim a2", "claim (a) on h: the same", both(keyed, "h")),
         ("range e", "the range on images of e: the same", both(keyed, "b image")), ("range e2", "the range on images of e': the same", both(keyed, "h image")), ("range u", "the range on u: the same", both(keyed, "u")),
         ("range s, bound O", "the range on s and the bound on O: the same", both(keyed, "s, O")), ("range s, range k", "the ranges on s and k': the same", both(keyed, "s, k")),
         ("own products", "a party forms the factors of a product: the same", [handed]),
         ("spare", "a spare vector for each repetition: a sum on hidden products shows", [spent]),
         ("all checked", "all openings are checked: a false opening passes", sh("left out")), ("own weights", "a weight for each ring element: the same", sh("pair")),
         ("coin 2 late", "coin 2 follows all openings: the same", sh("coin 2")), ("coin 3 late", "coin 3 follows the masked sums: the same", sh("coin 3")),
         ("claim c", "claim (c): the same", sh("c")), ("claim d", "claim (d): the same", sh("d")), ("multiple c", "sums of (c) are multiples of P: the same", sh("multiple c")), ("multiple d", "sums of (d) are: the same", sh("multiple d")),
         ("range c", "the range on integers of (c): the same", sh("range c", 3)), ("range d", "the range on integers of (d): the same", sh("range d", 3)),
         ("rows read", "combinations read sums and commitments: the same", sh("rows", 3)), ("first commitment", "the first commitment from its entry: the same", sh("key", 3)),
         ("second commitment", "the second commitment from its entry: the same", sh("late", 3)), ("limbs", "commitments hold whole integers: the same", sh("limbs", 3)),
         ("proofs", "a proof opens the commitments: the same", sh("other", 3)), ("range slack", "the range on the slack: the same", sh("proof", 3)), ("listed sum", "listed values meet the totals: the same", sh("sum")),
         ("own sum", "a party adds listed values: the same", sh("total")), ("own totals", "a party forms the totals: the same", sh("wanted")),
         ("coin hash", "hashes of coin shares: a cheater sets a byte of a coin", [ground]),
         ("judge proof", "the coordinator tests proofs: a failed run names nobody", [unnamed]), ("own range, own proof", "a stop on a range, and the test of the own proof: an honest party is named", [framed]))
IDLE = (("near", "the distance of o from a multiple of D", both(keyed, "O near")), ("claim a3", "claim (a) on o", both(keyed, "O")), ("range f", "the range on images of f'", both(keyed, "O image")),
        ("bound O", "the bound on O alone", both(keyed, "s, O")), ("range s", "the range on s alone", both(keyed, "s, O") + both(keyed, "s, k")), ("range k", "the range on k' alone", both(keyed, "s, k")),
        ("range mask", "the range of the mask alone", both(loud, "mask")), ("decode", "the distance 0.49/P", [half]), ("own decode", "the own decoding", [copied]),
        ("bound c", "the bound on sums of (c), which the try does not reach", sh("wrap c", 2, 3)), ("bound d", "the bound on sums of (d), the same", sh("wrap d", 2, 3)),
        ("own range", "the stop on a range alone", [framed]), ("own proof", "the test of the own proof alone", [framed]))

if __name__ == "__main__":
    print("degree %d, %d vectors, %d parties; log2 of Q, D, B_v, B_O, B_c, B_d, R_c, R_d and of the share of Q in which a listed value may stray: %s; beta %d" % (n, len(NAMES), T, " ".join("%.1f" % log2(x) for x in (Q, D, BV, BO, BC, BD, RC, RD, WINDOW / Q)), BETA))
    check("the conditions 1 to 4 of the appendix hold at this degree", 123 * RE * T * T * sqrt(n) + 2 * T * RF <= 15 * D / 32 and Q > NEED and Q > 8 * (BV + 2 * sqrt(T) * OWN) ** 2 + 8 * T * OWN ** 2 + 192 * P * T * OPEN)
    lies = [liar(*x) for x in ((0, "b"), (0, "h"), (1, "o"), (2, "norm"), (3, "top"), (4, "top"), (6, "lam"), (8, "sc"), (8, "sd"))]
    out = [free(i) for i in range(80) if pick(i)[1] % MODULI[pick(i)[0]]]      # a step of zero is no move
    check("%d moves of one free sum: %d runs passed, none with a false opening" % (len(out), sum(a for a, _ in out)), not any(b for _, b in out))
    controls(check, TABLE, IDLE, [honest] * 3 + [known, other] + lies, Ideal)
