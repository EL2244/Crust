"""Values for tables_absent_inputs.py. At small size a value is a form over a small field that also has a number, so tests read numbers and the rank of the view shows what leaks.
At full size values lie in GR(2^17, 5), GR(2^64, 5), GF(2^260) and F_q. Holder j is the node j, and slot t is the node -1 - t."""
from functools import lru_cache
from types import SimpleNamespace as Box

import _absent_refresh as AR
from _inputs_kit import *

P, U, q = PRIME, np.uint64, AR.q
slots = lambda n: [-1 - t for t in range(n)]


class Blind(Exception):
    """A play asked for a key or a value that the view does not give."""


class Forms(Net):
    def __init__(n, seed=0, drop=(), full=False):
        super().__init__(seed, drop)
        n.val, n.prod, n.shut, n.seen, n.piv, n.pubs, n.links, n.made, n.bad, n.places = [1], {}, [], None, {}, {}, set(), {}, [], []
        n.S, n.had = (Full if full else Small)(n), set()

    def new(n, v):
        n.val.append(int(v) % P)
        return len(n.val) - 1

    def stream(n, key, count, *label, bound=0):
        at = repr(plain(label))
        for i in range(count):
            if (key, at, i) not in n.var:
                x = int.from_bytes(flow(8, key, at, i), "little")
                n.var[key, at, i] = n.new(x % (2 * bound + 1) - bound if bound else x)
        return np.array([Lin({n.var[key, at, i]: 1}) for i in range(count)], object)

    def secret(n, values):
        n.keyvars += [n.new(v) for v in values]
        return np.array([Lin({k: 1}) for k in n.keyvars[-len(values):]], object)

    def show(n, x):
        if not isinstance(x, Lin): return super().show(x)
        if x not in n.had:
            n.had.add(x), n.forms.append(x)
        return x

    def num(n, x): return sum(c * n.val[k] for k, c in x.c.items()) % P

    def raw(n, x):
        """The numbers of a message, which hashes and tests read."""
        if isinstance(x, Lin): return n.num(x)
        if isinstance(x, dict): return {k: n.raw(v) for k, v in x.items()}
        if isinstance(x, (list, tuple)) or isinstance(x, np.ndarray) and x.dtype == object: return [n.raw(y) for y in x]
        return x

    def mul(n, a, b):
        if a.c.keys() <= {0} or b.c.keys() <= {0}:
            return b * n.num(a) if a.c.keys() <= {0} else a * n.num(b)
        k = n.new(n.num(a) * n.num(b))
        n.prod[k] = a, b
        return Lin({k: 1})

    def seal(n, x, *label):
        """A key that hashes a value. The adversary has it once the view fixes the value."""
        key = H("seal", n.raw(x), label)
        if x.dtype == object:
            n.shut.append((x, key))
        return key

    def rank(n, k): return (3, k) if isinstance(k, tuple) else (1 if k in n.key else 2, (k,))

    def reduce(n, r, piv):
        r = dict(r)
        while (at := [k for k in r if k in piv]):
            k = max(at, key=n.rank)
            t = r[k]
            for y, c in piv[k].items():
                v = (r.get(y, 0) - t * c) % P
                if v: r[y] = v
                else: r.pop(y, None)
        return r

    def free(n, x): return n.reduce({k: c for k, c in x.c.items() if k not in n.open and k not in n.prod}, n.piv)

    def spread(n, x):
        """A form with its products written out in the values that the view leaves free."""
        r = n.free(x)
        for k in x.c.keys() & n.prod.keys():
            (a, b), t = n.prod[k], x.c[k]
            a1, b1 = n.free(a), n.free(b)
            a0, b0 = (n.num(y) - sum(c * n.val[i] for i, c in z.items()) for y, z in ((a, a1), (b, b1)))
            terms = [(i, c * b0) for i, c in a1.items()] + [(i, c * a0) for i, c in b1.items()] + [((min(i, j), max(i, j)), c * d) for i, c in a1.items() for j, d in b1.items()]
            for i, c in terms:
                r[i] = (r.get(i, 0) + t * c) % P
        return {k: c for k, c in r.items() if c}

    def put(n, r, piv):
        k = max(r, key=n.rank)
        t = pow(r[k], -1, P)
        piv[k] = {y: c * t % P for y, c in r.items()}

    def learn(n):
        """Closes the view: keys, linear facts, facts from products, and keys that hash a fixed value."""
        for p in n.places:
            if p.corrupt: p.read()
        while n.seen != (len(n.close()), len(n.forms), len(n.var)):
            n.seen, n.key, n.piv = (len(n.known), len(n.forms), len(n.var)), set(n.keyvars), {}
            n.open = {0} | {v for (k, _, _), v in n.var.items() if k in n.known}
            forms = {id(x): x for x in n.forms}.values()
            for x in forms:
                if not x.c.keys() & n.prod.keys() and (r := n.free(x)):
                    n.put(r, n.piv)
            hard, more = [x for x in forms if x.c.keys() & n.prod.keys()], True
            while more:
                more, n.two, new = False, {}, []
                for x in hard:
                    if (r := n.reduce(n.spread(x), n.two)):
                        n.put(r, n.two)
                for k, r in n.two.items():
                    if not isinstance(k, tuple) and (r := n.reduce(r, n.piv)):
                        n.put(r, n.piv)
                        more = True
            n.tell(*(k for x, k in n.shut if k not in n.known and all(not n.free(y) for y in x.flat)))

    def fixes(n, key=None):
        n.learn()
        on = n.key if key is None else {k for part in key.parts for x in part for k in x.c}
        return sum(k in on for k in n.piv)

    def knows(n, x):
        n.learn()
        return all(not n.reduce(n.spread(y), n.two) for y in np.asarray(x, object).flat)

    def peek(n, x):
        """The numbers of values that the view fixes, as constants."""
        if not n.knows(x): raise Blind
        return n.S.const(x)

    def use(n, key):
        n.learn()
        if key not in n.known: raise Blind
        return key


@lru_cache(None)
def lagrange(nodes, at, m):
    out = []
    for a in at:
        row = []
        for x in nodes:
            t = 1
            for y in nodes:
                if y != x: t = t * (a - y) * pow(x - y, -1, m) % m
            row.append(t)
        out.append(row)
    return out


class Ring:
    def lin(R, row, xs):
        out = R.scale(row[0], xs[0])
        for w, x in zip(row[1:], xs[1:]):
            out = R.add(out, R.scale(w, x))
        return out

    def line(R, pts, at): return dict(zip(at, (R.lin(row, list(pts.values())) for row in R.w(list(pts), at))))
    def total(R, xs): return functools.reduce(R.add, xs)
    def sub(R, a, b): return R.add(a, R.neg(b))
    def same(R, a, b): return plain(R.net.raw(a)) == plain(R.net.raw(b))


class Field(Ring):
    """Forms modulo PRIME, with a check ring of degree one."""
    deg = 1
    def __init__(R, net): R.net = net
    def w(R, nodes, at): return lagrange(tuple(x + 1 for x in nodes), tuple(x + 1 for x in at), P)
    def add(R, a, b): return a + b
    def neg(R, a): return a * -1
    def scale(R, w, a): return a * int(w)
    def zero(R, n): return np.array([Lin() for _ in range(n)], object)
    def draw(R, key, n, *label): return R.net.stream(key, n, *label)
    def cauchy(R, i, j): return pow(i - j, -1, P)
    def alpha(R, n, *label): return [x % P for x in np.frombuffer(flow(4 * n, "weights", label), np.uint32).tolist()]
    def comb(R, al, x): return np.array([sum((y * a for a, y in zip(al, x)), Lin())], object)
    def mul(R, a, b): return np.array([R.net.mul(a[0], b[0])], object)
    def ok(R, a, n): return isinstance(a, np.ndarray) and a.shape == (n,) and a.dtype == object


class Residues(Ring):
    deg = 11
    def __init__(R, net): R.net = net
    def w(R, nodes, at): return lagrange(tuple(x + 1 for x in nodes), tuple(x + 1 for x in at), q)
    def add(R, a, b): return (a + b) % q
    def neg(R, a): return -a % q
    def scale(R, w, a): return a * w % q
    def zero(R, n): return np.zeros(n, np.int64)
    def draw(R, key, n, *label): return (np.frombuffer(flow(8 * n, key, label), U) % U(q)).astype(np.int64)
    def cauchy(R, i, j): return pow(i - j, -1, q)
    def alpha(R, n, *label): return R.draw(b"weights", 11 * n, *label).reshape(n, 11)
    def comb(R, al, x): return sum((al.T * (x >> h & 4095) % q).sum(1) % q << h for h in (0, 12)) % q
    def mul(R, a, b): return AR.fdot(a[None], b[None], AR.ROOT)
    def ok(R, a, n): return isinstance(a, np.ndarray) and a.shape == (n,) and a.dtype == np.int64 and 0 <= a.min(initial=0) and a.max(initial=0) < q


class Galois(Ring):
    G, K0, SEEN = AR.RINGS[5, 3], 8, {}
    def __init__(R, net, bits): R.net, R.m, R.deg = net, U(2 ** bits - 1), R.G.n
    def at(R, xs): return R.G.at([R.K0 + x if x >= 0 else -1 - x for x in xs])
    def w(R, nodes, at):
        if (k := (tuple(nodes), tuple(at))) not in R.SEEN: R.SEEN[k] = AR.weights(R.at(nodes), R.at(at), R.G.taps)
        return R.SEEN[k]
    def line(R, pts, at): return dict(zip(at, AR.apply(R.w(list(pts), at), np.array(list(pts.values())), R.G.taps) & R.m))
    def add(R, a, b): return (a + b) & R.m
    def neg(R, a): return (U(0) - a) & R.m
    def scale(R, w, a): return AR.scale(np.tile(w, (len(a), 1)), a, R.G.taps) & R.m
    def zero(R, n): return np.zeros((n, 5), U)
    def draw(R, key, n, *label): return np.frombuffer(flow(40 * n, key, label), U).reshape(n, 5) & R.m
    def cauchy(R, i, j): return AR.inv(R.G.at([i])[0] - R.G.at([j])[0], R.G.taps)
    def alpha(R, n, *label): return np.frombuffer(flow(40 * n * R.deg, "weights", label), U).reshape(n, R.deg, 5)
    def comb(R, al, x): return AR.weigh(al, x, R.G.taps) & R.m
    def mul(R, a, b): return AR.dot(a[None], b[None], R.G.k, R.G.taps) & R.m
    def ok(R, a, n): return isinstance(a, np.ndarray) and a.shape == (n, 5) and a.dtype == U and not (a & ~R.m).any()


class Signer:
    """Arithmetic of the signer. rings: those of the three stored forms. K: that of coins, blinds and keys."""

    def turn(S, x, t):
        y = np.roll(x.reshape(S.polys, -1), t, 1)
        y[:, :t] = S.rings[2].neg(y[:, :t])
        return y.ravel()

    def response(S, c, mu, turns):
        R, kz = S.rings[2], len(turns)
        return R.total([mu[:len(turns[0])]] + [R.scale(int(c[e]), S.turn(turns[e % kz], e // kz)) for e in np.flatnonzero(c)])

    def bar(S, panel, j, mu, kz):
        """The points of mu, each times the weight of j at the slot of its value."""
        w = [row[panel.index(j)] for row in S.rings[2].w(panel, slots(kz))]
        return np.array([S.rings[2].scale(x, mu) for x in w]).T.ravel()


class Small(Signer):
    n, polys, cells, parts, SHORT = 4, 1, 8, 2, 60
    A = np.array([[3, 1, 4, 1], [5, 9, 2, 6], [5, 3, 5, 8], [9, 7, 9, 3]]) * 977 % P

    def __init__(S, net):
        S.net, S.K, S.size = net, Field(net), [4, 1, 4]
        S.rings = [S.K] * 3

    def const(S, x): return np.array([Lin(S.net.num(y)) for y in x.flat], object).reshape(x.shape) if isinstance(x, np.ndarray) else type(x)(S.const(y) for y in x)
    def centre(S, x): return (np.array(S.net.raw(x)) + P // 2) % P - P // 2
    def star(S, c, s): return np.array([sum((-1) ** (e > i) * c[e] * s[(i - e) % 4] for e in range(4)) for i in range(4)], object)

    def key(S, own=False):
        v = S.net.rng.integers(-4, 5, 4).tolist()
        x = (lambda v: S.const(np.array([Lin(y) for y in v], object))) if own else S.net.secret
        s = x(v + [sum(y * y for y in v)])
        sk, t = S.net.pair("sig")
        if own: S.net.tell(sk)
        k = S.net.pubs[t] = Box(parts=[s[:4], s[4:], s[:4]], rho=S.net.rng.bytes(8), t=t, sk=sk)
        return k

    def verify(S, t, msg, sig): return S.net.valid(t, sig, msg)
    def mu(S, t, msg): return H("mu", t, msg)
    def one(S): return np.array([Lin(1)], object)

    def nonce(S, seed, i, loaded):
        x = S.net.stream(seed, 8, "x", i, bound=S.SHORT)
        u = [Lin({S.net.new(v): 1}) for v in S.star(S.centre(x[:4]), S.centre(loaded))]
        return x, np.array(u, object)

    def kit(S, seed, i):
        o, h = S.net.stream(seed, 2, "o", i)
        return dict(rho=np.array([o], object), cover=None, b=np.array([Lin({S.net.new((c - S.net.num(h)) % 8 < 4): 1}) for c in range(8)], object))

    def commit(S, part, wx, x, bar, noise, T):
        y = x[4 * part:4 * part + 4] * int(wx) + S.net.stream(noise, 4, part, bound=10)
        return y + S.A.astype(object) @ bar if part else y - bar

    def digits(S, part, v): return v
    def gather(S, sums, T2): return sums[0], S.const(sums[1] + S.A.astype(object) @ sums[0])
    def formed(S, w): return S.K.ok(w, 4)

    def pick(S, t, mu, w, seed):
        b = flow(4, mu, S.net.raw(w), seed)
        c = [x % 3 - 1 for x in b[:3]] + [1 - 2 * (b[3] & 1)]
        return Box(c=c, ct=H(mu, c, seed), auto=sum(x * x for x in c))

    def number(S, p, u, gam, kit): return np.array([sum((y * c * 977 for c, y in zip(p.c, u)), gam[0] * p.auto * 31 + kit["rho"][0])], object)
    def cell(S, value): return S.net.num(value[0]) * 8 // P
    def bit(S, kit, c): return kit["b"][c:c + 1]

    def finish(S, t, msg, z, p, w):
        """An ideal verifier: it signs if z and w - A (z - c s) are short."""
        k = S.net.pubs[t]
        r = w - S.A.astype(object) @ (z - S.star(p.c, k.parts[0]))
        return S.net.sign(k.sk, msg) if max(abs(S.centre(z)).max(), abs(S.centre(r)).max()) < 200 else None


class Full(Signer):
    n, polys, cells, parts, R = 1280, 5, 128, 11, 14

    def __init__(S, net):
        S.net, S.K, S.rings, S.size, S.G = net, Galois(net, 1), [Galois(net, 17), Galois(net, 64), Residues(net)], [564, 26, 1280], Galois.G
        B, e = S.G.T @ S.G.tr, np.eye(5, dtype=U)
        S.dual = AR.solve2((B % U(2)).astype(np.uint8), np.eye(5, dtype=np.uint8)).astype(U)
        for _ in range(6): S.dual = S.dual @ (U(2) * e - B @ S.dual)

    def const(S, x): return x
    def cut(S, v): return np.pad(v, (0, -len(v) % 5)).reshape(-1, 5).astype(U)

    def key(S):
        k = AR.keys(1)
        S.k = S.net.pubs[k.pk] = Box(parts=[S.cut(k.s % 2 ** 17), S.cut(k.gam), k.s[:1280] % q], rho=k.pk[:32], t=k.pk, k=k)
        return S.k

    def verify(S, t, msg, sig):
        try: AR.mldsa.MLDSA65PublicKey.from_public_bytes(t).verify(sig, msg)
        except AR.InvalidSignature: return False
        return True

    def mu(S, t, msg): return AR.message_representative(t, msg)
    def one(S): return np.eye(52 * 5, 1, dtype=U).reshape(52, 5)

    def nonce(S, seed, i, loaded):
        x = AR.CON.nonce(np.random.default_rng(list(H(seed, i))))
        s = AR.centre(loaded.ravel()[:2816].astype(np.int64), 2 ** 17)
        blocks = np.pad(np.pad((np.r_[x[:1280], 2 * x[1280:]] % 2 ** 17).reshape(11, 256), ((0, 0), (0, 2))).reshape(-1, 3), ((0, 0), (0, 2)))
        return blocks.astype(U), S.cut((AR.star(x[:1280], s[:1280]) + 2 * AR.star(x[1280:], s[1280:])) % 2 ** 17)

    def kit(S, seed, i):
        g = np.random.default_rng(list(H(seed, i)))
        o, u, E, z = int(g.integers(0, 2 ** 64 - 1, dtype=U, endpoint=True)), int(g.integers(2 ** 20)), int(AR.coins(g, 1)[0]), S.rings[1].draw(seed, 1, "cover", i)
        rho = np.array([(o - (u << 22) - (E % 2 ** 15 << 42)) % 2 ** 64], U)[:, None] * S.G.IN[:1]
        return dict(rho=rho, cover=z - (z @ S.G.tr)[:, None] * S.G.one, b=AR.verdicts(o, E >> 15).astype(U)[:, None] * np.eye(5, dtype=U)[0])

    def commit(S, part, wx, x, bar, noise, T):
        wide, C = part < 5, AR.CON
        V = ((C.hid[0] * C.d1 ** 2 + 32 * 1183 ** 2) if wide else (C.hid[1] * C.d2 ** 2 + 1200 ** 2)) / T
        a = S.rings[0].scale(wx * U(C.k1 if wide else C.k2), x[86 * part:86 * part + 86])[:, :3].ravel()[:256].astype(np.int64)
        y = np.rint(q * a / 2 ** 17 + np.random.default_rng(list(H(noise, part))).normal(0, V ** .5, 256)).astype(np.int64)
        return (y - bar[256 * part:256 * part + 256] if wide else y + S.k.k.A.times(bar)[256 * part - 1280:256 * part - 1024]) % q

    def digits(S, part, v): return v if part < 5 else (v << S.R) // q

    def gather(S, sums, T2):
        e, J = np.concatenate(sums[:5]), np.concatenate(sums[5:]) % 2 ** S.R
        return e, AR.rd(((q * (2 * J + T2) + 2 ** S.R >> S.R + 1) + S.k.k.A.times(e)) % q)

    def formed(S, w): return w.shape == (1536,) and 0 <= w.min() and w.max() < 2 ** 14

    def pick(S, t, mu, w, seed):
        p = S.net.pubs[t].k.pick(mu, w, seed)
        return p and Box(y=p[0], w1=p[1], ct=p[2], c=p[3], auto=p[4])

    def number(S, p, u, gam, kit):
        fu, fg = S.cut(p.c % 2 ** 17) @ S.dual * U(2 ** 47), S.cut(p.auto) @ S.dual * U(AR.G64)
        return (AR.scale(fu, u, S.G.taps).sum(0) + AR.scale(fg, gam, S.G.taps).sum(0) + AR.mul(S.G.theta[0], kit["rho"][0], S.G.taps) + kit["cover"][0])[None]

    def cell(S, value): return AR.first(int(value[0] @ S.G.tr))
    def bit(S, kit, c): return np.r_[kit["b"][c:c + 1], np.zeros((51, 5), U)]
    def finish(S, t, msg, z, p, w): return S.net.pubs[t].k.finish(msg, AR.centre(z, q) + p.y, p.w1, p.ct, p.c)
