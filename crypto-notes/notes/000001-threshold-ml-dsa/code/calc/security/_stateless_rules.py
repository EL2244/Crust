"""A small stateless MPC on seeds, after the table of rules in security/randomness-stateless.md.

T parties hold one seed for each set of T - f parties, pairwise MAC keys and a share of a key s, which is one field element here. A dealer makes them. SHAKE256 stands for all hashes, PRFs and MACs.
A party is a function of its keys and the request, which carries the whole transcript. It keeps nothing. The last step answers y + c s, for a nonce y on the label and a challenge c that hashes an opened value.
Each rule that a play drops has a name. The check has four forms: points (rule 4 for T >= 3f + 1), proofs (rule 4 otherwise), and the two that the rules bar, joint and key.
"""
import importlib
import sys
from functools import cache
from itertools import combinations
from pathlib import Path

import numpy  # noqa: F401 (the kit needs it)

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "variants"))
kit = importlib.import_module("_inputs_kit")
Net, Party, Refused, step, flow, plain = kit.Net, kit.Party, kit.Refused, kit.step, kit.flow, kit.plain
Q = 8380417


class K(tuple):
    """A value of F_p[Z]/(Z^e - 10), the field of the checks. The degree is 1, or p is q and the degree a power of two."""
    p, e = Q, 1

    @staticmethod
    def of(x): return x if isinstance(x, K) else K([x % K.p] + [0] * (K.e - 1))
    def __add__(a, b): return K((x + y) % K.p for x, y in zip(a, K.of(b)))
    def __neg__(a): return K(-x % K.p for x in a)
    def __sub__(a, b): return a + -K.of(b)
    def __rsub__(a, b): return -a + b
    def __mul__(a, b):
        if not isinstance(b, K):
            return K(x * b % K.p for x in a)
        return K(sum(a[i] * b[(k - i) % K.e] * (1 if i <= k else 10) for i in range(K.e)) % K.p for k in range(K.e))
    def __pow__(a, n): return K.of(1) if n == 0 else (a * a) ** (n // 2) * (a if n & 1 else 1)
    def __mod__(a, m): return a
    def inverse(a): return a ** (K.p ** K.e - 2)
    __radd__, __rmul__ = __add__, __mul__


def G(*a): return flow(32, *a)
def element(*a): return int.from_bytes(flow(16, *a), "little") % K.p
def coin(*a): return K(element("coin", a, i) for i in range(K.e))
def inv(x): return pow(x, -1, K.p)
def character(x): return pow(x, (K.p - 1) // 2, K.p)


@cache
def weights(xs, at, p):
    out = []
    for a in xs:
        w = 1
        for b in xs:
            w = w * (at - b) * pow(a - b, -1, p) % p if b != a else w
        out.append(w)
    return out


def at(points, x): return sum(v * w for v, w in zip(points.values(), weights(tuple(points), x, K.p))) % K.p
def fits(points, d): first = dict(list(points.items())[:d + 1]); return all(at(first, x) == v for x, v in points.items())
def column(vectors, *k): return {j: (v[k[0]] if len(k) == 1 else v[k[0]][k[1]]) for j, v in vectors.items()}


def basis(xs, z):
    """The Lagrange weights of the points xs at z in K."""
    out = []
    for a in xs:
        w = K.of(1)
        for b in xs:
            w = w * (z - b) * inv(a - b) if b != a else w
        out.append(w)
    return out


@cache
def root(g, p):
    """The root of g below p/2, or None."""
    if g == 0 or pow(g, (p - 1) // 2, p) != 1:
        return None
    s = ((p - 1) & (1 - p)).bit_length() - 1
    c = pow(next(z for z in range(2, p) if pow(z, (p - 1) // 2, p) != 1), (p - 1) >> s, p)
    r, t = pow(g, ((p - 1 >> s) + 1) // 2, p), pow(g, p - 1 >> s, p)
    for i in range(s - 2, -1, -1):
        if pow(t, 1 << i, p) != 1:
            r, t = r * c % p, t * c * c % p
        c = c * c % p
    return min(r, p - r)


def quad(g0, g1, g2, r): return (g0 * (r - 1) * (r - 2) + g2 * r * (r - 1)) * inv(2) - g1 * r * (r - 2)      # through these values at 0, 1 and 2
def fold(X, r): h = len(X) // 2; return [a + (b - a) * r for a, b in zip(X[:h], X[h:])]
def dot(X, Y): return sum((a * b for a, b in zip(X, Y)), K.of(0))


class Bits:
    """Four bits from squares, a test of residuosity with its two factors, and three products. The challenge hashes the opened test."""
    inputs, plan = 5, [("round", 1), ("round", 2), ("check", "A"), ("round", 3), ("check", "B"), ("end",)]

    def gates(c, st, r):
        """Triples of two factors and whether the product is masked."""
        a, b, v = st["a"], st.get("b"), st.get(2)
        if r == 1:
            return [(x, x, False) for x in a[:4]]
        if r == 2:
            return [(a[4], 296 + b[0] + b[1], True), (a[4], 941781 + b[2] + b[3], True), (b[0], b[2], True), (b[1], b[3], True)]
        return [(v[0], v[1], False), (v[2], v[3], True)]

    def after(c, st, r, o):
        if r == 1:
            if not all(root(g, K.p) for g in o):
                raise Refused("no root")
            st["b"] = [(1 + x * inv(root(g, K.p))) * inv(2) % K.p for x, g in zip(st["a"], o)]
        if r == 3:
            st["w"] = o[0]

    def relations(c, st): return [(st[2][2], st[2][2] - 1)] if 3 not in st else []      # the product of two bits is a bit


class Products:
    """M products of uniform inputs and their check."""

    def __init__(c, M): c.M, c.inputs, c.plan = M, 2 * M, [("round", 1), ("check", "A"), ("end",)]
    def gates(c, st, r): return [(st["a"][s], st["a"][c.M + s], True) for s in range(c.M)]
    def after(c, st, r, o): st["w"] = 0


class Chain:
    """A product v = x y, then the product u v, then their check."""
    inputs, plan = 3, [("round", 1), ("round", 2), ("check", "A"), ("end",)]
    def gates(c, st, r): return [(st["a"][0], st["a"][1], True)] if r == 1 else [(st["a"][2], st[1][0], True)]
    def after(c, st, r, o): st["w"] = 0


class Keyed:
    """One product z = x y. In the form key, r x, then (r x) y and r z are formed too, for a secret r, and the check opens their difference. Then z opens."""
    inputs = 3

    def __init__(c, form): c.key, c.plan = form == "key", [("round", 1)] + [("round", 2)] * (form == "key") + [("check", "A"), ("open",), ("end",)]
    def gates(c, st, r):
        x, y, key = st["a"]
        return [(x, y, True)] + [(key, x, True)] * c.key if r == 1 else [(st[1][1], y, True), (key, st[1][0], True)]
    def after(c, st, r, o): pass


class Holder(Party):
    def __init__(s, net, j):
        super().__init__(net, j, j in net.C)
        s.j, s.f, s.seeds, s.pairs, s.share = j, net.f, {}, {}, None

    def form(s, rule, x, other=None):
        """A field of a label or of a tag. Corrupt parties run the code that honest ones run."""
        return other if rule in s.net.drop else x

    def rand(s, *label, van=None):
        """The point of a uniform sharing of degree f. With van, of one that is 0 at that party."""
        return sum(s.net.prf(B, k, label) * weights((0,) + B, s.j, K.p)[0] for B, k in s.seeds.items() if van is None or van in B) % K.p

    def wide(s, *label, van=None): return K(s.rand(*label, i, van=van) for i in range(K.e))
    def zero(s, h, draw, *label): return sum(draw("zero", *label, e) * h ** e for e in range(1, s.f + 1)) % K.p      # read at h
    def tag(s, kind, frm, to, V, body): return G("tag", s.pairs[frm if to == s.j else to], kind, frm, to, s.form("tag view", V), body)
    def tags(s, kind, V, body): return {i: s.tag(kind, s.j, i, V, body) for i in s.pairs}

    def tagged(s, kind, V, entries, own, more=()):
        """The points that count: its own, and those of other parties with a tag. Gives them by party, and their number."""
        good = [(i, v) for i, v, t in entries if i in s.pairs and t == s.tag(kind, i, s.j, V, (more, v))]
        s.need(distinct=len({i for i, _ in good}) == len(good))
        mine = s.form("own point", [(s.j, own)], [])
        return dict(mine + good), len(mine + good)

    def gates(s, st):
        """Factors, masks and the labels of zeros for the round at hand."""
        r = st["plan"][0][1]
        return [dict(x=x % K.p, y=y % K.p, l=s.rand("mask", s.form("mask view", st["V"], (st["V0"], r)), k) if masked else 0, z=(st["V"], k)) for k, (x, y, masked) in enumerate(s.net.circuit.gates(st, r))]

    def weight(s, st, W): return st.get("coin") or coin(s.form("coin view", st["V"], (st["V0"], st["plan"][0])), W)

    def claim(s, st, W, h):
        """X, Y and a linear part, on the shares of this party, so that h sends the linear part plus the inner product at h."""
        s.need(form=W is None)      # here all signers serve each product, so a request names no lists
        g, more = s.weight(st, W), s.form("no relation", [], None)
        more = s.net.circuit.relations(st) if more is None else more
        pairs = [(v["x"], v["y"]) for v in st["open"]] + more
        lin = sum(g ** k * (v["o"] + v["l"]) for k, v in enumerate(st["open"], 1)) + s.zero(h, s.wide, st["V"], st["plan"][0])
        return [-g ** k * x for k, (x, _) in enumerate(pairs, 1)], [K.of(y) for _, y in pairs], lin

    def total(s, st, W, sums): return at(sums, 0) == K.of(0)
    def provers(s, st, W): return list(s.net.all)
    def point(s, st, W): X, Y, lin = s.claim(st, W, s.j); return lin + dot(X, Y)

    def folded(s, st, W, h):
        X, Y, lin = s.claim(st, W, h)
        n = max(1, (len(X) - 1).bit_length())
        pad = [K.of(0)] * (2 ** n - len(X))
        return X + pad, Y + pad, lin, n, [s.wide("proof", s.form("proof mask view", st["V"], (st["V0"], st["plan"][0])), W, h, k) for k in range(2 * n + 4)]

    def coins(s, st, W, h, nu, P): return [coin(st["V"], W, h, nu, P[:k]) for k in range(2, len(P) + 1, 2)]

    def prove(s, st, W, lie=0):
        """The point and its proof. A corrupt prover adds lie to each value that it publishes."""
        X, Y, lin, n, M = s.folded(st, W, s.j)
        nu, P = lin + dot(X, Y), []
        for k in range(n + 1):
            if k == n:
                X, Y = [M[-2], X[0]], [M[-1], Y[0]]
            h = len(X) // 2
            P += [dot(X[:h], Y[:h]) - M[2 * k] + lie, dot(fold(X, 2), fold(Y, 2)) - M[2 * k + 1] + lie]
            r = s.coins(st, W, s.j, nu, P)[k]
            X, Y = fold(X, r), fold(Y, r)
        return nu, P

    def ends(s, st, W, proofs):
        out = []
        for h, nu, P in proofs:
            X, Y, lin, n, M = s.folded(st, W, h)
            s.need(form=len(P) == 2 * n + 2)
            S = nu - lin
            for k, r in enumerate(s.coins(st, W, h, nu, P)):
                g0, g2 = M[2 * k] + P[2 * k], M[2 * k + 1] + P[2 * k + 1]
                if k == n:
                    s.need(last_coin=r != K.of(1))
                    X, Y = [M[-2], X[0]], [M[-1], Y[0]]
                S, X, Y = quad(g0, S if k == n else S - g0, g2, r), fold(X, r), fold(Y, r)
            out.append([v + s.wide("blind", st["V"], W, h, nu, P, e, van=h) * s.form("blind", 1, 0) for e, v in enumerate((X[0], Y[0], S))])
        return out

    def spread(s, st):
        """For the joint check: the two polynomials through a random pair at 0 and the factors at 1 to M, and the points at which their product is formed."""
        g, V, M = s.weight(st, None), st["V"], len(st["open"])
        X, Y = [s.wide("pair", V, 0)] + [g ** k * v["x"] for k, v in enumerate(st["open"], 1)], [s.wide("pair", V, 1)] + [K.of(v["y"]) for v in st["open"]]
        return X, Y, [0] + list(range(2, 2 * M + 1)), lambda Z, z: dot(Z, basis(range(M + 1), K.of(z)))

    def last(s, st, sums):
        """The three values that the joint check opens at a coin that hashes the view and the returned sums."""
        (X, Y, pts, on), g, M = s.spread(st), s.weight(st, None), len(st["open"])
        H = {x: s.wide("fold", st["V"], x) + o for x, o in zip(pts, sums, strict=True)}
        H[1] = sum(g ** k * (v["o"] + v["l"]) for k, v in enumerate(st["open"], 1)) - sum(H[x] for x in range(2, M + 1))
        z = coin("last", st["V"], sums)
        s.need(last_coin=z not in [K.of(x) for x in range(1, M + 1)])
        return [on(X, z), on(Y, z), dot(list(H.values()), basis(list(H), z))]

    def checked(s, st, b):
        f, V, form = s.f, st["V"], s.net.form
        s.need(check=bool(b))
        if form == "points":
            pts, count = s.tagged("point", V, b["points"], s.point(st, None))
            s.need(count=count >= 3 * f + 1, fit=lambda: fits({0: K.of(0)} | pts, 2 * f))
        if form == "proofs":
            W, proofs = b["W"], b["proofs"]
            s.need(provers=[x[0] for x in proofs] == s.provers(st, W))
            pts, count = s.tagged("ends", V, b["ends"], s.ends(st, W, proofs), (W, proofs))
            s.need(count=count >= 2 * f + 1, fit=lambda: all(fits(column(pts, k, e), f) for k in range(len(proofs)) for e in range(3)),
                   product=lambda: all(at(column(pts, k, 0), x[0]) * at(column(pts, k, 1), x[0]) == at(column(pts, k, 2), x[0]) for k, x in enumerate(proofs)),
                   sum=lambda: s.total(st, W, {h: nu for h, nu, _ in proofs}))
        if form == "joint":
            pts, count = s.tagged("last", V, b["last"], s.last(st, b["sums"]), b["sums"])
            s.need(count=count >= 2 * f + 1, fit=lambda: all(fits(column(pts, e), f) for e in range(3)), product=lambda: at(column(pts, 0), 0) * at(column(pts, 1), 0) == at(column(pts, 2), 0))
        if form == "key":
            s.need(zero=s.opened("difference", V, b, (st[2][0] - st[2][1]) % K.p) == 0)

    def opened(s, kind, V, b, own):
        pts, count = s.tagged(kind, V, b, own)
        s.need(count=count >= 2 * s.f + 1, fit=lambda: fits(pts, s.f))
        return at(dict(list(pts.items())[:s.f + 1]), 0) if len(pts) > s.f else 0

    def shared_coin(s, st): return s.wide("coin", s.form("coin view", st["V"], st["V0"]), st["plan"][1])

    def replay(s, mu, steps):
        c, V = s.net.circuit, G("view", mu, s.net.all)
        plan = [y for x in c.plan for y in [("coin",)] * (x[0] == "check" and s.net.shared) + [x]]
        st = dict(V=V, V0=V, plan=plan, open=[], a=[s.rand("input", mu, k) for k in range(c.inputs)])
        for b in steps:
            now = st["plan"][0]
            if now[0] == "round":
                gates = s.gates(st)
                s.need(form=len(b) == len(gates) and all(type(o) is int for o in b))
                st["open"] += [dict(v, o=o) for v, o in zip(gates, b)]
                st[now[1]], st["V"] = [(v["l"] + o) % K.p for v, o in zip(gates, b)], G("view", st["V"], b)
                c.after(st, now[1], b)
            if now[0] == "coin":
                st["coin"] = s.net.seen_coin(b) if s.corrupt else s.opened("coin", st["V"], b, s.shared_coin(st))
            if now[0] == "check":
                if s.keeps("check first"):
                    s.checked(st, b)
                st["open"], st["coin"] = [], None
            if now[0] == "open":
                st["w"] = s.opened("open", st["V"], b, st[1][0])
            st["plan"] = st["plan"][1:]
        return st

    @step("mu", "steps", "do")
    def ask(s, mu, steps, do):
        """One request. mu stands for the message and the number of the attempt."""
        s.need(form=one_code((mu, steps, do)))
        st = s.replay(mu, steps)
        now, V, kind = st["plan"][0][0], st["V"], do[0]
        s.need(step=kind in dict(round=["points"], check=dict(points=["point"], proofs=["prove", "ends"], joint=["fold", "last"], key=["difference"])[s.net.form]).get(now, [now]))
        send = lambda v, more=(): dict(v=v, tags=s.tags(kind, V, (more, v)))
        if kind == "points":
            return [(v["x"] * v["y"] - v["l"] + s.zero(s.j, s.rand, *v["z"])) % K.p for v in s.gates(st)]
        if kind == "prove":
            return send(s.prove(st, do[1]), do[1])
        if kind == "ends":
            _, W, proofs, tags = do
            s.need(provers=[x[0] for x in proofs] == s.provers(st, W), own_proof=lambda: all(plain(x[1:]) == plain(s.prove(st, W)) for x in proofs if x[0] == s.j),
                   proof_tag=lambda: all(tags.get(h) == s.tag("prove", h, s.j, V, (W, x)) for h, *x in proofs if h != s.j))
            return send(s.ends(st, W, proofs), (W, proofs))
        if kind == "fold":
            X, Y, pts, on = s.spread(st)
            return [on(X, x) * on(Y, x) - s.wide("fold", V, x) + s.zero(s.j, s.wide, "fold", V, x) for x in pts]
        if kind == "end":
            return (s.rand("nonce", mu) + challenge(mu, st["w"]) * s.share) % K.p
        return send(dict(point=lambda: s.point(st, None), last=lambda: s.last(st, do[1]), coin=lambda: s.shared_coin(st), open=lambda: st[1][0],
                         difference=lambda: (st[2][0] - st[2][1]) % K.p)[kind](), do[1] if kind == "last" else ())


def one_code(x):
    """Each number of a request is an integer below p, so that no value has a second form under a hash."""
    if isinstance(x, dict):
        return one_code(list(x.items()))
    if isinstance(x, (list, tuple)):
        return all(map(one_code, x)) and (not isinstance(x, K) or len(x) == K.e)
    return 0 <= x < K.p if type(x) is int else x is None or isinstance(x, (str, bytes))


def challenge(mu, w): return element("challenge", mu, w)


class World(Net):
    def __init__(n, seed, circuit, T=3, f=1, drop=(), form=None, p=Q, e=1, shared=False):
        super().__init__(seed, drop)
        K.p, K.e = p, e
        n.circuit, n.f, n.all, n.form, n.shared, n.calls = circuit, f, tuple(range(1, T + 1)), form or ("points" if T > 3 * f else "proofs"), shared, 0
        n.C, n.good = n.all[-f:], n.all[:-f]
        n.P = {j: Holder(n, j) for j in n.all}
        seeds, pairs, poly = {B: n.rng.bytes(32) for B in combinations(n.all, f)}, {x: n.rng.bytes(32) for x in combinations(n.all, 2)}, [int(x) for x in n.rng.integers(0, p, f + 1)]
        for j, x in n.P.items():
            x.seeds, x.pairs = {B: k for B, k in seeds.items() if j not in B}, {i: pairs[min(i, j), max(i, j)] for i in n.all if i != j}
            x.share = sum(c * j ** k for k, c in enumerate(poly)) % p

    def prf(n, B, k, label): return _prf(k, repr(plain(label)), K.p)
    def seen_coin(n, b): return at({i: v for i, v, _ in b[:n.f + 1]}, 0)

    def true(n, mu, steps, what):
        """The judge: a shared value after these steps, from the points of all parties."""
        drop, n.drop = n.drop, n.drop | {"check first"}
        out = at({j: what(n.P[j].replay(mu, steps), n.P[j]) for j in n.all[:n.f + 1]}, 0)
        n.drop = drop
        return out

    def key(n): return at({j: n.P[j].share for j in n.all[:n.f + 1]}, 0)


@cache
def _prf(k, label, p): return int.from_bytes(flow(16, k, label), "little") % p


class Run:
    """One attempt under the adversary's coordinator. back[j] is the transcript of party j."""

    def __init__(r, n, mu=0, back=None): r.n, r.mu, r.c, r.back, r.got = n, mu, n.C[0], back or {j: [] for j in n.all}, {}
    def fork(r, k): return type(r)(r.n, r.mu, {j: x[:k] for j, x in r.back.items()})
    def state(r, c=None): return r.n.P[c or r.c].replay(r.mu, r.back[c or r.c])      # of a corrupt party
    def put(r, b): r.back = {j: x + [b(j) if callable(b) else b] for j, x in r.back.items()}; return True
    def o(r, k): return r.back[r.c][k - 1]

    def ask(r, j, *do):
        r.n.calls += j in r.n.good
        return r.n.P[j].ask(mu=r.mu, steps=r.back[j], do=do)

    def all(r, *do, who=None):
        r.got = {j: o for j in who or r.n.all for o in [r.ask(j, *do)] if o is not None}
        return r.got

    def listed(r, got): return lambda j: [(i, o["v"], o["tags"].get(j)) for i, o in got.items() if i != j]
    def through(r, got): return [at(column(dict(list(got.items())[:2 * r.n.f + 1]), k), 0) for k in range(len(got[r.c]))] if len(got) > 2 * r.n.f else None

    def round(r, shift={}):
        o = r.through(r.all("points"))
        return bool(o) and r.put([(v + shift.get(k, 0)) % K.p for k, v in enumerate(o)])

    def proofs(r, W=None, who=None): return r.all("prove", W, who=who)
    def ends(r, j, pr, W=None): return r.ask(j, "ends", W, [(h, *pr[h]["v"]) for h in sorted(pr)], {h: pr[h]["tags"].get(j) for h in pr})

    def check(r, W=None, who=None):
        form = r.n.form
        if form == "points":
            got = r.listed(r.all("point"))
            return r.put(lambda j: dict(points=got(j)))
        if form == "proofs":
            pr = r.proofs(W, who)
            got = r.listed({j: o for j in r.n.all for o in [r.ends(j, pr, W)] if o})
            return r.put(lambda j: dict(W=W, proofs=[(h, *pr[h]["v"]) for h in sorted(pr)], ends=got(j)))
        if form == "joint":
            sums = r.through(r.all("fold"))
            got = r.listed(r.all("last", sums))
            return r.put(lambda j: dict(sums=sums, last=got(j)))
        return r.put(r.listed(r.all("difference")))

    def to(r, k, shifts={}):
        """Runs up to step k. shifts holds, by step, what is added to the true replies."""
        while (at_ := len(r.back[r.c])) < k:
            now = r.state()["plan"][0][0]
            if not (r.round(shifts.get(at_ + 1, {})) if now == "round" else r.check() if now == "check" else r.put(r.listed(r.all(now)))):
                return False
        return True

    def end(r):
        """The challenge and the response, if enough parties answer."""
        while r.state()["plan"][0][0] != "end":
            if not r.to(len(r.back[r.c]) + 1):
                return None
        got = r.all("end")
        return (challenge(r.mu, r.state()["w"]), at(dict(list(got.items())[:r.n.f + 1]), 0)) if len(got) > r.n.f else None


def key_from(a, b):
    """The key from two responses on one nonce."""
    return (a[1] - b[1]) * inv(a[0] - b[0]) % K.p if a and b and a[0] != b[0] else None


def solve(rows, rhs):
    """A solution of a linear system modulo p, or None, and a basis of its kernel."""
    n, M, piv = len(rows[0]) if rows else 0, [list(r) + [b] for r, b in zip(rows, rhs)], []
    for c in range(n):
        k = next((i for i in range(len(piv), len(M)) if M[i][c] % K.p), None)
        if k is not None:
            r = len(piv)
            M[r], M[k] = M[k], M[r]
            M[r] = [x * inv(M[r][c]) % K.p for x in M[r]]
            M = [row if i == r or not row[c] else [(x - row[c] * y) % K.p for x, y in zip(row, M[r])] for i, row in enumerate(M)]
            piv.append(c)
    kernel = [[1 if c == k else -M[piv.index(c)][k] % K.p if c in piv else 0 for c in range(n)] for k in range(n) if k not in piv]
    return None if any(row[n] % K.p for row in M[len(piv):]) else [M[piv.index(c)][n] if c in piv else 0 for c in range(n)], kernel
