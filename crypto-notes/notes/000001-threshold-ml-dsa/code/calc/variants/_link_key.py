"""Parts for link_key_inputs.py: key generation of Frazil for large groups in the form with a link (proofs/frazil-large.md, section 5, Tables A and B).

Points modulo q and over GR(2^64, 5), terms, pads, lists, roots, lifted values and stores are real, at full size. One ideal part stands for the engine: it deals sources and masks,
runs the gates on bits, gives the replies of lifts and the product, opens rho and the coin, and passes a holder only if all rows and the sums of the link hold. Tests of the base have no name here and are never dropped, but for two at the request, on the own salt and on distinct dealers.
"""
import os
from pathlib import Path

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
from numba import njit

from _inputs_kit import Net, Party, Refused, controls, step
from _inputs_kit import H as name_of

BASE = {"__name__": "signer"}
exec((Path(__file__).resolve().parent / "tables_large_toy.py").read_text().split("def sign(name")[0], BASE)      # the signer, as built, on a model
globals().update({k: v for k, v in BASE.items() if not k.startswith("_")})
RING5 = Ring(5, 3)
BASE["RINGS"] = {(5, 3): RING5}
LINES, SUMS, SPARES, ROOT, DIV = 564, 9, 4, 1862315, 1898495
FIT = dict(way="link", dealers=(0, 1, 2), packed=True, share=False, early=False)


def qpow(x, e):
    r, x = np.ones_like(x), x % q
    while e:
        r, x, e = r * x % q if e & 1 else r, x * x % q, e >> 1
    return r


def trits(a, a2, cube):
    """The wire of a trit, from points or values of a and its square and the opened cube."""
    r = qpow(qpow(cube, ROOT), q - 2)
    return (a * r - a2 * (r * r % q)) % q * pow(DIV, -1, q) % q


def picks(cube):
    """The residue behind each of the 5,632 trits. Zeros take the spares with other cubes, in order."""
    at, zero, spare = np.arange(5632), np.flatnonzero(cube[:5632] == 0), 5632 + np.flatnonzero(cube[5632:])
    if len(zero) > len(spare):
        return None
    at[zero] = spare[:len(zero)]
    return at


def fold(T, top=7):
    """The low 20 digits of L + 8191 (Q + 1), with this many digits of Q."""
    return (T % 2 ** 23 + 8191 * ((T >> 23) % 2 ** top + 1)) % 2 ** 20


def gamma(s, weight=12): return (star(s[:1280], s[:1280]) + weight * star(s[1280:], s[1280:]))[:128]
def meets(s): g = gamma(s); return g[0] <= CAPS[0], (g[1:] ** 2).sum() <= CAPS[1]
def turned(s, t): y = np.roll(s.reshape(5, 256), t, 1).copy(); y[:, :t] *= -1; return y


@njit(cache=False)
def ring_star(x, weight, taps):
    """The first 128 coefficients of the sum of weight_l x_l x_l^* over the ring of points."""
    out = np.zeros((128, 9), np.uint64)
    for l in range(11):
        for k in range(128):
            acc = np.zeros(9, np.uint64)
            for i in range(256):
                a, b = x[256 * l + (i + k) % 256], x[256 * l + i]
                for u in range(5):
                    v = a[u] if i + k < 256 else np.uint64(0) - a[u]
                    for t in range(5):
                        acc[u + t] += v * b[t]
            out[k] += acc * weight[l]
    for i in range(8, 4, -1):
        for t in taps:
            out[:, i - 5 + t] -= out[:, i]
    return out[:, :5].copy()


def lift(e, square):
    """The root with the parity e, and the factor iota."""
    y = 0 * square
    for _ in range(64):
        y = square - y * y
    root = np.where(e == 1, ~y, y)
    d = ~(root * U(2))
    inv_ = d.copy()
    for _ in range(6):
        inv_ = inv_ * (U(2) - d * inv_)
    return root, inv_


class Shape:
    """Points, slots and weights, as in the signer."""

    def __init__(s, M, f, k):
        R = RING5
        s.M, s.f, s.k, s.kz, s.pt, s.sl, s.qp, s.qs = M, f, k, 2 ** int(log2(k)), R.at(range(k, k + M)), R.at(range(k)), list(range(1, M + 1)), [-i for i in range(k)]
        s.through = {n: (weights(np.r_[s.sl[:n], s.pt[:f]], s.pt, R.taps), qweights(s.qs[:n] + s.qp[:f], s.qp)) for n in (1, k)}
        s.L, s.Lq, s.sel, s.rsel = weights(s.pt, s.sl, R.taps), qweights(s.qp, s.qs), qweights(s.qs, s.qp), weights(s.sl, s.pt, R.taps)
        s.nw = -(-LINES // (3 * k))
        i = np.arange(LINES)
        s.bit = i // (3 * k), i // 3 % k, i % 3      # wire, slot and lane of the bits of a line

    def deal(s, rng, v):
        x = np.r_[v, rng.integers(0, 2 ** 64 - 1, (s.f,) + v.shape[1:], dtype=U, endpoint=True)]
        return apply(s.through[len(v)][0], x.reshape(len(x), -1, 5), RING5.taps).reshape((s.M,) + v.shape[1:])

    def qdeal(s, rng, v): return np.tensordot(s.through[len(v)][1], np.r_[v % q, rng.integers(0, q, (s.f,) + v.shape[1:])], 1) % q
    def by(s, c, x): return scale(np.tile(c, (x.size // 5, 1)), np.ascontiguousarray(x).reshape(-1, 5), RING5.taps).reshape(x.shape)
    def values(s, pts): return apply(s.L, np.ascontiguousarray(pts), RING5.taps)
    def places(s, pro):
        """Wire and slot of the residue of each line."""
        i = np.arange(LINES) - np.arange(LINES) % 2 * pro["share"]
        return (i // s.k, i % s.k) if pro["packed"] else (i, 0 * i)


shapes = lru_cache(None)(Shape)
plain_ = lambda x: np.asarray(x).astype(U)[..., None] * np.eye(5, dtype=U)[0]


class Ideal:
    """The engine: sources, masks, gates on bits, rows and the link."""

    def __init__(E, W, want=None, zeros=()): E.W, E.want, E.zeros, E.runs, E.secret = W, want, zeros, {}, W.net.rng.bytes(32)

    def run(E, rid, dealers, pro):
        if rid not in E.runs:
            W, G, rng = E.W, E.W.G, np.random.default_rng(list(H(E.secret, rid)))
            while True:      # a play may wait for a key on one side of the test
                a = rng.integers(1, q, 5632 + SPARES)
                a[list(E.zeros)] = 0
                cube = qpow(a, 3)
                t = centre(trits(a, a * a % q, cube)[picks(cube)], q)
                if not E.want or E.want(3 * t[:2816] + t[2816:]):
                    break
            u64 = lambda *n: rng.integers(0, 2 ** 64 - 1, n, dtype=U, endpoint=True)
            wire, slot = G.places(pro)
            xi = rng.integers(0, q, (len(dealers), wire.max() + 1, G.k if pro["packed"] else 1))
            for n, d in enumerate(dealers):      # the adversary names the values of corrupt owners
                if W.p[d].corrupt and W.p[d].xi is not None:
                    xi[n, wire, slot] = W.p[d].xi
            rho, rr, equal, mu = u64(20, G.nw, G.k, 3), u64(64, G.k, 3), u64(2816), rng.integers(0, q, (G.kz, G.k, 1280 // G.kz))
            mu[:, G.kz:] *= not (W.forms("zero slots") and W.forms("zero mask"))
            mu = mu if W.forms("mask for each turn") else mu[[0] * G.kz]
            turn = [G.qdeal(rng, m) for m in mu]
            each = lambda x, n: np.arange(n) * W.forms("mask for each " + x)
            sel = np.arange(G.k) < (G.k if W.forms("equal slots") else 1)
            pts = dict(a=G.qdeal(rng, a[None]), ma=G.qdeal(rng, rng.integers(0, q, (1, len(a))))[:, each("square", len(a))], xi=G.qdeal(rng, xi.sum(0).T), rho=G.deal(rng, np.moveaxis(rho @ RING5.IN, 2, 0)),
                       rr=G.deal(rng, np.moveaxis(rr @ RING5.IN, 1, 0)), single=G.deal(rng, plain_(u64(1, 2816)))[:, each("coefficient", 2816)], equal=G.deal(rng, plain_(sel[:, None] * equal)),
                       mg=G.deal(rng, plain_(u64(1, 129))), turn=np.array(turn if W.forms("mask for each turn") else [turn[0]] * G.kz).swapaxes(0, 1))
            E.runs[rid] = dict(s=3 * t[:2816] + t[2816:], xi=xi[:, wire, slot], masks=rng.integers(0, 2 ** 23, (len(dealers), LINES)), rho=rho, rr=rr, pts=pts, dealers=dealers,
                               seed=rng.bytes(32), coin=rng.bytes(32), terms={}, took={}, made={}, asked={})
        return E.runs[rid]

    def deal(E, rid, j):
        r = E.runs[rid]
        return dict({x: v[j] for x, v in r["pts"].items()}, own={n: (r["xi"][n], r["masks"][n]) for n, d in enumerate(r["dealers"]) if d == j})

    def opens(E, rid, what):
        """A drawn value shows once all honest holders have sent its place."""
        r = E.runs[rid]
        return r[what] if r["asked"].get(what, set()) >= set(E.W.honest) else None

    def weights(E, coin): return np.random.default_rng(list(coin)).integers(0, q, (SUMS, LINES))

    def gates(E, rid):
        """Adders and the fold on the lists in the view of an honest holder, and the public replies of all lifts."""
        W, r = E.W, E.runs[rid]
        n, (wire, slot, lane) = W.n, W.G.bit
        r["V"] = r["took"][W.honest[0]]["lists"] ^ r["masks"]
        digits = fold(r["V"].sum(0), 7 if W.forms("all carries") else 1) >> np.arange(20)[:, None] & 1
        at, m = r["rho"][:, wire, slot, lane], (n - np.arange(20) % 4)[:, None].astype(U)
        cut = lambda x, m: x << U(64) - m >> U(64) - m
        r["made"]["lift"] = out = dict(e=digits.astype(U) ^ at & U(1), square=cut(at * at + at, m), more=cut(r["rr"][:, 0] * r["rr"][:, 0] + r["rr"][:, 0], (64 - np.arange(64) - (64 - n))[:, None].clip(1).astype(U)))
        return out

    def product(E, rid):
        W, r = E.W, E.runs[rid]
        D = r["took"][W.honest[0]]["D"]
        R = [sum(int(b & U(1)) << i for i, b in enumerate(r["rr"][:W.sources, 0, lane])) for lane in W.lanes]
        caps = [c if W.forms("cap on Y%d" % (i + 1)) else 2 ** 44 for i, c in enumerate(CAPS)]
        r["made"]["product"] = int(all((int(d) - x) % 2 ** W.n <= c for d, x, c in zip(D, R, caps)))
        return r["made"]["product"]

    def passes(E, rid):
        W, r = E.W, E.runs[rid]
        true = dict(r["made"], seed=r["seed"], **{x: total(x, t.values(), W.n) for x, t in r["terms"].items() if len(t) == W.G.M})
        views = [r["took"].get(j, {}) for j in W.honest]
        same = lambda a, b: name_of(a) == name_of(b)
        if not all(v.keys() == views[0].keys() >= set(PLACES) and all(same(v[x], true[x] if x in true else views[0][x]) for x in v) for v in views):
            return False
        gap = (r["V"].sum(0) - r["xi"].sum(0) - views[0]["d"]) % q 
        return not W.forms("ties") or not (E.weights(r["coin"]) * gap % q).sum(1).__mod__(q).any()


PLACES = ("square", "cube", "d", "lists", "lift", "keep", "gamma", "y2", "D", "product", "seed", "t", "turn")
RESIDUES = ("square", "cube", "d", "t", "turn")


def total(place, terms, n):
    out = sum(terms)
    if place in RESIDUES:
        return out % q
    out = out.copy()
    if place == "keep":
        out[1] &= U(2 ** 17 - 1)
    return out & U(2 ** n - 1) if place == "D" else out


def ending(*fields):
    """A step of an open run. Each refusal ends the run."""
    def mark(f):
        f = step(*fields)(f)

        def run(s, **msg):
            out = f(s, **msg)
            s.b = s.b if out is not None or s.corrupt else None
            return out
        return run
    return mark


class Holder(Party):
    """A holder in key generation. xi and lie are moves of a corrupt dealer. The caller keeps the count of runs."""

    def __init__(s, W, j, corrupt):
        super().__init__(W.net, j, corrupt)
        s.W, s.j, s.pro, s.newest, s.b, s.key, s.xi, s.lie, s.count = W, j, None, None, None, None, None, None, 0

    def must(s, holds):
        if not holds and not s.corrupt:
            raise Refused("base")

    @step("pro")
    def profile(s, pro):
        ds = pro["dealers"]
        s.need(**{"f + 1 dealers": len(ds) == s.W.G.f + 1 <= 127}, distinct_in_the_profile=len(set(ds)) == len(ds), own_residue=len(set(zip(*s.W.G.places(pro)))) == LINES)
        s.pro = pro
        return True

    @step()
    def salt(s):
        s.must(s.pro)
        s.newest = s.fresh(64)
        return s.newest

    @step("way", "salts", "dealers?")
    def join(s, way, salts, dealers=None):
        s.must(s.pro and len(salts) == s.W.G.M and all(type(x) is bytes and len(x) == 64 for x in salts) and way == s.pro["way"] == "link")
        s.need(own_salt=s.newest == salts[s.j], leave=s.count < s.W.cap)
        ds = s.pro["dealers"] if dealers is None or s.W.forms("formed dealers") else dealers
        s.must(len(ds) == len(s.pro["dealers"]) and all(d in range(s.W.G.M) for d in ds))      # one dealer for each position of the code
        s.need(distinct_at_the_request=len(set(ds)) == len(ds))      # B3 on lines
        rid, s.newest, s.count = name_of("name", s.pro, ds, salts), None, s.count + 1
        s.W.E.run(rid, ds, s.pro)["took"][s.j] = {}
        s.b = b = dict(s.W.E.deal(rid, s.j), rid=rid, g=rid, ds=ds, took={})
        return rid, s.send("square", s.W.G.Lq[0, s.j] * ((b["a"] * b["a"] - b["ma"] * s.W.forms("kept square")) % q) % q)

    def send(s, place, term):
        """Notes the term for the rows, and adds the pads on the own digest."""
        b, out = s.b, term
        s.W.E.runs[b["rid"]]["terms"].setdefault(place, {})[s.j] = term
        for l in set(range(s.W.G.M)) - {s.j}:
            pad = np.frombuffer(H(s.W.pair[s.j, l], place, b["g"], size=8 * term.size), U).reshape(term.shape)
            out = (out + (1 if s.j < l else -1) * (pad % U(q)).astype(I)) % q if place in RESIDUES else out + pad if s.j < l else out - pad
        return out

    def take(s, place, after, reply, shape=None, under=None):
        """One reply to a place, in its form and after the steps before it."""
        b = s.b
        s.must(b and place not in b["took"] and set(after) <= b["took"].keys())
        s.must(shape is None or isinstance(reply, np.ndarray) and reply.shape == shape and reply.dtype == (I if place in RESIDUES + ("lists",) else U) and (reply >= 0).all() and (under is None or (reply < under).all()))
        b["took"][place], b["g"] = reply, name_of("chain", b["g"], place, reply)
        s.W.E.runs[b["rid"]]["took"].setdefault(s.j, {})[place] = reply
        return b

    def ask(s, what): s.W.E.runs[s.b["rid"]]["asked"].setdefault(what, set()).add(s.j)

    @ending("reply")
    def squares(s, reply):
        b = s.take("square", (), reply, (5632 + SPARES,), q)
        b["a2"] = (b["ma"] * s.W.forms("kept square") + reply) % q
        return s.send("cube", s.W.G.Lq[0, s.j] * (b["a"] * b["a2"] % q) % q)

    def turns(s):
        b, G, W = s.b, s.W.G, s.W
        out = []
        for t in range(G.kz):
            y = turned(b["s"][:1280], t) if W.forms("sign") else np.roll(b["s"][:1280].reshape(5, 256), t, 1)
            y = np.c_[y, -y[:, :G.kz]] % q
            out.append([(G.Lq[0, s.j] * y[:, u:u + 256:G.kz].ravel() - G.Lq[u, s.j] * b["turn"][t]) % q for u in range(W.filled)])
        return s.send("turn", np.array(out))

    @ending("reply")
    def cubes(s, reply):
        b, G = s.take("cube", ("square",), reply, (5632 + SPARES,), q), s.W.G
        s.need(cube=lambda: (qpow(reply, (q - 1) // 3) == (reply > 0)).all())
        at = picks(reply)
        s.must(at is not None)
        t = trits(b["a"], b["a2"], reply)[at]
        b["s"], (wire, slot) = (3 * t[:2816] + t[2816:]) % q, G.places(s.pro)
        Y = (np.pad(b["s"] + 4, (0, 4)).reshape(LINES, 5) * 16 ** np.arange(5)).sum(1) + 2 ** 20 - 8191
        if not s.W.forms("coin after the lists"):
            s.ask("coin")
        return s.send("d", (G.Lq[0, s.j] * (Y % q) - G.Lq[slot, s.j] * b["xi"][wire]) % q)

    @ending("reply")
    def differences(s, reply):
        b = s.take("d", ("cube",), reply, (LINES,), q)
        V = {n: (xi + reply * (n == 0)) % q for n, (xi, _) in b["own"].items()}
        b["listed"] = {n: (s.lie(v) if s.lie else v) ^ b["own"][n][1] for n, v in V.items()}
        return b["listed"], s.turns() if s.pro["early"] else None

    @ending("reply", "turn?")
    def lists(s, reply, turn=None):
        b = s.take("lists", ("d",), reply, (len(s.b["ds"]), LINES) if s.b else 0, 2 ** 23)
        s.must(all((reply[n] == x).all() for n, x in b["listed"].items()) and (turn is None) != s.pro["early"])
        if turn is not None:
            s.take("turn", (), turn, (s.W.G.kz, s.W.filled, 1280 // s.W.G.kz), q)
        s.ask("coin")
        return True

    @ending("e", "square", "more")
    def lifts(s, e, square, more):
        b, G, R = s.take("lift", ("lists",), dict(e=e, square=square, more=more)), s.W.G, RING5
        s.must(e.shape == square.shape == (20, LINES) and more.shape == (64, 3) and (e < 2).all() and not (square & U(1)).any() and not (more & U(1)).any())
        (root, iota), (wire, slot, lane), b["more"] = lift(e, square), G.bit, lift(0 * more, more)
        read = np.array([G.by(G.L[u, s.j], b["rho"]) @ R.OUT for u in range(G.k)])[slot, :, wire, lane].T
        bits = (iota * (read - root * U(s.j == 0)) << (np.arange(20) % 4)[:, None].astype(U)).reshape(5, 4, LINES).sum(1).T.ravel()[:2816] - U(4 * (s.j == 0))
        bits[1280:] *= U(s.W.forms("lines for s2"))
        return s.send("keep", np.array([bits - G.by(G.L[0, s.j], b[x])[:, 0] for x in ("single", "equal")]))

    @ending("reply")
    def kept(s, reply):
        b, G = s.take("keep", ("lift",), reply, (2, 2816)), s.W.G
        s.must((reply[1] < 2 ** 17).all())
        b["single"] = b["single"] + plain_(reply[0])
        b["equal"] = b["equal"] + (plain_(reply[1]) if s.W.forms("equal slots") else reply[1][:, None] * G.rsel[s.j, 0]) & U(2 ** 17 - 1)
        g = ring_star(b["single"], np.array([1] * 5 + [12 if s.W.forms("weights") else 1] * 6, U), RING5.taps)
        return s.send("gamma", G.by(G.L[0, s.j], g - b["mg"][:128])[:, 0])

    @ending("reply")
    def gammas(s, reply):
        b, G = s.take("gamma", ("keep",), reply, (128,)), s.W.G
        b["gam"] = b["mg"][:128] + plain_(reply)
        return s.send("y2", G.by(G.L[0, s.j], scale(b["gam"][1:], b["gam"][1:], RING5.taps).sum(0)[None] - b["mg"][128:])[:, 0])

    @ending("reply")
    def squared(s, reply):
        b, G, W = s.take("y2", ("gamma",), reply, (1,)), s.W.G, s.W
        Y, (root, iota) = G.by(G.L[0, s.j], np.r_[b["gam"][:1], b["mg"][128:] + plain_(reply)])[:, 0], b["more"]
        R = (iota * (G.by(G.L[0, s.j], b["rr"]) @ RING5.OUT - root * U(s.j == 0)) << np.arange(64, dtype=U)[:, None])[:W.sources].sum(0)
        return s.send("D", Y + R[list(W.lanes)])

    @ending("reply")
    def masked(s, reply): return bool(s.take("D", ("y2",), reply, (2,)))

    @ending("reply")
    def product(s, reply):
        s.must(reply in (0, 1))
        s.take("product", ("D",), reply)
        s.need(product=reply == 1)
        return True

    @ending()
    def open_rho(s):
        s.must(s.b and "D" in s.b["took"])
        s.need(rho_waits=s.b["took"].get("product") == 1)
        s.ask("seed")
        s.b["opened"] = True
        return True

    @ending("reply")
    def seed(s, reply):
        s.must(s.b and "opened" in s.b and type(reply) is bytes and len(reply) == 32)
        b = s.take("seed", (), reply)
        return s.send("t", s.W.G.Lq[0, s.j] * ((matrix(reply)[0].times(b["s"][:1280]) + b["s"][1280:]) % q) % q)

    @ending("reply")
    def public(s, reply):
        s.take("t", ("seed",), reply, (1536,), q)
        return True if s.pro["early"] else s.turns()

    @ending("reply")
    def turned_(s, reply): return bool(s.take("turn", ("t",), reply, (s.W.G.kz, s.W.filled, 1280 // s.W.G.kz), q))

    @ending()
    def end(s):
        """The check, and the store."""
        b, G = s.b, s.W.G
        s.must(b and set(PLACES) <= b["took"].keys())
        s.need(own_pass=lambda: s.W.E.passes(b["rid"]))
        turn = (b["turn"] + sum(b["took"]["turn"][:, u] * G.sel[s.j, u] % q for u in range(s.W.filled))) % q
        s.key, s.b = dict(kid=name_of("keyname", b["g"]), seed=b["took"]["seed"], t=b["took"]["t"], equal=b["equal"], gam=b["gam"], turn=turn, own=s.fresh(32)), b if s.corrupt else None
        return s.key["kid"]


matrix = lru_cache(4)(lambda seed: (lambda a: (Matrix(a), a))(expand_a(seed)))


class World:
    def __init__(W, net, M=7, f=2, k=2, corrupt=(1, 2), want=None, zeros=(), cap=9, **pro):
        W.net, W.G, W.cap, seed = net, shapes(M, f, k), cap, net.rng.bytes(32)
        W.E = Ideal(W, want, zeros)
        W.pair = {(j, l): H(seed, "pair", min(j, l), max(j, l), size=32) for j in range(M) for l in range(M)}
        W.p, W.honest = [Holder(W, j, j in corrupt) for j in range(M)], [j for j in range(M) if j not in corrupt]
        W.n = 64 if W.forms("64 digits") else 62
        W.sources, W.lanes, W.filled = W.n if W.forms("64 sources") else 62, (0, int(W.forms("own R"))), W.G.kz if W.forms("zero slots") else k
        W.pro = dict(FIT, **dict(dict(dealers=tuple(range(f + 1))), **pro))
        [p.profile(pro=W.pro) for p in W.p]

    def forms(W, rule):
        """A rule on how a value is formed, which corrupt parties follow too."""
        W.net.met.add(rule)
        return rule not in W.net.drop

    def generate(W, move=(), order=("product", "seed"), salts=None, **more):
        """The coordinator. It holds no secret. Gives the public view if all honest holders store."""
        v, E, move = {}, W.E, dict(move)
        W.view = v

        def ask(name, **msg):
            got = [getattr(p, name)(**msg) for p in W.p]
            if any(x is None for x in got):
                raise Refused(name)
            return got

        def add(place, terms):
            v[place] = total(place, terms, W.n)
            v[place] = move[place](v[place], v) if place in move else v[place]
            return v[place]
        try:
            v["salts"] = salts or ask("salt")
            got = ask("join", way="link", salts=v["salts"], **more)
            rid = W.rid = got[0][0]
            W.run = E.runs[rid]
            d = add("d", ask("cubes", reply=add("cube", ask("squares", reply=add("square", [x[1] for x in got])))))
            v["coin"] = E.opens(rid, "coin")
            move.get("before", lambda v: 0)(v)
            got = ask("differences", reply=d)
            lists = {n: x for y, _ in got for n, x in y.items()}
            lists = np.array([lists[n] for n in sorted(lists)])
            ask("lists", reply=lists, **(dict(turn=add("turn", [x[1] for x in got])) if W.pro["early"] else {}))
            D = add("D", ask("squared", reply=add("y2", ask("gammas", reply=add("gamma", ask("kept", reply=add("keep", ask("lifts", **E.gates(rid)))))))))
            ask("masked", reply=D)
            for x in order:
                if x == "product":
                    ask("product", reply=E.product(rid))
                else:
                    ask("open_rho")
                    got = ask("public", reply=add("t", ask("seed", reply=E.opens(rid, "seed"))))
            if not W.pro["early"]:
                ask("turned_", reply=add("turn", got))
            return v if len(set(ask("end"))) == 1 else None
        except Refused:
            return None

    # what the stores hold; only judges and the ideal batches of the signer read this
    def copies(W): return centre(W.G.values(np.array([p.key["equal"] for p in W.p]))[:, :, 0].astype(I) % 2 ** 17, 2 ** 17)
    def differ(W): return bool((W.copies() != W.run["s"]).any())

    def signer(W, T, T1, T2):
        """The signer of the base on the stored points. Its batches read the ring copy in the slot of each attempt."""
        G, key, K = W.G, W.p[W.honest[0]].key, object.__new__(Key)
        g = Group(G.M, G.f, T, 5, 3, G.k, T1, T2, 12, int(W.net.rng.integers(2 ** 30)), key=1)
        K.s, K.gam, (K.A, a), K.t = W.run["s"], gamma(W.run["s"]), matrix(key["seed"]), key["t"]
        K.off, K.t1, copies, turn = Offsets(a), power2round(K.t)[0], W.copies(), count()
        K.pk = key["seed"] + pack(K.t1, 10)
        K.verifier = mldsa.MLDSA65PublicKey.from_public_bytes(K.pk)
        K.u = lambda x: (lambda c: star(x[:1280], c[:1280]) + 2 * star(x[1280:], c[1280:]))(copies[next(turn) % G.k])
        g.K, g.pgam, g.turn = K, np.array([p.key["gam"] for p in W.p]), [np.array([p.key["turn"][t] for p in W.p]) for t in range(G.kz)]
        g.pair.update({(j, j): p.key["own"] for j, p in enumerate(W.p)})
        return g
