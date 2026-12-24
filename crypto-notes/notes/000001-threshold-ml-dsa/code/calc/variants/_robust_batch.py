"""A batch of attempts in two parts, its locks, the run for u and the replay (proofs/tables-large-robust.md, section 2), on the engine's toy.

Most messages of a party pass tx(), which records them and plays a lie. Signed marks and keys shown in a complaint, for a replay or at a gate pass lie() alone, with no record. Salts and the values that stand for paths are read from the party's state and take no lie. A replay runs the same code on opened keys and the recorded messages.
A party that has stopped or opened keeps back only its MACs and locks, and what waits for them. Its other messages still go out and its digest follows the replies, so a stopped party that sends MACs goes on with the whole check.
A polynomial has D = 16 coefficients modulo 2^17, an attempt one polynomial x, and the check ring 24 bits.
"""
from itertools import combinations

from numba import njit

from _large_engine import *
from _robust_keys import Event, Keys


@njit(cache=False)
def product(a, b, mask):
    """Products in GR(2^n, 8)[y]/(y^3 + y + 1), or in GR(2^n, 8) if the middle axis has length one."""
    n, e = a.shape[0], a.shape[1]
    out, o = np.zeros((n, e, 8), np.int64), np.zeros((5, 15), np.int64)
    for m in range(n):
        o[:] = 0
        for i in range(e):
            for t in range(8):
                v = a[m, i, t]
                if v:
                    for j in range(e):
                        for u in range(8):
                            o[i + j, t + u] += v * b[m, j, u]
        for i in range(2 * e - 2, e - 1, -1):
            o[i - 3] -= o[i]
            o[i - 2] -= o[i]
        for i in range(e):
            for t in range(14, 7, -1):
                for u in (0, 1, 3, 4):
                    o[i, t - 8 + u] -= o[i, t]
            for t in range(8):
                out[m, i, t] = o[i, t] & mask
    return out


def fast(ring, e):
    def times(a, b):
        a, b = np.broadcast_arrays(a, b)
        return product(np.ascontiguousarray(a, np.int64).reshape(-1, e, 8), np.ascontiguousarray(b, np.int64).reshape(-1, e, 8), ring.mod - 1).reshape(a.shape)
    return times


for _R in (RINGS["E"], RINGS["R"]):      # y^3 + y + 1 over GR(2^n, 8)
    _R.mul, _R.lm = fast(_R, 1), fast(_R, 3)
    _R.e, _R.my, _R.eps = 3, [1, 1, 0], np.zeros((8, 3, 8), np.int64)
    _R.eps[:, 0, :] = _R.dual.T
E, R, D, MOD, SLOTS, eye = RINGS["E"], RINGS["R"], 16, 1 << 17, 4, lambda n: np.eye(n, dtype=np.int64)


class Fail(Exception):
    """A test of the coordinator has failed."""


class Complaint(Exception):
    pass


class Points(Geo):
    """The points of N holders are fixed, and a batch runs on some of them."""

    def __init__(s, ring, who, f, k):
        super().__init__(ring, len(who), f, k)
        s.p = np.array([ring.at(j + SLOTS) for j in who])
        s.L = ring.lagrange(s.p, s.a)
        s.read, s.memo = ring.big(s.L), {}
        s.low = np.kron(eye(k), eye(8)[:4])      # lane b of a slot -> coordinate b

    def code(s, kind, aim=None):
        if kind != "equal4":
            return super().code(kind, aim)
        T = s.through(*s.free(False))
        return np.r_[mm(np.tile(eye(8)[:4], s.k), T[:8 * s.k], s.R.mod), T[8 * s.k:]]

    def panel(s, n, start=0):
        """Weights [slot, party] over n parties, and zero at the others."""
        if ("panel", n, start) not in s.memo:
            at, W = [(start + i) % s.M for i in range(n)], np.zeros_like(s.L)
            W[:, at] = s.R.lagrange(s.p[at], s.a)
            s.memo["panel", n, start] = W
        return s.memo["panel", n, start]

    def decode(s, x, deg, need):
        """The polynomials of this degree that meet 'need' of the points [n, M, w], or None."""
        for who in combinations(range(s.M), deg + 1):
            full = mm(x[:, list(who)].reshape(len(x), -1), s.through(0, who), s.R.mod).reshape(x.shape)
            if (full == x).all((0, 2)).sum() >= need:
                return full
        return None


points = lru_cache(None)(lambda ring, who, f, k: Points(RINGS[ring], who, f, k))
coords = lambda x: x.reshape(-1)


def star(x, s):
    """x s^* modulo X^D + 1 and 2^17."""
    return np.array([sum((1 if k >= i else -1) * int(x[k]) * int(s[(k - i) % D]) for k in range(D)) % MOD for i in range(D)])


def cross(e):
    """C[i, k] with (x e^*)_i = sum_k C[i, k] x_k."""
    return np.array([[(1 if k >= i else -1) * e[(k - i) % D] for k in range(D)] for i in range(D)]) % MOD


class Committee:
    def __init__(s, N, f, seed, drop=()):
        s.N, s.f, s.keys, s.drop, s.kid = N, f, Keys(N, seed, drop), set(drop), H("kid", seed)
        g = points("R", tuple(range(N)), f, 1)
        s.s = R.rnd((D,), "key", seed) % 9 - 4
        s.pts = g.poly((s.s % MOD).reshape(2, 8), R.rnd((2, 8 * f), "key points", seed), True)      # the key on two single whole wires


class Robust(Batch):
    def __init__(s, com, who, seed, A=3, k=None, cheats=(), lie=None, false=None, move=None, replay=None):
        f, M = com.f, len(who)
        super().__init__(M, f, k or (M - 2 * f + 1) // 2, seed, com.drop, move)
        s.com, s.who, s.A, s.lie, s.false = com, tuple(who), A, lie or (lambda name, j, x, s: x), false or {}
        s.rid, s.rec, s.old, s.part, s.honest, s.cheats, s.off = s.g[0], {}, replay, "x", not replay, list(cheats), []
        s.locked, s.dead, s.stopped, s.quiet, s.K = [0] * M, [False] * M, [False] * M, False, [()] * M
        s.store = [{} for _ in range(M)]      # the subkeys of both parts, in memory from Join on
        s.nw, s.nr, s.key_pts = -(-4 // s.k), -(-2 // s.k), com.pts[:, list(who)]

    def G(s, r): return points(r, s.who, s.f, 2 if r == "F" else s.k)      # the bundles of mu have two slots on any set
    def classes(s): return [np.flatnonzero([x == y for x in zip(s.g, map(tuple, s.K))]) for y in dict.fromkeys(zip(s.g, map(tuple, s.K)))]
    def label(s, part): return part, s.com.kid, s.rid

    def true_key(s, a, b, part):
        K = s.com.keys
        return H(K.k[s.who[a]][s.who[a]], "own", part, s.rid) if a == b else K.sub(s.who[a], s.who[b], s.label(part))

    def key(s, a, b, part=None):
        """The key of this part as a holds it toward b."""
        part = part or s.part
        return s.old[1][a][part][b] if s.old else s.false.get((a, b, part)) or s.true_key(a, b, part)

    def mac_label(s, step, j, v): return ("mac", s.com.kid, s.rid, step) + ((s.who[j], s.who[v]) if "direction" not in s.drop else ())
    def term(s, j, l, a): return s.false.get((j, l, "term", a)) or s.com.keys.sub(s.who[j], s.who[l], ("term", s.com.kid, s.rid, a))

    def tx(s, name, x, axis=0, only=None):
        """Messages of all parties along an axis, or of one. Live: lies are played and recorded. Replay: the first that differ are named."""
        if s.old:
            was = s.old[0].rec[name]
            off = [only] * bool((x != was).any()) if only is not None else np.flatnonzero(np.moveaxis(x != was, axis, 0).reshape(s.M, -1).any(1))
            s.off += [s.who[j] for j in off]
            return was.copy()
        x = np.moveaxis(x.copy(), axis, 0) if only is None else x.copy()
        for j in range(s.M) if only is None else [only]:
            y = s.lie(name, j, x[j] if only is None else x, s)
            if y is None:
                raise Event("late", [s.who[j]], "silent at %s" % (name,))
            if only is None:
                x[j] = y
            else:
                x = y
        s.rec[name] = x = np.moveaxis(x, 0, axis) if only is None else x
        return x.copy()

    def round(s, name):
        """In a replay, the parties whose messages differ in this round are named."""
        if s.old and s.off and not s.quiet:
            raise Event("named", s.off, "replay at " + name)

    def deal(s, r, name, G, p, n, label, shift=0):
        g = s.G(r)
        S, piv, who = g.systematic(name, G, p)
        mine, theirs = (np.zeros((n, G.shape[1]), np.int64) for _ in range(2))
        for j in range(s.M):
            a, b, size = s.key(p, j), s.key(j, p), (n, int((who == j).sum()))
            mine[:, who == j] = g.R.rnd(size, a, "deal", s.rid, p, r, label)
            theirs[:, who == j] = mine[:, who == j] if a == b else g.R.rnd(size, b, "deal", s.rid, p, r, label)
        true = (mm(((mine - shift) % g.R.mod)[:, piv], S, g.R.mod) + shift) % g.R.mod
        theirs[:, who == p] = true[:, who == p]
        s.log["dealt", label, p] = true
        listed = np.ones(G.shape[1], bool)
        listed[piv], listed[who == p] = False, False
        corr = np.zeros_like(true)
        corr[:, listed] = s.tx(("list", label, r, p), ((mine - true) % g.R.mod)[:, listed], only=p) % g.R.mod
        return theirs.reshape(n, -1, s.M, g.R.w), corr.reshape(n, -1, s.M, g.R.w)

    def lifts(s, n, name):
        """As in _large_engine.py, but a dealer aims its covers at its own word and not at the streams of the receivers."""
        if "own aim" in s.drop:
            return super().lifts(n, name)
        gR, gE, X = s.G("R"), s.G("E"), s.G("E").mix()
        rho = [s.deal("R", "wire", gR.code("wire"), p, 8, name) for p in range(s.M)]
        word = [s.log["dealt", name, p].reshape(8, -1, s.M, gR.R.w)[:, 0] for p in range(s.M)]
        aim = [gE.poly((gR.values(w % gR.R.mod) & 1) @ gE.inn & 1, np.zeros((8, s.f * 8), np.int64)).reshape(8, -1) for w in word]
        cov = [s.deal("E", "cover", gE.code("cover"), p, 8, name, aim[p]) for p in range(s.M)]
        mixed = lambda xs, i, mod: mm(X[:n], np.concatenate([x[i].reshape(8, -1) for x in xs]), mod).reshape(n, s.M, 8)
        x = s.hand("R", mixed(rho, 0, gR.R.mod), mixed(rho, 1, gR.R.mod), None, name)
        s.domain("R", x)
        return x, mixed(cov, 0, 2), mixed(cov, 1, 2)

    def pads(s, r, shape, name):
        out = np.zeros((s.M,) + shape, np.int64)
        for j in range(s.M):
            for l in range(s.M):
                if l != j:
                    out[j] += (1 if j < l else -1) * RINGS[r].rnd(shape, s.key(j, l), "pad", r, name, s.g[j])
        return out % RINGS[r].mod

    def mac(s, step, j, v, key, words, g): return np.frombuffer(H(key, step, *((s.who[j], s.who[v]) if "ends" not in s.drop else ()), g, words), np.uint8)

    def macs(s, step, sent, seen):
        """One MAC toward each other party under a subkey for this step and direction, and one sum for each receiver."""
        if s.old:
            return
        K, zero = s.com.keys, np.zeros(32, np.uint8)
        sub = lambda a, b, j, v: s.false.get((a, b, "mac")) or K.sub(s.who[a], s.who[b], s.mac_label(step, j, v))
        on = [j in s.cheats or s.alive[j] and (not s.dead[j] or "dead" in s.drop) or "after a stop" in s.drop for j in range(s.M)]      # a party that has stopped or opened sends no MAC
        out = s.tx(("macs", step), np.array([[s.mac(step, j, v, sub(j, v, j, v), sent(j, v), s.g[j]) if j != v and on[j] else zero for v in range(s.M)] for j in range(s.M)]))
        total = s.do("macs " + step, np.bitwise_xor.reduce(out, 0), out)
        for v in range(s.M):
            want = [s.mac(step, j, v, sub(v, j, j, v), seen(j, v), s.g[v]) if j != v else zero for j in range(s.M)]
            s.alive[v] &= (np.bitwise_xor.reduce(want) == total[v]).all()
        s.alive[s.cheats] = True      # cheaters never stop by themselves
        s.stopped = [a or not b for a, b in zip(s.stopped, s.alive)]
        says = s.tx(("complains", step), (~s.alive).astype(np.int64)[:, None])[:, 0]
        if s.honest and says.any():
            s.complaint(step, int(np.flatnonzero(says)[0]), out, seen)
        if not s.alive.any():
            raise Stop(step)

    def show_macs(s, v, step):
        """Only a party that has stopped shows the subkeys of this step toward itself."""
        if s.stopped[v] or "stopped" in s.drop:
            return [s.com.keys.sub(s.who[v], s.who[j], s.mac_label(step, j, v)) if j != v else b"" for j in range(s.M)]
        return None

    def complaint(s, step, v, out, seen):
        s.stopped[v] = True
        keys = s.lie(("shows macs", step), v, s.show_macs(v, step), s)
        if keys is None:
            raise Event("late", [s.who[v]], "no subkeys in a complaint")
        for j in range(s.M):
            if j != v and (s.mac(step, j, v, keys[j], seen(j, v), s.g[v]) != out[j, v]).any():
                s.settle(j, v, s.mac_label(step, j, v), {s.who[v]: keys[j]})
                raise Event("named", [s.who[j]], "a false MAC")
        raise Event("named", [s.who[v]], "a false complaint")

    def settle(s, a, b, label, opened):
        s.com.keys.settle(s.who[a], s.who[b], label, opened, lambda step, who, v: s.lie((step, label, s.who[a] + s.who[b] - who), s.who.index(who), v, s))

    def listed(s, r, x, deg, name):
        g = s.G(r)
        flat = s.tx((name, r), x.reshape(-1, s.M, x.shape[-1]), 1) % g.R.mod
        s.round(name)
        if s.honest and not g.fits(flat, deg):
            raise Fail("the points of %s do not fit" % name)
        base = s.do(name, flat.copy(), r)[:, :deg + 1]
        seen = mm(base.reshape(len(flat), -1), g.through(0, tuple(range(deg + 1))), g.R.mod).reshape(flat.shape)
        s.alive &= (seen == x.reshape(flat.shape)).all((0, 2))
        return flat, seen

    # ---- places
    def shape(s, r, x, kind):
        """Rows of the domains 'low' (coordinates 4 to 7 are zero) and 'equal4' (and all slots are equal)."""
        U = [(i, c) for i in range(s.k) for c in range(8) if c > 3 or i and kind == "equal4"]
        T = np.zeros((len(U), s.k, 8), np.int64)
        for n, (i, c) in enumerate(U):
            T[n, i, c] = 1
            T[n, 0, c] -= c < 4
        for one in x:
            s.row(r, "domain " + kind, [(one, None, T % MOD)])

    def kept(s, r, terms, mask, name, low=False):
        g, (d, c) = s.G(r), mask
        msg = s.tx(("kept", name), (s.form(r, terms) - d[-1]) % g.R.mod)
        e = s.do(("sum", name), g.values((msg + c[-1]) % g.R.mod))
        z = s.hand(r, d[:1], c[:1], e[None] @ (g.low if low else g.inn) % g.R.mod, name)
        s.shape(r, z, "low") if low else s.domain(r, z)
        s.row(r, "row", [(x, y, s.pick(r, None, cf)) for cf, x, y in terms] + [(z[0], None, -g.low.reshape(g.V, s.k, 8) % g.R.mod if low else s.pick(r, None, -1))])
        return z[0]

    def read(s, W, x, U): return np.einsum("sji,vsi->jv", R.mul(W, x[None]), U) % MOD

    def values(s, terms, mask, own, put, name, W, single):
        """A kept place by values over R. own reads the values of the mask, and put writes the reply into slots."""
        d, c = mask
        on = W.any((0, 2))
        pad = np.zeros((s.M, len(own)), np.int64)
        for j in np.flatnonzero(on):
            for l in np.flatnonzero(on):
                pad[j] += (l != j) * (1 if j < l else -1) * R.rnd((len(own),), s.key(j, l, "x" if "pads in x" in s.drop else None), "pad", name, s.g[j])
        msg = s.tx(("values", name), (sum(s.read(W, x if y is None else R.mul(x, y), U) for x, y, U in terms) - s.read(W, d[0], own) + pad) % MOD)
        s.log["values", name] = W, terms, own, mask, list(s.g)
        e = s.do(("sum", name), (msg.sum(0) + s.read(W, c[0], own).sum(0)) % MOD)
        z = s.hand("R", d, c, e[None] @ put % MOD, name, single)
        s.row("R", "row", terms + [(z[0], None, -own % MOD)])
        return z[0]

    def lifted(s, terms, rho, cover, square, name):
        gR, gE = s.G("R"), s.G("E")
        sq = s.tx(("square", name), (R.mul(rho, rho) + rho - square[0]) % MOD)
        bits = s.tx(("bits", name), (s.form("E", terms) + cover[0]) & 1)
        theta, e = gR.values((sq + square[1]) % MOD), gE.values((bits + cover[1]) & 1)
        if (theta & 1).any() and s.honest:
            raise Fail("a square has no root")
        root = e.copy()
        for i in range(1, 17):
            root += ((root * root + root - theta) >> i & 1) << i
        zero, U = np.zeros((1, s.M, 8), np.int64), lambda c: s.pick("R", None, c)
        r1, io = (s.hand("R", zero, zero, v[None] @ gR.inn % MOD, (t, name))[0] for v, t in ((root, "root "), (np.array([pow(int(-1 - 2 * x), -1, MOD) for x in root]), "iota ")))
        s.domain("R", [r1, io])
        s.row("E", "row", [(x, y, s.pick("E", None, c)) for c, x, y in terms] + [((rho + r1) & 1, None, s.pick("E"))])
        s.row("R", "row of the root", [(r1, r1, U(1)), (r1, None, U(1)), (rho, rho, U(-1)), (rho, None, U(-1))])
        s.row("R", "row of iota", [(io, None, U(1)), (io, r1, U(2))], 1)
        return io, (rho - r1) % MOD

    # ---- the program
    def deal_x(s):
        s.part, n, gE, gR = "x", s.A * s.nw, s.G("E"), s.G("R")
        s.b = s.source("E", "wire", 3 * n, "b").reshape(3, n, s.M, 8)
        s.gate, s.rho = s.draw("E", "gate", n, "gate", [(mm(gE.out, gE.inn, 2), False)]), [s.lifts(n, ("rho", i)) for i in (0, 1)]
        s.sq, s.keep = s.draw("R", "cover", 2 * n, "square"), s.draw("R", "keep", n, "keep", [(mm(gR.out, gR.low, MOD), False)])
        s.r = s.source("R", "whole", s.A * s.nr, "r").reshape(s.A, s.nr, s.M, 8)
        s.beta2, s.mu2 = s.source("R", "equal", 24, "beta 2"), s.source("R", "single whole", 3, "mu 2")
        s.mu = s.bundles(2 * s.A, "mu").reshape(s.A, 2, s.M, 1)

    def bundles(s, n, name):
        d, c = s.draw("F", "whole", n, name)
        return s.hand("F", d[:, 0], c[:, 0], np.zeros((n, 2), np.int64), name, tested=False)

    def deal_a(s):
        s.part, n = "a", s.A * s.nw
        s.a, s.load, s.umask = s.source("R", "single whole", 2, "a"), s.draw("R", "equal4", 4, "load"), s.draw("R", "single whole", 2 * s.A, "u")
        s.part = "x" if "check in x" in s.drop else "a"
        s.bmu = s.bundles(2, "b mu")
        cut = lambda x: next([a, b, c] for a, b, c in ((2, 2, 2), (3, 3, 2), (4, 4, 3), (4, 4, 4), (5, 5, 4), (5, 5, 5), (6, 6, 5), (6, 6, 6)) if a * b * c >= x)
        s.supplies("ER", dict(E=cut(2 * n + 3), R=cut(16 * n + 3)))

    def fixes(s, j): return [H("fix", s.rid, a, j, s.eta[j][a], *[s.term(j, l, a) for l in range(s.M) if l != j]) for a in range(s.A)]

    def places_x(s, at):
        n, one = s.A * s.nw, lambda x, i: (x[0][i], x[1][i])
        if at == 2:
            s.c = [s.kept("E", [(1, s.b[0][i], s.b[1][i])], one(s.gate, i), ("gate", i)) for i in range(n)]
        if at == 3:
            form = lambda i, t: [(1, s.c[i], None), (1, s.b[2][i], None)] if t == 0 else [(1, s.c[i], s.b[2][i]), (1, s.b[0][i], None)]
            s.up = [[s.lifted(form(i, t), s.rho[t][0][i], (s.rho[t][1][i], s.rho[t][2][i]), (s.sq[0][t * n + i, 0], s.sq[1][t * n + i, 0]), ("lift", t, i)) for t in (0, 1)] for i in range(n)]
        if at == 4:
            s.x = np.array([s.kept("R", [(1,) + s.up[i][0], (MOD - 2,) + s.up[i][1]], one(s.keep, i), ("x", i), True) for i in range(n)]).reshape(s.A, s.nw, s.M, 8)

    def unit(s, n, at):
        """U[v, slot, coordinate] = 1 at at(v)."""
        U = np.zeros((n, s.k, 8), np.int64)
        for v in range(n):
            if at(v):
                U[(v,) + at(v)] = 1
        return U

    def masks(s, t, h, sign):      # the terms that read r of attempt t, for the values 8h to 8h + 7
        return [(s.r[t][h // s.k], None, sign * s.unit(8, lambda v: (h % s.k, v)) % MOD)]

    def loads(s):
        s.part, g = "a", s.G("R")
        s.A4 = []
        for m in range(4):      # coordinate c holds a_(4m + 3 - c)
            U = s.unit(4, lambda c: (0, (4 * m + 3 - c) % 8))
            s.A4.append(s.values([(s.a[m // 2], None, U)], (s.load[0][m], s.load[1][m]), s.unit(4, lambda c: (0, c)), np.tile(eye(8)[:4], s.k), ("load", m), g.panel(g.d + 1, m), False))
        s.shape("R", s.A4, "equal4")

    def products(s):
        s.part, g, s.u = "a", s.G("R"), np.zeros((s.A, 2, s.M, 8), np.int64)
        for t in range(s.A):
            for h in (0, 1):
                terms = s.masks(t, h, 1)
                for wi in range(s.nw):
                    for m in range(4):
                        U = np.zeros((8, s.k, 8), np.int64)
                        for sl in range(min(s.k, 4 - wi * s.k)):
                            for c in range(7):
                                i = 4 * (wi * s.k + sl - m) + c - 3
                                if i % D // 8 == h:
                                    U[i % 8, sl, c] = 1 if i >= 0 else MOD - 1
                        terms += [(s.x[t][wi], s.A4[m], U)] * bool(U.any())
                s.u[t, h] = s.values(terms, (s.umask[0][2 * t + h], s.umask[1][2 * t + h]), s.unit(8, lambda v: (0, v)), eye(8), ("u", t, h), g.L, True)

    def program(s, both=True):
        own = [s.com.keys.k[j][j] for j in s.who]
        s.eta = [[H(k, "noise", s.rid, a) for a in range(s.A)] for k in own]
        if not s.old:
            s.store = [{p: [s.key(j, l, p) for l in range(s.M)] for p in "ax"} for j in range(s.M)]
        s.macs("join", lambda j, v: b"", lambda j, v: b"")
        s.deal_x()
        if both:
            s.deal_a()
        if not s.old:
            s.fixed = s.tx("fixes", np.array([np.frombuffer(H(*s.fixes(j)), np.uint8) for j in range(s.M)]))
        s.round("Deal")
        s.reply("round 1", b"")
        s.places_x(2)
        if both:
            s.loads()
        s.round("round 2")
        s.echo("first echo")
        for at in (3, 4):
            s.places_x(at)
            s.round("round %d" % at)
        if both:
            s.products()
        s.round("round 5")

    def notes(s, name):
        if s.old:
            return s.reply(name, s.old[0].log["notes"])
        s.s2 = [H(s.com.keys.k[j][j], "lock", s.rid, "fresh") for j in s.who]
        s.s1 = [H("lock", s.rid, j, 2, x) for j, x in enumerate(s.s2)]
        sent = s.tx("notes", np.array([np.frombuffer(H("lock", s.rid, j, 1, x), np.uint8) for j, x in enumerate(s.s1)]))
        s.log["notes"] = sent.tobytes() + H("coordinator", s.seed)
        s.note, s.gn = s.reply(name, s.log["notes"]), list(s.g)
        if "own note" not in s.drop:      # a party stops unless the reply holds M + 1 notes, with its own in its place
            s.alive &= np.array([j in s.cheats or len(x) == 32 * (s.M + 1) and x[32 * j:32 * j + 32] == H("lock", s.rid, j, 1, s.s1[j]) for j, x in enumerate(s.note)])

    def commit(s, j, a, x, mu, eta, term):
        """A small model of Commit: centres plus noise from the private seed, and weighted points of mu, under pads from the subkeys under 'term'."""
        g, gF = s.G("R"), s.G("F")
        pad = lambda ring, n: sum((1 if j < l else -1) * ring.rnd((n,), term[l], "commit", ring.name, s.gn[j], a) for l in range(s.M) if l != j)
        y = np.concatenate([R.mul(g.L[:, j], w[None])[:, :4].ravel() for w in x])
        return np.r_[(y + R.rnd((len(y),), "seed", eta, s.gn[j], a, j) % 7 - 3 + pad(R, len(y))) % MOD, ((gF.L[:, j, 0][:, None] * mu[:, 0][None]).ravel() + pad(RINGS["F"], 4)) % Q]

    def roots(s):
        if s.old:
            return
        s.salt = [[H(s.eta[j][a], "salt") for a in range(s.A)] for j in range(s.M)]
        s.made = [s.tx(("forms commit", a), np.array([s.commit(j, a, s.x[a][:, j], s.mu[a][:, j], s.eta[j][a], [s.term(j, l, a) if l != j else b"" for l in range(s.M)]) for j in range(s.M)])) for a in range(s.A)]
        s.leaf = [[H("leaf", s.rid, a, j, s.salt[j][a], s.made[a][j]) for a in range(s.A)] for j in range(s.M)]
        s.root = s.tx("roots", np.array([np.frombuffer(H(*x), np.uint8) for x in s.leaf]))

    def check(s):
        """The check of the engine, with each message through tx, the list on mu, the roots and K."""
        st, s.part = {}, "a"
        s.notes("notes")
        for r, kit in s.kit.items():      # rows to entries
            g, R = s.G(r), RINGS[r]
            subs = [(i, x, y, U) for i, (terms, _) in enumerate(s.rows[r]) for x, y, U in terms]
            ids = np.cumsum([y is not None for _, _, y, _ in subs]) * [y is not None for _, _, y, _ in subs]      # entry 0 holds all linear terms
            n, size = ids.max() + 3, int(np.prod(kit["b"]))
            assert n <= size, (r, n)
            X, Y = (np.zeros((size, s.M, R.w, R.e, R.w), np.int64) for _ in range(2))
            Z, groups, theta, alpha = np.zeros((s.M, R.e, R.w), np.int64), {}, {}, {}
            for t, (i, x, y, U) in enumerate(subs):
                groups.setdefault(U.tobytes(), []).append(t)
                Y[ids[t]] = R.right(np.tile(R.one, (s.M, 1)) if y is None else y)
            for J in s.classes():
                a, a2 = s.coin(r, (len(s.rows[r]),), "rows", J[0]), s.coin(r, (s.k * R.w,), "values", J[0])
                s.log["row weights", r] = a, a2
                for key, ts in groups.items():
                    U = subs[ts[0]][3]
                    th = np.einsum("vsr,vel->srel", U @ R.dual % R.mod, a2[:len(U)]) % R.mod
                    bar = R.sw(g.L[:, J], th[:, None]).sum(0) % R.mod
                    part = R.lm(a[[subs[t][0] for t in ts]][:, None, None], R.sw(np.array([subs[t][1][J] for t in ts]), bar[None]))
                    np.add.at(X, (ids[ts][:, None], J[None]), part)
                    theta.update({(j, key): th for j in J})
                const = sum(R.lm(a[i], np.einsum("v,vel->el", c, a2[:len(c)]) % R.mod) for i, (_, c) in enumerate(s.rows[r]) if c.any())
                Z[J] = -R.sl(g.L[0, J], const + Z[J]) % R.mod
                alpha.update({j: a for j in J})
            X[n - 2], Y[n - 1] = R.sw(g.L.sum(0) % R.mod, kit["x0"]), kit["y0"]
            c = np.tile(R.up(R.one), (s.M, size, 1, 1))
            st[r] = dict(X=X % R.mod, Y=Y, Z=Z, c=c, subs=subs, ids=ids, groups=groups, theta=theta, alpha=alpha, n=n, at=np.arange(size))
        for lv in range(max(len(k["b"]) for k in s.kit.values())):      # levels
            sums, keep = {}, {}
            for r, kit in s.kit.items():
                if lv < len(kit["b"]):
                    g, R, a, b = s.G(r), RINGS[r], st[r], kit["b"][lv]
                    nodes = np.array([R.at(m) for m in range(2 * b - 1)])
                    lag = R.mat(R.lagrange(nodes[:b], nodes[1:]))
                    ext = lambda V: np.einsum("tn...i,mtij->mn...j", V.reshape((b, -1) + V.shape[1:]), lag) % R.mod
                    keep[r] = np.array([R.sl(g.L[m % s.k], kit["masks"][lv][m // s.k]) for m in range(2 * b - 2)])
                    term = (R.txy(ext(a["X"]), ext(a["Y"])).sum(1) - keep[r] + s.pads(r, (2 * b - 2, R.e, R.w), ("level", lv)).transpose(1, 0, 2, 3)) % R.mod
                    sums[r] = s.tx(("level", r, lv), term, 1).sum(1) % R.mod
            s.round("level %d" % lv)
            given = [sums] * s.M
            s.g = [H("chain", g, lv, *x.values(), size=64) for g, x in zip(s.g, given)]
            for r in sums:
                g, R, a, b = s.G(r), RINGS[r], st[r], s.kit[r]["b"][lv]
                nodes = np.array([R.at(m) for m in range(2 * b - 1)])
                X, Y = (np.zeros((len(a["X"]) // b,) + a["X"].shape[1:], np.int64) for _ in range(2))
                for J in s.classes():
                    z = s.coin(r, (), ("fold", lv), J[0])
                    def at(n):
                        out = []
                        for t in range(n):
                            top, low = R.up(R.one), R.one
                            for m in range(n):
                                if m != t:
                                    top, low = R.lm(top, (z - R.up(nodes[m])) % R.mod), R.mul(low, (nodes[t] - nodes[m]) % R.mod)
                            out.append(R.sl(R.inv(low), top))
                        return np.array(out)
                    small, wide = at(b), at(2 * b - 1)
                    for new, old in ((X, a["X"]), (Y, a["Y"])):
                        new[:, J] = R.lm(small[:, None, None, None], old[:, J].reshape((b, -1, len(J)) + old.shape[2:])).sum(0) % R.mod
                    kept = (keep[r][:, J] + R.sl(g.L[0, J][None], given[J[0]][r][:, None])) % R.mod
                    kept = np.r_[[(a["Z"][J] - kept[:b - 1].sum(0)) % R.mod], kept]
                    a["Z"][J] = R.lm(wide[:, None], kept).sum(0) % R.mod
                    a["c"][J] = R.lm(a["c"][J], small[a["at"] // len(X)][None])
                a.update(X=X, Y=Y, at=a["at"] % len(X))
        coins = list(s.g)
        s.echo("last echo")
        lists, shown = {}, {}
        for r, kit in s.kit.items():      # the test of form, and Open
            g, R = s.G(r), RINGS[r]
            xs, raised = [x for x, _ in s.tested[r]], R.mat(g.p)
            for x, single in s.tested[r]:
                for _ in range((s.k - 1) * single):
                    x = np.einsum("nji,jit->njt", x, raised) % R.mod
                xs += [x] * single
            xs, y = np.concatenate(xs), kit["blind"].copy()
            s.log["tested", r], s.log["state", r] = xs, st[r]
            for J in s.classes():
                a = s.log["form weights", r, J[0]] = R.rnd((len(xs), R.e, R.w), "coin", "form", r, coins[J[0]])
                y[:, J] = (y[:, J] + R.sl(xs[:, J], a[:, None]).sum(0).transpose(1, 0, 2)) % R.mod
            msg = s.tx(("open", r), (st[r]["Y"][0].transpose(2, 3, 0, 1).reshape(-1, s.M, R.w) - kit["cover"][0]) % R.mod, 1)
            lists[r] = s.listed(r, y, g.d, "form")
            shown[r] = s.do("open", g.slots((msg + kit["cover"][1]) % R.mod).reshape(R.e, R.w, s.k, R.w).transpose(2, 3, 0, 1), r, st[r])
        F = RINGS["F"]
        y = s.tx("list on mu", (s.bmu + np.einsum("it,tjw->ijw", F.rnd((2, 2 * s.A), "coin", "mu", coins[0]), s.mu.reshape(-1, s.M, 1))) % Q, 1)
        s.round("form")
        if s.honest and not s.G("F").fits(y % Q, s.G("F").d):
            raise Fail("the list on mu does not fit")
        s.macs("macs of form", lambda j, v: H(*[x[0][:, j] for x in lists.values()]), lambda j, v: H(*[x[1][:, j] for x in lists.values()]))
        s.log["open"] = shown
        s.reply("shown", H(*shown.values(), *[x[1] for x in lists.values()]))
        e = {}
        for r, kit in s.kit.items():      # the blinded error
            g, R, a = s.G(r), RINGS[r], st[r]
            W = (R.lm(a["c"][:, a["n"] - 2][:, None], R.wm(R.sw(g.L, shown[r][:, None]).sum(0) % R.mod, kit["x0"])) - R.lm(a["Z"][:, None], R.eps)) % R.mod
            for key, ts in a["groups"].items():
                for J in s.classes():
                    bar = R.sw(g.L[:, J], R.wm(shown[r], a["theta"][J[0], key])[:, None]).sum(0) % R.mod
                    wt = R.lm(a["alpha"][J[0]][[a["subs"][t][0] for t in ts]], a["c"][J[0]][a["ids"][ts]])
                    W[J] += R.wm(np.einsum("tjr,tel->jrel", np.array([a["subs"][t][1][J] for t in ts]), wt) % R.mod, bar)
            term = R.txy(kit["beta"], W % R.mod) - R.sl(g.L[0], kit["mu"].transpose(1, 0, 2)) + s.pads(r, (R.e, R.w), "blind")
            e[r] = s.tx(("blind", r), term % R.mod).sum(0) % R.mod
        s.round("Blind")
        s.roots()
        s.log["K"] = s.old[0].log["K"] if s.old else [int(R.rnd((1,), "K", s.seed)[0]) % s.A]
        s.K = s.do("K", [s.log["K"]] * s.M)
        s.g = [H("chain", g, *e.values(), K * ("K" not in s.drop), size=64) for g, K in zip(s.g, s.K)]
        s.last({r: k["mu"] for r, k in s.kit.items()}, e, "last")

    def last(s, mu, e, name):
        lists = {r: s.listed(r, x, s.f, name) for r, x in mu.items()}
        bad = any(((s.G(r).slots(x[1])[:, :8] + e[r]) % RINGS[r].mod).any() for r, x in lists.items())
        if bad and s.honest:
            raise Fail("the last sum is not zero")
        s.macs("macs of " + name, lambda j, v: H(*[x[0][:, j] for x in lists.values()]), lambda j, v: H(*[x[1][:, j] for x in lists.values()]))
        if bad:
            s.alive[:] = False
            raise Stop("error")

    # ---- locks, audit and opening
    def lock(s, i):
        """Each party that has passed locks. Gives for each party whether it is set (i = 1) or ready (i = 2)."""
        who = [j for j in range(s.M) if s.alive[j] and (not s.dead[j] or "dead" in s.drop)]
        for j in who:
            s.locked[j] = i
            if "open " + "ax"[i - 1] not in s.drop:
                s.store[j].pop("ax"[i - 1], None)
        sent = s.tx(("lock", i), np.array([np.frombuffer((s.s1, s.s2)[i - 1][j] if j in who else bytes(32), np.uint8) for j in range(s.M)]))
        opens = lambda x, notes: [H("lock", s.rid, j, i, x[j].tobytes()) == notes[32 * j:32 * j + 32] for j in range(s.M)]
        s.held = opens(sent, s.log["notes"] if i == 1 else s.rec["lock", 1].tobytes())      # the coordinator tests against what it has received
        if s.honest and not all(s.held):
            raise Event("named", [s.who[j] for j in range(s.M) if not s.held[j]], "a string that misses its hash")
        given = s.do("strings %d" % i, sent)      # a party tests what it is given against the notes of its own view, or the first strings
        holds = [all(opens(given, s.note[j] if i == 1 else s.first)) for j in range(s.M)]
        s.first = given.tobytes()
        return [s.locked[j] >= i and (holds[j] or "all locks" in s.drop) for j in range(s.M)]      # set, or ready

    def audit(s):
        g, gF = s.G("R"), s.G("F")
        for a in s.K[0]:
            x, mu = s.tx(("audit x", a), s.x[a], 1) % MOD, s.tx(("audit mu", a), s.mu[a], 1) % Q
            s.round("audit")
            if s.old:
                continue
            keys = s.tx(("audit keys", a), np.array([[np.frombuffer(s.term(j, l, a) if l != j else s.eta[j][a], np.uint8) for l in range(s.M)] for j in range(s.M)]))
            if not (g.fits(x, g.d) and gF.fits(mu, gF.d)):
                raise Fail("the points of the audit do not fit")
            for j, l in combinations(range(s.M), 2):
                if (keys[j, l] != keys[l, j]).any():
                    s.settle(j, l, ("term", s.com.kid, s.rid, a), {s.who[j]: keys[j, l].tobytes(), s.who[l]: keys[l, j].tobytes()})
            for j in range(s.M):
                k, fix, leaf = [y.tobytes() for y in keys[j]], s.fixes(j), list(s.leaf[j])      # the other values stand for paths
                fix[a] = H("fix", s.rid, a, j, k[j], *[k[l] for l in range(s.M) if l != j])
                leaf[a] = H("leaf", s.rid, a, j, s.salt[j][a], s.commit(j, a, x[:, j], mu[:, j], k[j], k))
                if H(*fix) != s.fixed[j].tobytes() or H(*leaf) != s.root[j].tobytes():
                    raise Event("named", [s.who[j]], "the audit misses its root")

    def open(s, j, part):
        """A party shows subkeys from its memory of the batch only, where a lock erases them. The batch is then dead for it."""
        anew = "memory" in s.drop and not s.locked[j]
        if part not in s.store[j] and not anew:
            return None
        s.dead[j] = True
        return s.store[j].get(part) or [s.key(j, l, part) for l in range(s.M)]

    def restart(s, j): s.store[j], s.locked[j], s.alive[j] = {}, 0, False

    def replay(s, parts, points=None):
        keys = []
        for j in range(s.M):
            keys.append({p: s.lie(("opens", p), j, s.open(j, p), s) for p in parts})
            if None in keys[j].values():
                raise Event("late", [s.who[j]], "no keys")
        for j, l in combinations(range(s.M), 2):
            for p in parts:
                if keys[j][p][l] != keys[l][p][j]:
                    s.settle(j, l, s.label(p), {s.who[j]: keys[j][p][l], s.who[l]: keys[l][p][j]})
        t = Robust(s.com, s.who, s.seed, s.A, s.k, replay=(s, keys))
        try:
            t.quiet = "from Deal" in s.drop and "a" not in parts
            t.program("a" in parts)
            t.quiet, t.off = False, []
            if "a" in parts:
                t.check()
            else:
                t.K, t.g, t.diff = s.K, list(s.log["after check"]), points
                t.audit()
                t.run()
        except (KeyError, Stop):
            t.round("the end of the record")
        raise Event("named", [], "nobody differs")

    # ---- the run for u
    def run(s, set_=None):
        g, f = s.G("R"), s.f
        s.part = "x"
        if not s.old:
            s.diff = (s.key_pts - s.a) % MOD
            ask = s.do("ask", g.panel(f + 1, s.seed % s.M)[0])
            if any((ask[j].any() or "whole run" not in s.drop) and not set_[j] for j in range(s.M) if j not in s.cheats):      # no round leaves a party that is not set
                raise Stop("not set")
            s.log["asked"] = ask.any(1)
            sent = s.tx("points of e", s.diff * ask.any(1)[None, :, None], 1)
            s.log["e"] = s.do("sum e", coords(R.mul(ask[None], sent).sum(1) % MOD))
        s.e = s.reply("e", (s.old[0] if s.old else s).log["e"])
        W, live, rows, out = g.panel(g.d + 1, 1), [[t for t in range(s.A) if t not in K] for K in s.K], [], []
        on, early = W.any((0, 2)), list(s.g)
        for i in range(len(live[0])):
            for h in (0, 1):
                def terms(j, i=i, h=h):
                    t = live[j][i]
                    C = np.c_[cross(s.e[j])[8 * h:8 * h + 8], np.zeros((8, 4 * s.nw * s.k - D), np.int64)].reshape(8, s.nw, s.k, 4)
                    return [(s.x[t][n], None, np.concatenate([C[:, n], 0 * C[:, n]], 2)) for n in range(s.nw)] + s.masks(t, h, -1)
                msg = np.zeros((s.M, 8), np.int64)
                for J in s.classes():
                    msg[J] = sum(s.read(W, x, U) for x, _, U in terms(J[0]))[J]
                for j in np.flatnonzero(on):
                    msg[j] += sum((1 if j < l else -1) * R.rnd((8,), s.key(j, l), "pad", "e_u", i, h, s.g[j]) for l in np.flatnonzero(on) if l != j)
                out.append(s.tx(("e_u", i, h), msg % MOD).sum(0) % MOD)
                rows.append(terms)
        s.round("run, round 2")
        s.eu = s.reply("e_u", s.do("sum e_u", np.array(out), early[0]))
        wide = s.beta2.reshape(3, 8, s.M, 8).transpose(2, 3, 0, 1)
        Wt = np.zeros((s.M, 8, 3, 8), np.int64)
        for J in s.classes():
            j, coin = J[0], lambda n, name: R.rnd((n, 3, 8), "coin", name, (early if "weights" in s.drop else s.g)[J[0]])
            all_ = [(x(j), -s.eu[j][i]) for i, x in enumerate(rows)] * ("row e_u" not in s.drop)
            all_ += [([(s.diff[h], None, s.unit(8, lambda v: (0, v)))], -s.e[j][8 * h:8 * h + 8]) for h in (0, 1)] * ("row e" not in s.drop)
            a, a2 = s.log["weights 2"] = coin(len(all_), "rows 2"), coin(8, "values 2")
            for i, (terms, const) in enumerate(all_):
                for x, _, U in terms:
                    bar = R.sw(g.L[:, J], (np.einsum("vsr,vel->srel", U @ R.dual % MOD, a2) % MOD)[:, None]).sum(0) % MOD
                    Wt[J] += R.lm(a[i], R.sw(x[J], bar))
                Wt[J] += R.lm(R.sl(g.L[0, J], R.lm(a[i], np.einsum("v,vel->el", const % MOD, a2) % MOD) + 0 * Wt[J, 0])[:, None], R.eps)
        beta = R.right(np.tile(R.one, (s.M, 1))) if "blind 2" in s.drop else wide
        term = R.txy(beta, Wt % MOD) - R.sl(g.L[0], s.mu2.transpose(1, 0, 2)) + s.pads("R", (3, 8), "blind 2")
        e = s.do("blind 2", s.tx("blind 2", term % MOD).sum(0) % MOD, s)
        s.round("run, round 3")
        s.reply("e 2", e)
        s.last(dict(R=s.mu2), dict(R=e), "last 2")
        s.out = {t: (s.u[t] + s.eu[0][2 * i:2 * i + 2, None, :]) % MOD for i, t in enumerate(live[0])} if not s.old else None

    def commits(s, ready):
        for a in s.out:
            sent = s.tx(("commit", a), s.made[a] * np.array(ready)[:, None])
            off = [s.who[j] for j in range(s.M) if H("leaf", s.rid, a, j, s.salt[j][a], sent[j]) != s.leaf[j][a]]
            if off and s.honest:
                raise Event("named", off, "a Commit that does not open its leaf")

    def prepare(s, before=None):
        """The honest coordinator. Gives None when all are ready, and else the event."""
        try:
            try:
                s.program()
                s.check()
            except Fail:
                s.replay("ax")
            s.log["after check"] = list(s.g)
            set_ = s.lock(1)
            if before:
                before(s)
            try:
                s.audit()
            except Fail:
                s.replay("x")
            try:
                s.run(set_)
            except Fail:
                sent = s.tx("all points of e", s.diff, 1) % MOD
                true = s.G("R").decode(sent, s.f, s.com.N - s.f)
                first = s.rec["points of e"]
                asked = s.log["asked"] if "asked" not in s.drop else first.any((0, 2))
                off = (true != sent).any((0, 2)) | (asked & (true != first % MOD).any((0, 2)))
                if off.any():
                    raise Event("named", [s.who[j] for j in np.flatnonzero(off)], "a false point of s - a")
                s.replay("x", true)
            s.commits(s.lock(2))
        except Event as x:
            return x

    def value(s, x, deg, start=0):
        """The slots of wires [n, M, w], from one panel."""
        return R.mul(s.G("R").panel(deg + 1, start)[None], x[:, None]).sum(2) % MOD

    def nonce(s, t): return s.value(s.x[t], s.G("R").d)[:, :, :4].ravel()[:D]
    def true(s): return all((coords(s.value(u, s.f, at)[:, 0]) == star(s.nonce(t), s.com.s)).all() for t, u in s.out.items() for at in (0, s.M - s.f - 1))
