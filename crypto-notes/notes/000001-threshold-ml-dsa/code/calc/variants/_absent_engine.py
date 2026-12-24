"""The engine of _large_engine.py on a set L of N holders, with slots chosen for the batch (proofs/tables-large-absent.md, section 1 and 2).

One batch draws bits, lifts them, loads a lasting key of eight coefficients from a single whole wire and keeps u = x s^* modulo X^8 + 1.
"""
from _large_engine import *

K0, n0 = 6, 8      # slots of the profile; degree of the small ring


class Place(Geo):
    def __init__(s, R, L, f, k):
        super().__init__(R, len(L), f, k)
        s.p = np.array([R.at(j + 1 if R.w == 1 else j + K0) for j in L])
        s.L = R.lagrange(s.p, s.a)
        s.read, s.memo = R.big(s.L), {}

    def shape(s, m): return np.kron(np.eye(s.k, dtype=np.int64), np.eye(m, s.R.w, dtype=np.int64))      # m coefficients in each slot

    def code(s, kind, aim=None):
        if kind.startswith("equal "):
            src, T = np.tile(np.eye(int(kind[6:]), s.R.w, dtype=np.int64), s.k), s.through(*s.free(False))
            return np.r_[mm(src, T[:src.shape[1]], s.R.mod), T[src.shape[1]:]]
        return super().code(kind, aim)

    def over(s, panel):
        if ("over", panel) not in s.memo:
            s.memo["over", panel] = s.R.lagrange(s.p[list(panel)], s.a)
        return s.memo["over", panel]


place = lru_cache(None)(lambda r, L, f, k: Place(RINGS[r], L, f, k))


class Sub(Batch):
    def __init__(s, L, f, k, seed, drop=(), move=None):
        super().__init__(len(L), f, k, seed, drop, move)
        s.who, s.g, s.wire, s.shown = L, [H("rid", seed, L, k, size=64)] * len(L), None, {}

    def G(s, r): return place(r, s.who, s.f, s.k)
    def key(s, a, b): return H("pair", s.who[min(a, b)], s.who[max(a, b)], s.seed if a == b else 0)      # lasting pair keys, and an own key for the batch

    def label(s, name): return name if "wire in a pad" in s.drop else (name, s.wire)      # a position under a label serves one message
    def pads(s, r, shape, name): return super().pads(r, shape, s.label(name))

    def listed(s, r, x, deg, name):
        if "bend " + name in s.move: x[...] = s.move["bend " + name](x, s.G(r), r)      # cheaters change their own points, and send their MACs on these
        return super().listed(r, x, deg, name)

    def off(s, x, m, equal, name):
        """Rows of the domain: coefficients from m on are zero, and with 'equal' the others agree in all slots."""
        U = []
        for t in range(s.k):
            for i in range(8):
                if i >= m or (equal and t):
                    u = np.zeros((s.k, 8), np.int64)
                    u[t, i] = 1
                    u[0, i] -= i < m
                    U.append(u % (1 << 17))
        s.row("R", name, [(x, None, np.array(U))])

    def sums(s, r, terms, name, size, mod):
        """The sum of the terms of the first 'size' parties, under pads among them."""
        g, panel = s.G(r), tuple(range(size))
        W, pad = g.over(panel), np.zeros((size, len(terms[0][2])), np.int64)
        for j in panel:
            for l in panel:
                pad[j] += (l != j) * (1 if j < l else -1) * g.R.rnd(pad.shape[1:], s.key(j, l), "pad", r, s.label(name), s.g[j])
        bare = sum(np.einsum("sji,vsi->jv", g.R.mul(W, (x if y is None else g.R.mul(x, y))[None, :size]), U) for x, y, U in terms)
        msg = bare + pad
        s.shown.setdefault(name, []).append((msg % mod, bare % mod, mod))
        return s.do("sum " + name, msg.sum(0) % mod)

    def keep(s, terms, mask, own, embed, name, size, single=False):
        """A kept place by values over R. own: where the mask holds each value; embed: values -> slots of the slice."""
        (d, c), mod = mask, 1 << 17
        g = s.G("R")
        back = np.einsum("sji,vsi->v", g.R.mul(g.over(tuple(range(size))), c[0][None, :size]), own)      # the coordinator adds the corrections
        e = (s.sums("R", terms + [(d[0], None, -own % mod)], name, size, mod) + back) % mod
        z = s.hand("R", d, c, e[None] @ embed % mod, name, single)[0]
        s.row("R", "row of " + name, terms + [(z, None, -own % mod)])
        return z

    def lift(s, terms, rho, m, name, public):
        """Both messages by values. Gives the wire of the bit, and the lifted value as two wires or two public vectors."""
        gR, gE, mod, size = s.G("R"), s.G("E"), 1 << 17, min(s.M, 2 * s.G("R").d + 1)
        form = [(x, y, s.pick("E")) for x, y in terms]
        e = s.sums("E", form + [(rho & 1, None, s.pick("E"))], "bits " + name, size, 2)
        theta = s.sums("R", [(rho, rho, s.pick("R")), (rho, None, s.pick("R"))], "square " + name, size, 1 << m)
        root, U = e.copy(), lambda c: s.pick("R", None, c << 17 - m)
        for i in range(1, m):
            root += ((root * root + root - theta) >> i & 1) << i
        iota = np.array([pow(int(-1 - 2 * x), -1, mod) for x in root])
        if public:
            s.reply("lift " + name, H(e, theta))
            if (theta & 1).any():
                raise Stop("odd square")
            s.row("E", "row of " + name, form + [(rho & 1, None, s.pick("E"))], e)
            s.row("R", "row of the square", [(rho, rho, U(1)), (rho, None, U(1))], -(theta << 17 - m) % mod)
            return (rho + mm(e[None] @ gE.inn & 1, gE.through(s.k, ()), 2).reshape(s.M, 8)) & 1, iota, root
        zero = np.zeros((1, s.M, 8), np.int64)
        r1, io = (s.hand("R", zero, zero, v[None] @ gR.inn % mod, t + name)[0] for v, t in ((s.do("root " + name, root), "root "), (iota, "iota ")))
        s.domain("R", [r1, io])
        s.row("E", "row of " + name, form + [((rho + r1) & 1, None, s.pick("E"))])
        s.row("R", "row of the root", [(r1, r1, U(1)), (r1, None, U(1)), (rho, rho, U(-1)), (rho, None, U(-1))])
        s.row("R", "row of iota", [(io, None, U(1)), (io, r1, U(2))], 1 << 17 - m)
        return (rho + r1) & 1, io, (rho - r1) % mod


def lasting(N, f, seed):
    """Eight coefficients, and the points of all N holders on one single whole wire."""
    R = RINGS["R"]
    key, g = R.rnd((8,), "key", seed) % 9 - 4, place("R", tuple(range(N)), f, 1)
    return key, g.poly(key[None] % R.mod, R.rnd((1, 8 * f), "key points", seed), True)[0]


def star(x, key): return np.array([sum((-1) ** (t + i >= n0) * x[(t + i) % n0] * key[i] for i in range(n0)) for t in range(n0)]) % (1 << 17)


STRIPPED = []      # for the last batch, the names under which two messages differ by their bare terms


def batch(N, f, L, k, seed, values=False, public=False, drop=(), move=None, carried=None, panel=None):
    """Gives the parties that pass, whether two panels read the true x and u, and the loaded wires. carried: wires of an earlier load, with their holders."""
    s, mod, wires, (key, points) = Sub(tuple(L), f, k, seed, drop, move), 1 << 17, -(-n0 // (4 * k)), lasting(N, f, 0)
    gE, gR, S, per = s.G("E"), s.G("R"), points[list(L)], 1 if public else 5
    blocks, one, full = -(-n0 // per), lambda x, i: (x[0][i], x[1][i]), min(s.M, 2 * gR.d + 1)
    coord = lambda pairs, n: np.array([[[sum(c for v, t, i, c in pairs if (v, t, i) == (a, b, e)) for e in range(8)] for b in range(k)] for a in range(n)]) % mod
    try:
        s.macs("join", lambda j, v: b"", lambda j, v: b"")
        r = s.source("E", "wire", 4 * wires, "r")
        gate = s.draw("E", "wire", wires, "mask") if values else s.draw("E", "gate", wires, "gate", [(mm(gE.out, gE.inn, 2), False)])
        rho = s.source("R", "wire", 2 * wires, "rho")
        masks, umask = s.draw("R", "equal %d" % per, blocks, "load"), s.draw("R", "single whole", 1, "mask u")
        keepx = None if public else s.draw("R", "poly", wires, "x", [(mm(gR.out, gR.shape(4), mod), False)])
        s.supplies("ER", dict(E=[3, 3], R=[7, 7] if public and wires > 1 else [5, 5] if public or wires > 1 else [4, 4]))
        s.reply("round 1", b"")
        K = []
        for b in range(blocks):      # block b holds the coefficients per b + per - 1 - i at theta^i
            n = [i for i in range(per) if per * b + per - 1 - i < n0]
            if carried:
                K.append(carried[1][b][[carried[0].index(j) for j in L]])
                continue
            U, own = coord([(i, 0, per * b + per - 1 - i, 1) for i in n], per), coord([(i, 0, i, 1) for i in range(per)], per)
            K.append(s.keep([(S, None, U)], one(masks, b), own, np.tile(np.eye(per, 8, dtype=np.int64), k), "load %d" % b, panel or gR.d + 1))
            s.off(K[-1], per, True, "domain of the load")
        s.echo("first echo", True)
        terms, X = [], []
        for i in range(wires):
            a, b, c, d = r[4 * i:4 * i + 4]
            s.wire = i
            g = s.by_values("E", [(a, b, s.pick("E")), (c, None, s.pick("E"))], one(gate, i), "g") if values else s.kept("E", [(1, a, b), (1, c, None)], one(gate, i), "g")
            l0, l1 = s.lift([(g, d), (a, None)], rho[2 * i], 17, "l0", public), s.lift([(g, None)], rho[2 * i + 1], 16, "l1", public)
            X.append((a, b, c, d, l0[0]))
            sign = lambda t: (t % n0, 1 - 2 * (t < 0))
            if public:      # x is not kept: u reads iota (rho - root) with public factors
                for b2 in range(n0):
                    for (_, io, root), w, p in ((l0, 1, rho[2 * i]), (l1, -2, rho[2 * i + 1])):
                        U, c0 = np.zeros((n0, k, 8), np.int64), np.zeros((n0, k, 8), np.int64)
                        for v in range(min(4 * k, n0 - 4 * k * i)):
                            t, sg = sign(4 * k * i + v - b2)
                            U[t, v // 4] += gR.R.OUT[:, v % 4] * (sg * w * io[v] % mod) % mod
                            c0[t, 0, 0] -= sg * w * io[v] * root[v] % mod
                        terms += [(p, K[b2], U % mod), (K[b2], None, c0 % mod)]
                continue
            dd, cc = one(keepx, i)
            form = [(1, l0[1], l0[2]), (-2, l1[1], l1[2])]
            e = s.do("sum x", gR.values((s.form("R", form) - dd[-1] + cc[-1]) % mod))
            x = s.hand("R", dd[:1], cc[:1], e[None] @ gR.shape(4) % mod, "x")[0]
            s.row("R", "row of x", [(p, y, s.pick("R", None, c)) for c, p, y in form] + [(x, None, coord([(v, v // 4, v % 4, -1) for v in range(4 * k)], 4 * k))])
            s.off(x, 4, False, "domain of x")
            X[-1] += (x,)
            for b2 in range(blocks):
                terms.append((x, K[b2], coord([(sign(4 * (k * i + t) - 5 * b2 - 4 + m)[0], t, m, sign(4 * (k * i + t) - 5 * b2 - 4 + m)[1]) for t in range(k) for m in range(8) if 4 * (k * i + t) < n0], n0)))
        s.wire = None
        STRIPPED[:] = [n for n, v in s.shown.items() for (m0, b0, p), (m1, b1, _) in zip(v, v[1:]) if ((m0 - m1 - b0 + b1) % p == 0).all() and ((b0 - b1) % p).any()]
        u = s.keep(terms, one(umask, 0), coord([(v, 0, v, 1) for v in range(8)], 8), np.eye(8, dtype=np.int64), "u", full, True)
        s.check()
    except Stop as why:
        return 0, str(why), None

    def read(g, w, deg):
        out = [g.slots(mm(w[list(who)].reshape(1, -1), g.through(0, who), g.R.mod).reshape(s.M, -1)) for who in (tuple(range(deg + 1)), tuple(range(s.M - deg - 1, s.M)))]
        return out[0] if (out[0] == out[1]).all() else out[0] * 0 - 1
    vx, true = [], True
    for y in X:
        a, b, c, d, bit = (read(gE, w, gE.d) @ gE.out & 1 for w in y[:5])
        g = a * b + c & 1
        vx += list((g * d + a & 1) - 2 * g)
        true &= (bit == g * d + a & 1).all() and (len(y) == 5 or (read(gR, y[5], gR.d).reshape(k, 8)[:, :4].ravel() == np.array(vx[-4 * k:]) % mod).all())
    true &= (read(gR, u, f)[:8] == star(vx[:n0], key)).all()
    return int(s.alive.sum()), "true" if true else "false", (list(L), K)
