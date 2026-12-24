"""The engine of proofs/seed-engine-large.md on real dealings from pair keys: codes, drafts, slices, places, the test of form and the check.

Arrays hold the points of all parties on one axis. 'drop' names rules that all leave out, and 'move' holds the moves of the coordinator.
"""
from functools import lru_cache

from _large_rings import *

RINGS = dict(E=Ring("E", 2), R=Ring("R", 1 << 17), F=Ring("F", Q))


class Stop(Exception):
    pass


class Geo:
    """Points, slots and linear maps of one ring for M parties."""

    def __init__(s, R, M, f, k):
        s.R, s.M, s.f, s.k, s.d, s.V = R, M, f, k, f + k - 1, k * R.l
        s.a = np.array([R.at(-i if R.w == 1 else i) for i in range(k)])
        s.p = np.array([R.at(j + 1 if R.w == 1 else j + k) for j in range(M)])
        s.L = R.lagrange(s.p, s.a)                                   # [slot, party]
        s.read, s.memo = R.big(s.L), {}
        s.inn, s.out = np.kron(np.eye(k, dtype=np.int64), R.IN), np.kron(np.eye(k, dtype=np.int64), R.OUT)

    def through(s, slots, who):
        """Values at these slots and parties -> points of all parties."""
        if (slots, who) not in s.memo:
            s.memo[slots, who] = s.R.big(s.R.lagrange(np.r_[s.a[:slots], s.p[list(who)]], s.p))
        return s.memo[slots, who]

    def slots(s, x): return mm(x.reshape(x.shape[:-2] + (-1,)), s.read, s.R.mod)                    # all M points -> k slots, flat
    def values(s, x): return s.slots(x) @ s.out % s.R.mod
    def free(s, single): return (1, tuple(range(s.f))) if single else (s.k, tuple(range(s.f)))

    def poly(s, slots, at, single=False, who=None):
        n, z = s.free(single)
        return mm(np.c_[slots, at], s.through(n, who or z), s.R.mod).reshape(-1, s.M, s.R.w)

    def fits(s, x, deg):
        return (mm(x[..., :deg + 1, :].reshape(-1, (deg + 1) * s.R.w), s.through(0, tuple(range(deg + 1))), s.R.mod).reshape(x.shape) == x).all()

    def code(s, kind, aim=None):
        """A generator matrix, with columns by part, party and coordinate. aim: slots of the cover -> slots of each wire."""
        w, k, M, f, I = s.R.w, s.k, s.M, s.f, lambda n: np.eye(n, dtype=np.int64)
        wire = lambda src, single=False: np.r_[mm(src, s.through(*s.free(single))[:src.shape[1]], s.R.mod), s.through(*s.free(single))[src.shape[1]:]]
        if kind in ("wire", "whole", "equal", "single", "single whole"):
            src = {"wire": s.inn, "whole": I(k * w), "equal": np.tile(s.R.one, k)[None], "single": s.R.IN, "single whole": I(w)}[kind]
            return wire(src, kind.startswith("single"))
        if kind in ("cover", "cover whole"):      # words whose slots lie in the kernel of out, or are zero
            rest = s.through(k, tuple(range(M - k)))
            ker = echelon(np.c_[s.out, I(k * w)], s.R.mod, range(s.V))[0][s.V:, s.V:]
            return np.r_[mm(ker, rest[:k * w], s.R.mod)[:(kind == "cover") * len(ker)], rest[k * w:]]
        G = np.zeros((M * w + len(aim) * f * w, (len(aim) + 1) * M * w), np.int64)      # a bundle: wires, then the cover
        G[:M * w, -M * w:] = I(M * w)
        for i, (A, single) in enumerate(aim):
            T = s.through(*s.free(single))
            G[:M * w, i * M * w:(i + 1) * M * w] = mm(mm(s.read, A, s.R.mod), T[:A.shape[1]], s.R.mod)
            G[M * w + i * f * w:M * w + (i + 1) * f * w, i * M * w:(i + 1) * M * w] = T[A.shape[1]:]
        return G

    def systematic(s, name, G, p):
        """For dealer p: the codeword as a function of the streams on an information set, taken among the receivers as far as it goes."""
        who, mod = np.arange(G.shape[1]) // s.R.w % s.M, s.R.mod
        if name not in s.memo:
            s.memo[name] = echelon(G, mod, range(G.shape[1] - 1, -1, -1))
        S, piv = s.memo[name][0].copy(), list(s.memo[name][1])
        for r in [r for r, c in enumerate(piv) if who[c] == p]:
            at = np.flatnonzero((S[r] & 1 if mod & 1 == 0 else S[r] != 0) * (who != p))
            if len(at):
                S[r] = S[r] * pow(int(S[r, at[0]]), -1, mod) % mod
                col, piv[r] = S[:, at[0]].copy(), at[0]
                col[r] = 0
                S = (S - np.outer(col, S[r])) % mod
        return S, piv, who

    def mix(s, weak=False):
        """[I | Cauchy] over the residue field, as a matrix of zeros and ones (of residues, for a prime)."""
        B, out = RINGS["E"] if s.R.w > 1 else s.R, s.M - s.f
        if ("mix", weak) not in s.memo:
            cell = lambda i, j: B.mat(B.inv((B.at(i) - B.at(out + j)) % B.mod)) * (not weak or i > 0)
            s.memo["mix", weak] = np.c_[np.eye(out * B.w, dtype=np.int64), np.block([[cell(i, j) for j in range(s.f)] for i in range(out)])]
        return s.memo["mix", weak]


@lru_cache(None)
def geo(ring, M, f, k): return Geo(RINGS[ring], M, f, k)


class Batch:
    def __init__(s, M, f, k, seed, drop=(), move=None):
        s.M, s.f, s.k, s.seed, s.drop, s.move = M, f, k, seed, drop, move or {}
        s.g, s.sent, s.got, s.log = [H("rid", seed, size=64)] * M, 0, 0, {}
        s.tested, s.rows, s.words, s.alive = {r: [] for r in RINGS}, {r: [] for r in RINGS}, [], np.ones(M, bool)

    def G(s, r): return geo(r, s.M, s.f, s.k)
    def key(s, a, b): return H(s.seed, "pair", min(a, b), max(a, b))
    def do(s, name, x, *more): return s.move[name](x, *more) if name in s.move else x

    def deal(s, r, name, G, p, n, label, shift=0):
        """n codewords from dealer p: drafts (streams, and its own true point) and corrections (the list, on its columns)."""
        g = s.G(r)
        S, piv, who = g.systematic(name, G, p)
        st = np.zeros((n, G.shape[1]), np.int64)
        for j in range(s.M):
            st[:, who == j] = g.R.rnd((n, int((who == j).sum())), s.key(p, j), "deal", s.seed, p, r, label)
        st = s.do("stream", st, p, label, who)
        true = (mm(((st - shift) % g.R.mod)[:, piv], S, g.R.mod) + shift) % g.R.mod
        st[:, who == p] = true[:, who == p]
        s.log["dealt", label, p] = true
        s.sent += n * ((who != p).sum() - (who[piv] != p).sum()) * (g.R.mod - 1).bit_length() / s.M
        shape = (n, -1, s.M, g.R.w)
        return st.reshape(shape), s.do("list", (st - true) % g.R.mod, p, label).reshape(shape)

    def draw(s, r, kind, n, label, aim=None):
        g = s.G(r)
        G, X = g.code(kind, aim), g.mix("mix" in s.drop)
        rounds = -(-n // len(X))
        parts = [s.deal(r, kind, G, p, rounds * g.R.w, label) for p in range(s.M)]
        mixed = lambda i: np.concatenate([mm(X, np.concatenate([x[i][t * g.R.w:(t + 1) * g.R.w].reshape(g.R.w, -1) for x in parts]), g.R.mod) for t in range(rounds)])[:n]
        return tuple(mixed(i).reshape((n,) + parts[0][0].shape[1:]) for i in (0, 1))

    def hand(s, r, draft, corr, add, name, single=False, tested=True):
        """The coordinator merges corrections and a polynomial with the slots 'add' into one slice, which is zero at f parties."""
        g = s.G(r)
        add = np.zeros((len(draft), (1 if single else s.k) * g.R.w), np.int64) if add is None else add
        cut = (g.poly(add, corr[:, :s.f].reshape(len(draft), -1), single) - corr) % g.R.mod
        assert not cut[:, :s.f].any()
        s.got += cut[:, s.f:].size * (g.R.mod - 1).bit_length() / s.M
        moved = s.do(name, cut.copy())
        if "reach" not in s.drop:
            moved[:, :s.f] = 0      # these parties get no slice, so no move reaches them
        x = (draft + moved) % g.R.mod
        s.tested[r] += [(x, single)] * tested
        s.log[name] = x
        return x

    def source(s, r, kind, n, name, tested=True):
        d, c = s.draw(r, kind, n, name)
        x = s.hand(r, d[:, 0], c[:, 0], None, name, kind.startswith("single"), tested)
        if kind in ("wire", "equal", "single"):
            s.domain(r, x, kind == "single", kind == "equal", "domain of " + name)
        return x

    def lifts(s, n, name):
        """Drawn wires over R, and covers over E that are aimed at their parities. One matrix of zeros and ones mixes both."""
        gR, gE, X = s.G("R"), s.G("E"), s.G("E").mix()
        rho = [s.deal("R", "wire", gR.code("wire"), p, 8, name) for p in range(s.M)]
        aim = [gE.poly((gR.values((d - c)[:, 0] % gR.R.mod) & 1) @ gE.inn & 1, np.zeros((8, s.f * 8), np.int64)).reshape(8, -1) for d, c in rho]
        cov = [s.deal("E", "cover", gE.code("cover"), p, 8, name, aim[p]) for p in range(s.M)]
        mixed = lambda xs, i, mod: mm(X[:n], np.concatenate([x[i].reshape(8, -1) for x in xs]), mod).reshape(n, s.M, 8)
        x = s.hand("R", mixed(rho, 0, gR.R.mod), mixed(rho, 1, gR.R.mod), None, name)
        s.domain("R", x)
        return x, mixed(cov, 0, 2), mixed(cov, 1, 2)

    def own(s, r, p, values, name):
        g = s.G(r)
        d, c = (x[:, 0] for x in s.deal(r, "whole", g.code("whole"), p, len(values), name))
        add = (values @ g.inn - g.slots((d - c) % g.R.mod)) % g.R.mod
        s.sent += add.size * (g.R.mod - 1).bit_length() / s.M
        true = (d - c + g.poly(add, c[:, :s.f].reshape(len(values), -1))) % g.R.mod
        x = s.hand(r, d, c, add, name)
        if "reach" not in s.drop:
            x[:, p] = true[:, p]      # an owner forms its own slice
        s.words.append((p, true, x))
        s.domain(r, x)
        return x

    def mixed(s, r, E, name, top=None):
        """Rows of E on values that dealers own. Gives the wires and the dealers' values."""
        g = s.G(r)
        n = E.shape[1] // s.M
        vals = [g.R.rnd((n, g.V), s.seed, "own", p, name) % (top or g.R.mod) for p in range(s.M)]
        parts = [[x[:, 0] for x in s.deal(r, "whole", g.code("whole"), p, n, name)] for p in range(s.M)]
        adds = [(v @ g.inn - g.slots((d - c) % g.R.mod)) % g.R.mod for v, (d, c) in zip(vals, parts)]
        join = lambda xs: mm(E % g.R.mod, np.concatenate(xs).reshape(E.shape[1], -1), g.R.mod)
        d, c = (join([x[i] for x in parts]).reshape(-1, s.M, g.R.w) for i in (0, 1))
        x = s.hand(r, d, c, join(adds), name)
        s.domain(r, x)
        return x, np.concatenate(vals)

    def reply(s, name, value):
        """A public reply enters each digest. The coordinator may split it."""
        given = s.do(name, [value] * s.M)
        s.g = [H("chain", g, name, x, size=64) for g, x in zip(s.g, given)]
        return given

    def notes(s, name):
        """Each party stops unless the reply holds M notes, with its own note in its place."""
        true = H(s.seed, name, s.move.get("fresh", 0), size=32 * s.M) if name not in s.drop else b""
        given = s.reply(name, true)
        if name not in s.drop and "own note" not in s.drop:
            s.alive &= np.array([len(x) == len(true) and x[32 * j:32 * j + 32] == true[32 * j:32 * j + 32] for j, x in enumerate(given)])

    def macs(s, name, sent, seen):
        """Each party that goes on sends a MAC toward each other, and each tests one sum."""
        mac = lambda j, v, w, g: int.from_bytes(H(s.key(j, v), name, j, v, g, w), "little")
        ok = s.alive.copy()
        for v in range(s.M):
            a = b = 0
            for j in range(s.M):
                if j != v:
                    a ^= mac(j, v, sent(j, v), s.g[j]) if s.alive[j] else 0
                    b ^= mac(j, v, seen(j, v), s.g[v])
            ok[v] &= a == b or name in s.drop
        s.alive = ok
        if not ok.any():
            raise Stop(name)

    def echo(s, name, words=False):
        part = lambda i: lambda j, v: H(*[x[i][:, v] for x in s.words if x[0] == j and words and "words" not in s.drop])
        if not (words and "wait" in s.drop):
            return s.macs(name, part(1), part(2))
        before = s.alive.copy()      # with no wait, a party that is not given its sum goes on, and lacks this reply at the end
        try:
            s.macs(name, part(1), part(2))
        except Stop:
            pass
        s.log["given"], s.alive = s.alive, before

    def listed(s, r, x, deg, name):
        """Bare points [.., M, w]. The coordinator hands out deg + 1 of them, and each party computes the others."""
        g, flat = s.G(r), x.reshape(-1, s.M, x.shape[-1])
        s.log[name, r] = x
        base = s.do(name, flat.copy(), r)[:, :deg + 1]
        seen = mm(base.reshape(len(flat), -1), g.through(0, tuple(range(deg + 1))), g.R.mod).reshape(flat.shape)
        s.alive &= (seen == flat).all((0, 2)) | ("own point" in s.drop)
        return seen

    def pads(s, r, shape, name):
        R, out = RINGS[r], np.zeros((s.M,) + shape, np.int64)
        for j in range(s.M):
            for l in range(s.M):
                if l != j:
                    out[j] += (1 if j < l else -1) * R.rnd(shape, s.key(j, l), "pad", "" if "ring of a pad" in s.drop else r, name, s.g[j])
        return out % R.mod

    def coin(s, r, shape, name, j): return RINGS[r].rnd(shape + (RINGS[r].e, RINGS[r].w), "coin", name, s.g[j])

    # ---- rows: terms (x, y or None, U) with U[value, slot, coordinate], and a constant for each value
    def pick(s, r, perm=None, scale=1, single=False, slot=None):
        g = s.G(r)
        U = np.zeros((g.V, s.k, g.R.w), np.int64)
        for v in range(g.V):
            u = v if perm is None else perm[v]
            if slot is None or v // g.R.l == slot:
                U[v, 0 if single else u // g.R.l] = g.R.OUT[:, u % g.R.l] * (scale[v] if np.ndim(scale) else scale)
        return U % g.R.mod

    def row(s, r, name, terms, const=0):
        if name not in s.drop:
            s.log["index", name] = len(s.rows[r])
            s.rows[r].append((terms, np.zeros(len(terms[0][2]), np.int64) + const))

    def domain(s, r, x, single=False, equal=False, name="domain"):
        g = s.G(r)
        n, w = (1 if single else s.k), g.R.w
        U = np.zeros((n * (w - g.R.l), s.k, w), np.int64)
        for i in range(n):
            U[i * (w - g.R.l):(i + 1) * (w - g.R.l), i] = g.R.off.T
        if equal:
            U = np.zeros((s.k * w - 1, s.k, w), np.int64)
            for i in range(1, s.k * w):
                U[i - 1, i // w, i % w] = 1
                U[i - 1, 0, 0] -= i % w == 0
        for one in x if len(U) else ():
            s.row(r, name, [(one, None, U % g.R.mod)])

    def form(s, r, terms):
        R = RINGS[r]
        return sum(c * (x if y is None else R.mul(x, y)) for c, x, y in terms) % R.mod

    def kept(s, r, terms, mask, name, perm=None, unpack=False):
        """A place by elements. mask: one output of a bundle. The reply comes as points."""
        g, (d, c) = s.G(r), mask
        msg = (s.form(r, terms) - d[-1] * ("cover" not in s.drop) - d[0] * ("cover" in s.drop)) % g.R.mod
        s.log["message", name] = msg
        s.sent += msg[0].size * (g.R.mod - 1).bit_length()
        e = s.do("sum " + name, g.values((msg + c[-1 if "cover" not in s.drop else 0]) % g.R.mod))
        if unpack:
            z = s.hand(r, d[:-1], c[:-1], e.reshape(s.k, -1) @ g.R.IN % g.R.mod, name, True)
            s.domain(r, z, True)
            back = [(z[i], None, s.pick(r, None, -1, True, i)) for i in range(s.k)]
        else:
            z = s.hand(r, d[:1], c[:1], (e if perm is None else e[perm])[None] @ g.inn % g.R.mod, name)
            s.domain(r, z, name="domain of " + name)
            back = [(z[0], None, s.pick(r, None, -1))]
        s.row(r, "row of " + name, [(x, y, s.pick(r, perm, cf)) for cf, x, y in terms] + back)
        return z if unpack else z[0]

    def by_values(s, r, terms, mask, name, single=False):
        """terms (x, y, U). All send one value for each row of U, under the draft of the mask and under pads."""
        g, (d, c) = s.G(r), mask
        n = len(terms[0][2])
        read = lambda x, U: np.einsum("sji,vsi->jv", g.R.mul(g.L, x[None]), U) % g.R.mod
        own = s.pick(r, None, 1, single)[:n]
        msg = (sum(read(x if y is None else g.R.mul(x, y), U) for x, y, U in terms) - read(d[0], own) + s.pads(r, (n,), name)) % g.R.mod
        e = s.do("sum " + name, (msg.sum(0) + read(c[0], own).sum(0)) % g.R.mod)
        z = s.hand(r, d, c, e[None] @ (g.R.IN if single else g.inn) % g.R.mod, name, single)
        s.domain(r, z, single)
        s.row(r, "row of " + name, terms + [(z[0], None, -own % g.R.mod)])
        return z[0]

    def lifted(s, terms, rho, cover, square, m, name):
        """A kept place on bits under the parity of rho, and its square. The reply is two wires over R: the root with the parity of the sum, and iota."""
        gR, gE, mod = s.G("R"), s.G("E"), 1 << 17
        sq = (gR.R.mul(rho, rho) + rho - square[0]) % (1 << m)
        theta = s.log["square", name] = gR.values((sq + square[1]) % mod) % (1 << m)
        e = s.do("sum " + name, gE.values((s.form("E", terms) + cover[0] + cover[1]) & 1))
        root = e.copy()
        for i in range(1, m):
            root += ((root * root + root - theta) >> i & 1) << i
        root = s.do("root " + name, root)
        iota = s.do("iota " + name, np.array([pow(int(-1 - 2 * x), -1, mod) for x in root]))
        zero = np.zeros((1, s.M, 8), np.int64)
        r1, io = (s.hand("R", zero, zero, v[None] @ gR.inn % mod, t + name)[0] for v, t in ((root, "points of root "), (iota, "points of iota ")))
        bit, U = (rho + r1) & 1, lambda c: s.pick("R", None, c << 17 - m)
        s.domain("R", [r1, io])
        s.row("E", "row of " + name, [(x, y, s.pick("E", None, c)) for c, x, y in terms] + [(bit, None, s.pick("E"))])
        s.row("R", "row of the root", [(r1, r1, U(1)), (r1, None, U(1)), (rho, rho, U(-1)), (rho, None, U(-1))])
        s.row("R", "row of iota", [(io, None, U(1)), (io, r1, U(2))], 1 << 17 - m)
        return bit, io, (rho - r1) % mod

    def supplies(s, rings, levels):
        """All that the check draws in Deal."""
        s.kit = {}
        for r in rings:
            R = RINGS[r]
            wide = lambda x: x.reshape(R.e, R.w, s.M, R.w).transpose(2, 3, 0, 1)
            n = [-(-(2 * b - 2) // s.k) for b in levels[r]]
            all_ = s.source(r, "whole", R.e * (2 * R.w + sum(n)), "whole " + r)
            masks = all_[2 * R.e * R.w:].reshape(-1, R.e, s.M, R.w).transpose(0, 2, 1, 3)
            s.kit[r] = dict(blind=s.source(r, "whole", R.e, "blind " + r, False), x0=wide(all_[:R.e * R.w]), y0=wide(all_[R.e * R.w:2 * R.e * R.w]),
                            beta=wide(s.source(r, "equal", R.e * R.w, "beta " + r)), mu=s.source(r, "single whole", R.e, "mu " + r), b=levels[r],
                            masks=np.split(masks, np.cumsum(n)), cover=[x[:, 0] for x in s.draw(r, "cover whole", R.e * R.w, "cover " + r)])

    def classes(s): return [np.flatnonzero([x == g for x in s.g]) for g in dict.fromkeys(s.g)]

    def check(s):
        st = {}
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
            X[n - 2], Y[n - 1] = R.sw(g.L.sum(0) % R.mod, kit["x0"]) * ("x0" not in s.drop), kit["y0"] * ("y0" not in s.drop)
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
                    sums[r] = s.do("level", term.sum(1) % R.mod, r, lv)
            given = s.do("split level", [sums] * s.M, lv)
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
                xs += [x] * (single and "raised" not in s.drop)
            xs, y = np.concatenate(xs), kit["blind"].copy()
            s.log["tested", r], s.log["state", r] = xs, st[r]
            for J in s.classes():
                a = s.log["form weights", r, J[0]] = R.rnd((len(xs), R.e, R.w), "coin", "form", r, coins[J[0]])
                y[:, J] = (y[:, J] + R.sl(xs[:, J], a[:, None]).sum(0).transpose(1, 0, 2)) % R.mod
            lists[r] = y, s.listed(r, y, g.d, "form")
            msg = (st[r]["Y"][0].transpose(2, 3, 0, 1).reshape(-1, s.M, R.w) - kit["cover"][0]) % R.mod
            shown[r] = s.do("open", g.slots((msg + kit["cover"][1]) % R.mod).reshape(R.e, R.w, s.k, R.w).transpose(2, 3, 0, 1), r, st[r])
        if "form" in s.drop:
            s.alive[:] = True
        else:
            s.macs("macs of form", lambda j, v: H(*[x[0][:, j] for x in lists.values()]), lambda j, v: H(*[x[1][:, j] for x in lists.values()]))
        s.log["open"] = shown
        s.reply("shown", H(*shown.values(), *[x[1] for x in lists.values()]))
        e = {}
        for r, kit in s.kit.items():      # the blinded error
            g, R, a = s.G(r), RINGS[r], st[r]
            W = (R.lm(a["c"][:, a["n"] - 2][:, None], R.wm(R.sw(g.L, shown[r][:, None]).sum(0) % R.mod, kit["x0"])) * ("x0" not in s.drop) - R.lm(a["Z"][:, None], R.eps)) % R.mod
            for key, ts in a["groups"].items():
                for J in s.classes():
                    bar = R.sw(g.L[:, J], R.wm(shown[r], a["theta"][J[0], key])[:, None]).sum(0) % R.mod
                    wt = R.lm(a["alpha"][J[0]][[a["subs"][t][0] for t in ts]], a["c"][J[0]][a["ids"][ts]])
                    W[J] += R.wm(np.einsum("tjr,tel->jrel", np.array([a["subs"][t][1][J] for t in ts]), wt) % R.mod, bar)
            beta = R.right(np.tile(R.one, (s.M, 1))) if "beta" in s.drop else kit["beta"]
            term = R.txy(beta, W % R.mod) - R.sl(g.L[0], kit["mu"].transpose(1, 0, 2)) + s.pads(r, (R.e, R.w), "blind") * s.alive[:, None, None]
            e[r] = s.do("blind", (term * s.alive[:, None, None]).sum(0) % R.mod, r, a)
        before = list(s.g)
        s.reply("e", H(*e.values()))
        lists = {r: (k["mu"], s.listed(r, k["mu"], s.f, "last")) for r, k in s.kit.items()}
        value = {r: s.G(r).slots(x[1])[:, :RINGS[r].w] for r, x in lists.items()}
        s.log["error"] = {r: (value[r] + e[r]) % RINGS[r].mod for r in e}
        if "e in the last MAC" in s.drop:
            s.g, e = before, s.do("late e", e, value)
        s.macs("macs of the last list", lambda j, v: H(*[x[0][:, j] for x in lists.values()]), lambda j, v: H(*[x[1][:, j] for x in lists.values()]))
        if any(((value[r] + e[r]) % RINGS[r].mod).any() for r in e):
            raise Stop("error")
