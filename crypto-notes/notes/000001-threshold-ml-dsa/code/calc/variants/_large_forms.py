"""Further places for the toy of the engine for large groups (large_forms_toy.py): open places by elements, a reply to one party, later inputs in points,
wires that the coordinator returns, carried wires, and the link. It extends _large_engine.py, and runs the check again on bytes, with rows on whole values.

The first f parties get no slice. If 'cheat' is set they are corrupt, and moves may change their points. A hook 'after NAME' runs once the place NAME has shown,
and may change the late wires of the parties that have not yet sent this place.
"""
from _large_engine import *
from _large import blocks

P = 1021
RINGS["P"] = Ring("P", P)
EXP = np.zeros(510, np.uint8); LOG = np.zeros(256, np.int64); x = 1
for i in range(255):
    EXP[i] = EXP[i + 255] = x; LOG[x] = i; x ^= x << 1; x ^= 0x11b * (x >> 8)
MUL = EXP[LOG[:, None] + LOG[None]]; MUL[0] = MUL[:, 0] = 0


class Big:
    """L as vectors of e coordinates (bytes over GF(256), or residues), and W as w elements of L."""

    def __init__(s, R):
        s.R, s.bin, s.e, s.w = R, R.mod == 2, R.e, R.w
        s.one = s.up(R.one); s.eps = s.pack(R.eps)

    def pack(s, x): return np.packbits(x.astype(np.uint8), -1, "little")[..., 0] if s.bin else x[..., 0] % s.R.mod
    def bits(s, a): return np.unpackbits(a[..., None], -1, 8, "little").astype(np.int64) if s.bin else a[..., None]
    def up(s, p): return s.pack(s.R.up(p))
    def add(s, a, b): return a ^ b if s.bin else (a + b) % s.R.mod
    def neg(s, a): return a if s.bin else -a % s.R.mod
    def sub(s, a, b): return s.add(a, s.neg(b))
    def sum(s, a, axis=0): return np.bitwise_xor.reduce(a, axis) if s.bin else a.sum(axis) % s.R.mod
    def zero(s, *shape): return np.zeros(shape + (s.e,), np.uint8 if s.bin else np.int64)
    def rnd(s, shape, *label): return s.pack(s.R.rnd(tuple(shape) + (s.e, s.w), *label))

    def lm(s, a, b):
        o = np.zeros(np.broadcast_shapes(a.shape, b.shape)[:-1] + (2 * s.e - 1,), a.dtype)
        for i in range(s.e):
            if s.bin: o[..., i:i + s.e] ^= MUL[a[..., i:i + 1], b]
            else: o[..., i:i + s.e] += a[..., i:i + 1] * b % s.R.mod
        for i in range(2 * s.e - 2, s.e - 1, -1):
            if s.bin: o[..., i - 9] ^= o[..., i]; o[..., i - 5] ^= o[..., i]      # y^9 = y^4 + 1
            else: o[..., i - 3] += 10 * (o[..., i] % s.R.mod)                      # y^3 = 10
        return o[..., :s.e] if s.bin else o[..., :s.e] % s.R.mod

    def power(s, a, n):
        o = np.broadcast_to(s.one, a.shape).copy()
        for bit in bin(n)[2:]:
            o = s.lm(o, o); o = s.lm(o, a) if bit == "1" else o
        return o

    def inv(s, a): return s.power(a, (256 if s.bin else s.R.mod) ** s.e - 2)
    def tens(s, p, u): return (p[..., :, None].astype(u.dtype) * u[..., None, :]) if s.bin else p[..., :, None] * u[..., None, :] % s.R.mod      # u (x) p
    def left(s, u): return s.tens(np.broadcast_to(s.R.one, u.shape[:-1] + (s.w,)), u)
    def right(s, p): return s.tens(p, np.broadcast_to(s.one, p.shape[:-1] + (s.e,)))
    def lw(s, u, X): return s.lm(u[..., None, :], X)
    def mix(s, m, X): return s.sum(m[..., :, :, None].astype(X.dtype) * X[..., :, None, :], -3)
    def sw(s, p, X): return s.mix(s.R.mat(p), X)                                                   # (1 (x) p) X
    def sl(s, p, u): return s.lm(s.up(p), u)
    def txy(s, X, Y): return s.sum(s.lm(X, s.mix(s.R.gram, Y)), -2)
    def wm(s, X, Y): return s.sum(np.array([s.lw(X[..., i, :], s.sw(np.eye(s.w, dtype=np.int64)[i], Y)) for i in range(s.w)]))
    def whole(s, x): return s.pack(np.moveaxis(x, 0, 1))                                           # e wires -> points in L
    def wide(s, x): return s.pack(x)


BIG = {r: Big(RINGS[r]) for r in "EFP"}
KK, ORDER = BIG["E"], 2 ** 72 - 1
GEN = next(g for g in (KK.rnd((), "generator", i) for i in range(99)) if all((KK.power(g, ORDER // t) != KK.one).any() for t in (3, 5, 7, 13, 17, 19, 37, 73, 109, 241, 433, 38737)))
TAB = [np.array([KK.power(GEN, 1 << 8 * i)] * 256) for i in range(9)]
for T in TAB:
    base = T[0].copy(); T[0] = KK.one
    for i in range(1, 256): T[i] = KK.lm(T[i - 1], base)
def gpow(ns):
    o = np.tile(KK.one, (len(ns), 1))
    for i, T in enumerate(TAB): o = KK.lm(o, T[[n >> 8 * i & 255 for n in ns]])
    return o


class Check(Batch):
    def __init__(s, M, f, k, seed, drop=(), move=None, after=b"", cheat=False):
        super().__init__(M, f, k, seed, drop, move)
        s.g, s.wrows, s.late_words, s.cheat, s.pool, s.n = [H("rid", seed, after, size=64)] * M, [], [], cheat, {}, 0

    def free(s, name, senders):
        """The hook after a place has shown. It gets the parties that may still take other points of late wires."""
        if "after " + name in s.move:
            s.move["after " + name](s, [j for j in range(s.M) if j not in senders or s.cheat and j < s.f])

    def check(s):
        st, j0 = {}, s.M - 1
        s.free("slices", range(s.M))
        s.notes("notes")
        for r in s.kit:
            B, rows = BIG[r], s.rows[r]
            wide = max([len(U) for terms, _ in rows for _, _, U in terms] + [1])
            s.log["row weights", r] = B.rnd((len(rows),), "rows", r, s.g[j0]), B.rnd((wide,), "values", r, s.g[j0])
        if "slices before the notes" in s.drop: s.free("weights", ())
        for r, kit in s.kit.items():
            g, R, B = s.G(r), RINGS[r], BIG[r]
            a, a2 = s.log["row weights", r]
            subs = [(i, x, y, U) for i, (terms, _) in enumerate(s.rows[r]) for x, y, U in terms]
            wr = s.wrows if r == "E" else []
            n = 3 + sum(y is not None for _, _, y, _ in subs) + sum(len(w["pairs"]) for w in wr)
            size = int(np.prod(kit["b"])); assert n <= size, (r, n, size)
            X, Y, Z, parts, at = B.zero(size, s.M, R.w), B.zero(size, s.M, R.w), B.zero(), [], 1      # parts: (entries, factors by slot, points in W)
            Y[0] = B.right(np.tile(R.one, (s.M, 1)))
            groups = {}
            for t in subs: groups.setdefault((t[3].shape, t[3].tobytes()), []).append(t)
            for ts in groups.values():
                U = ts[0][3]; th = B.sum(B.tens(U @ R.dual % R.mod, a2[:len(U), None]))
                lin, pro = [t for t in ts if t[2] is None], [t for t in ts if t[2] is not None]
                if lin: parts.append(([0], th, B.sum(B.tens(np.array([t[1] for t in lin]), a[[t[0] for t in lin]][:, None]))[None]))
                if pro:
                    ids = list(range(at, at + len(pro))); at += len(pro)
                    parts.append((ids, th, B.tens(np.array([t[1] for t in pro]), a[[t[0] for t in pro]][:, None])))
                    Y[ids] = B.right(np.array([t[2] for t in pro]))
            for i, (_, c) in enumerate(s.rows[r]):
                if c.any(): Z = B.sub(Z, B.lm(a[i], B.sum(B.tens(c[:, None] % R.mod, a2[:len(c)])[:, 0])))
            for i, w in enumerate(wr):      # rows on whole values: pairs and terms (factor, points, slot), traces (factors, points, slot, theta), a constant
                om, at_slot = B.rnd((), "whole", i, s.g[j0]), lambda sl, v: np.array([v if t == sl else 0 * v for t in range(s.k)])
                for A, Bp, sl in w["pairs"]:
                    parts.append(([at], at_slot(sl, B.lw(om, B.eps)), B.left(A)[None])); Y[at] = B.wm(B.eps, B.left(Bp)); at += 1
                for cf, A, sl in w["terms"]: parts.append(([0], at_slot(sl, B.lw(B.lm(om, cf), B.eps)), B.left(A)[None]))
                for cf, x, sl, th in w["traces"]: parts.append(([0], at_slot(sl, B.left(om)), B.sum(B.tens(R.mul(x, th[:, None]), cf[:, None]))[None]))
                Z = B.sub(Z, B.lm(om, w["const"]))
            x0, y0 = B.wide(kit["x0"]), B.wide(kit["y0"])
            parts.append(([n - 2], np.array([B.left(B.one)] * s.k), x0[None])); Y[n - 1] = y0
            weigh = lambda th, B=B, g=g: B.sum(B.sw(g.L, th[:, None]))      # the sum over slots of L(j, s) times the factor
            for ids, th, pts in parts:
                v = B.wm(pts, weigh(th)[None])
                if ids == [0]: X[0] = B.add(X[0], v[0])
                else: X[ids] = v
            st[r] = dict(X=X, Y=Y, Z=B.sl(g.L[0], Z), c=np.tile(B.one, (size, 1)), parts=parts, at=np.arange(size), weigh=weigh)
        for lv in range(max(len(k["b"]) for k in s.kit.values())):
            sums, keep = {}, {}
            for r, kit in s.kit.items():
                if lv < len(kit["b"]):
                    g, R, B, a, b = s.G(r), RINGS[r], BIG[r], st[r], kit["b"][lv]
                    nodes = np.array([R.at(m) for m in range(2 * b - 1)]); lag = B.up(R.lagrange(nodes[:b], nodes[1:]))
                    cut = lambda V: V.reshape((b, -1) + V.shape[1:])
                    ext = lambda V, m: cut(V)[m + 1] if m + 1 < b else B.sum(B.lm(lag[m][:, None, None, None], cut(V)))
                    keep[r] = np.array([B.sl(g.L[m % s.k], B.pack(kit["masks"][lv][m // s.k])) for m in range(2 * b - 2)])
                    term = np.array([B.sum(B.txy(ext(a["X"], m), ext(a["Y"], m))) for m in range(2 * b - 2)])
                    pads = B.pack(s.pads(r, (2 * b - 2, R.e, R.w), ("level", lv))).transpose(1, 0, 2)
                    sums[r] = s.do("level", B.sum(B.add(B.sub(term, keep[r]), pads), 1), r, lv)
            s.reply(("level", lv), H(*sums.values()))
            for r in sums:
                g, R, B, a, b = s.G(r), RINGS[r], BIG[r], st[r], s.kit[r]["b"][lv]
                nodes, z = B.up(np.array([R.at(m) for m in range(2 * b - 1)])), B.rnd((), "fold", r, lv, s.g[j0])
                def basis(n):
                    out = []
                    for t in range(n):
                        top, low = B.one, B.one
                        for m in range(n):
                            if m != t: top, low = B.lm(top, B.sub(z, nodes[m])), B.lm(low, B.sub(nodes[t], nodes[m]))
                        out.append((top, low))
                    return B.lm(np.array([x for x, _ in out]), B.inv(np.array([x for _, x in out])))
                small, wide = basis(b), basis(2 * b - 1)
                fold = lambda V: B.sum(B.lm(small[:, None, None, None], V.reshape((b, -1) + V.shape[1:])))
                kept = B.add(keep[r], B.sl(g.L[0][None], sums[r][:, None]))
                kept = np.r_[[B.sub(a["Z"], B.sum(kept[:b - 1]))], kept]
                m = len(a["X"]) // b
                a.update(X=fold(a["X"]), Y=fold(a["Y"]), Z=B.sum(B.lm(wide[:, None], kept)), c=B.lm(a["c"], small[a["at"] // m]), at=a["at"] % m)
        coin = s.g[j0]
        part = lambda i: lambda j, v: H(*[x[i][:, v] for x in s.late_words if x[0] == j and "words on a late input" not in s.drop])
        s.macs("second echo", part(1), part(2))
        lists, shown = {}, {}
        for r, kit in s.kit.items():      # the test of form, and Open
            g, R, B = s.G(r), RINGS[r], BIG[r]
            xs, raised = [x for x, _ in s.tested[r]], R.mat(g.p)
            for x, single in s.tested[r]:
                for _ in range((s.k - 1) * single): x = np.einsum("nji,jit->njt", x, raised) % R.mod
                xs += [x] * single
            xs = np.concatenate(xs); al = B.rnd((len(xs),), "form", r, coin)
            y = np.moveaxis(B.bits(B.add(B.whole(kit["blind"]), B.sum(B.lm(B.up(xs), al[:, None])))), 0, 1)
            lists[r] = y, s.listed(r, y, g.d, "form")
            msg = (B.bits(st[r]["Y"][0]).transpose(2, 3, 0, 1).reshape(-1, s.M, R.w) - kit["cover"][0]) % R.mod
            shown[r] = s.do("open", B.pack(g.slots((msg + kit["cover"][1]) % R.mod).reshape(R.e, R.w, s.k, R.w).transpose(2, 3, 0, 1)), r)
        s.macs("form", lambda j, v: H(*[x[0][:, j] for x in lists.values()]), lambda j, v: H(*[x[1][:, j] for x in lists.values()]))
        s.reply("shown", H(*shown.values(), *[x[1] for x in lists.values()]))
        e = {}
        for r, kit in s.kit.items():      # Blind
            R, B, a = RINGS[r], BIG[r], st[r]
            W = B.neg(B.lw(a["Z"], B.eps))
            for ids, th, pts in a["parts"]: W = B.add(W, B.wm(B.sum(B.lm(a["c"][ids][:, None, None], pts)), a["weigh"](B.wm(shown[r], th))))
            term = B.add(B.sub(B.txy(B.wide(kit["beta"]), W), B.sl(s.G(r).L[0], B.whole(kit["mu"]))), B.pack(s.pads(r, (R.e, R.w), "blind")))
            e[r] = s.do("blind", B.sum(term[s.alive]), r)
        s.reply("e", H(*e.values()))
        lists = {r: (k["mu"], s.listed(r, k["mu"], s.f, "last")) for r, k in s.kit.items()}
        s.log["error"] = {r: BIG[r].add(BIG[r].pack(s.G(r).slots(x[1])[:, :RINGS[r].w]), e[r]) for r, x in lists.items()}
        s.macs("last list", lambda j, v: H(*[x[0][:, j] for x in lists.values()]), lambda j, v: H(*[x[1][:, j] for x in lists.values()]))
        bad = "".join(r for r, v in s.log["error"].items() if v.any())
        if bad: raise Stop("last sum " + bad)


class Forms(Check):
    def hand(s, r, draft, corr, add, name, single=False, tested=True):
        g = s.G(r)
        add = np.zeros((len(draft), (1 if single else s.k) * g.R.w), np.int64) if add is None else add
        cut = (g.poly(add, corr[:, :s.f].reshape(len(draft), -1), single) - corr) % g.R.mod
        moved = s.do(name, cut.copy())
        if not s.cheat: moved[:, :s.f] = 0
        x = s.log[name] = (draft + moved) % g.R.mod
        s.tested[r] += [(x, single)] * tested
        return x

    def take(s, r, kind):
        """One output of a drawn bundle or zero cover. All lists belong to Deal. The toy forms them in chunks, since they read streams only."""
        if not s.pool.get((r, kind)):
            g = s.G(r); s.n += 1
            d, c = s.draw(r, kind, (s.M - s.f) * g.R.w, (kind, s.n), [(mm(g.out, g.inn, g.R.mod), False)])
            s.pool[r, kind] = list(zip(d, c))
        return s.pool[r, kind].pop()

    def In(s, r, v):
        g = s.G(r)
        return mm((np.asarray(v) % g.R.mod)[None] @ g.inn % g.R.mod, g.through(s.k, ()), g.R.mod).reshape(s.M, g.R.w)

    def bend(s, r, slots, fixed):
        """A polynomial with these slots that is zero at as many of the parties 'fixed' as degree f' admits, and is cut to zero at the others."""
        g = s.G(r); out = g.poly(slots, np.zeros((len(slots), s.f * g.R.w), np.int64), False, tuple(fixed[:s.f]) + tuple(j for j in range(s.M) if j not in fixed)[:max(0, s.f - len(fixed))])
        out[:, list(fixed)] = 0
        return out

    def terms(s, r, pairs, lin):
        """pairs of wires, and wires with a public factor for each position (None: 1). Gives the points of the form and the terms of its row."""
        R = RINGS[r]
        pts = sum(R.mul(x, y) for x, y in pairs) + sum(x if c is None else R.mul(s.In(r, c), x) for x, c in lin)
        return pts % R.mod, [(x, y, s.pick(r)) for x, y in pairs] + [(x, None, s.pick(r, None, 1 if c is None else np.asarray(c))) for x, c in lin]

    def keep(s, r, pairs, lin, name, const=0):
        g, (d, c), (pts, row) = s.G(r), s.take(r, "gate"), s.terms(r, pairs, lin)
        e = s.do("sum " + name, (g.values((pts - d[1] + c[1]) % g.R.mod) + const) % g.R.mod)
        z = s.hand(r, d[:1], c[:1], e[None] @ g.inn % g.R.mod, name)
        s.domain(r, z); s.row(r, "row of " + name.split("#")[0], row + [(z[0], None, s.pick(r, None, -1))], const)
        return z[0]

    def opens(s, r, pairs, lin, name, const=0, public=True, panel=None):
        """An open place, by elements on a zero cover or by values from a panel. public False: a private reply or none, and no row."""
        g, (pts, row) = s.G(r), s.terms(r, pairs, lin)
        if panel:
            L = g.R.lagrange(g.p[list(panel)], g.a); e = (g.R.mul(L, pts[list(panel)][None]).sum(1).ravel() @ g.out + const) % g.R.mod; senders = panel
        else:
            d, c = s.take(r, "cover"); e = (g.values((pts - d[0] + c[0]) % g.R.mod) + const) % g.R.mod
            senders = range(s.f, s.M - s.k + 1)      # the place begins to show at the message number M - f - k + 1 from outside the first f
        s.log["shown " + name] = e.copy(); s.free(name, senders)
        e = s.do("reply " + name, e)
        if public: s.reply(name, e); s.row(r, "row of " + name.split("#")[0], row, (const - e) % g.R.mod)
        return e

    def chosen(s, p, bits, name): return s.own("E", p, np.asarray(bits), name)

    def mask(s, r, p, n, name, kind, now=True):
        """Random wires of an owner. now: slices in Deal, with words in the first echo."""
        d, c = (x[:, 0] for x in s.deal(r, kind, s.G(r).code(kind), p, n, name)); true = (d - c) % RINGS[r].mod
        if not now: return d, c, true
        x = s.hand(r, d, c, None, name)
        zero = s.G(r).poly(s.G(r).slots(true) * 0, c[:, :s.f].reshape(n, -1)); true = (true + zero) % RINGS[r].mod
        x[:, p] = true[:, p]; s.words.append((p, true, x))
        if kind == "wire": s.domain(r, x)
        return x, true

    def late(s, p, mask, bits, name):
        """Form (b): the owner lists bits less its mask, the mask takes its slice now, and the second echo has words on it."""
        g, (d, c, true) = s.G("E"), mask
        add = ((np.asarray(bits) - g.values(true)) % 2) @ g.inn % 2
        x = s.hand("E", d, c, add, name); true = (true + g.poly(add, c[:, :s.f].reshape(len(d), -1))) % 2
        if not (s.cheat and p < s.f): x[:, p] = true[:, p]; s.late_words.append((p, true, x))
        s.domain("E", x)
        return x

    def listed_bits(s, mask, bits, name):
        """An input as a public list under a mask that took its slice in Deal."""
        g, (x, true) = s.G("E"), mask
        e = (np.asarray(bits) - g.values(true)) % 2; s.reply(name, e)
        return (x + np.array([s.In("E", v) for v in e])) % 2

    def returned(s, r, values, name):
        zero = np.zeros((len(values), s.M, 1), np.int64)
        return s.hand(r, zero, zero, s.do("values of " + name, values) % RINGS[r].mod, name)

    def read(s, r, w, deg=None):
        """The values of a wire from two panels, or -1 if they differ."""
        g = s.G(r); deg = g.d if deg is None else deg
        out = [g.values(mm(w[list(who)].reshape(1, -1), g.through(0, who), g.R.mod).reshape(s.M, -1)) for who in (tuple(range(s.f * s.cheat, s.f * s.cheat + deg + 1)), tuple(range(s.M - deg - 1, s.M)))]
        return out[0] if (out[0] == out[1]).all() else out[0] * 0 - 1

    # ---- the link
    SUMS = (("F", Q, 23, 2, 30), ("P", P, 10, 3, 20))      # ring, modulus, bits of a number, sums, bits of a quotient

    def link_deal(s, leaves):
        """leaves[p]: bits that the ties of dealer p read. Draws coins, nu with its bits, and the masks of quotients and of the tree."""
        V, s.lk, s.ties = 4 * s.k, {}, []
        s.coins = s.source("E", "single whole", 18, "coins").reshape(2, 9, s.M, 8)
        for p, n in leaves.items():
            D = s.lk[p] = dict(depth=(n + sum(t * (w + kb) for _, _, w, t, kb in s.SUMS) - 1).bit_length())
            for r, m, w, t, kb in s.SUMS:
                x, true = s.mask(r, p, -(-t // s.k), ("nu", p, r), "whole"); nu = s.G(r).slots(true).ravel()[:t]
                bits = np.resize(np.r_[(nu[:, None] >> np.arange(w) & 1).ravel(), np.zeros(-t * w % V, np.int64)], (-(-t * w // V), V))
                D[r] = dict(nu=nu, wire=x, bits=bits, N=s.chosen(p, bits, ("N", p, r)), kmask=s.mask("E", p, -(-t * kb // V), ("k", p, r), "wire"))
            pairs = D["depth"] * (D["depth"] + 1) // 2
            D["tree"] = s.mask("E", p, 18 * -(-pairs // s.k), ("tree", p), "whole")

    def tie(s, r, numbers, side, const):
        """numbers: (dealer, wires of bits, the dealer's numbers by position). side[lane]: wires with factors by slot. const by position."""
        s.ties.append((r, numbers, side, np.asarray(const)))

    def coin(s, i):
        g, panel = s.G("E"), tuple(range(s.M)) if "coins from all" not in s.drop else tuple(range(s.G("E").d + 1))
        pts = KK.whole(s.coins[i]); L = g.R.lagrange(g.p[list(panel)], g.a[:1])[0]
        e = KK.sum(KK.sl(L, pts[list(panel)])); s.log["coin", i] = e; s.free("coin %d" % i, panel)
        e = s.do("coin %d" % i, e); s.reply(("coin", i), e)
        s.wrows.append(dict(pairs=[], terms=[(KK.one, pts, 0)], traces=[], const=e))
        return e

    def lam(s, e, i, r, t, m): return RINGS[r].rnd((t, 4 * s.k), "coin", s.seed, 0, e, i) % m

    def link(s):
        V, e1 = 4 * s.k, s.coin(0)
        pos = [(v // 4, RINGS["E"].OUT[:, v % 4] @ RINGS["E"].dual % 2) for v in range(V)]
        for r, m, w, t, kb in s.SUMS:
            row, const = [], np.zeros(t, np.int64)
            for p, D in s.lk.items(): D[r].update(Z=[0] * t, sets=[])
            for i, (r2, numbers, side, c) in enumerate(s.ties):
                if r2 != r: continue
                lam = s.lam(e1, i, r, t, m); const = (const - lam @ (c % m)) % m
                for b in range(4): row += [(x, None, (-lam[:, b::4] * (np.asarray(cf) % m) % m)[..., None]) for x, cf in side[b]]
                for p, wires, vals in numbers:
                    D = s.lk[p][r]; D["sets"].append((wires, lam, vals)); D["Z"] = [z + sum(int(a) * int(v) for a, v in zip(l, vals)) for z, l in zip(D["Z"], lam)]
            for p, D in s.lk.items():
                d = D[r]; d["e"] = s.do("note", np.array([(z - int(n)) % m for z, n in zip(d["Z"], d["nu"])]), p, r, s); s.reply(("note", p, r), d["e"])
                d["k"] = [(z - int(a) - int(n)) // m + 1 for z, a, n in zip(d["Z"], d["e"], d["nu"])]
                d["kbits"] = np.resize(np.r_[[x >> i & 1 for x in d["k"] for i in range(kb)], np.zeros(-t * kb % V, np.int64)], (-(-t * kb // V), V))
                d["K"] = s.listed_bits(d["kmask"], d["kbits"], ("k list", p, r)); const = (const + d["e"]) % m
                row += [(d["wire"][u // s.k], None, np.eye(t * s.k, dtype=np.int64)[u * s.k + u % s.k].reshape(t, s.k, 1)) for u in range(t)]
            s.row(r, "tie", row, const)
        e2 = s.coin(1)
        for p, D in s.lk.items():
            eta, beta, where, y = [], [], [], 0
            for r, m, w, t, kb in s.SUMS:
                d, chi = D[r], [int.from_bytes(H("coin", s.seed, 1, e2, r, u, size=16), "little") % ORDER for u in range(t)]
                for wires, lam, vals in d["sets"]:
                    for v in range(V):
                        a = sum(c * int(l) for c, l in zip(chi, lam[:, v]))
                        eta += [(a << i) % ORDER for i in range(w)]; beta += [int(vals[v]) >> i & 1 for i in range(w)]; where += [(x, v) for x in wires]
                for wires, bits, n, f in ((d["N"], d["bits"], w, 1), (d["K"], d["kbits"], kb, m)):
                    for u in range(t * n): eta.append(-chi[u // n] * f * (1 << u % n) % ORDER); beta.append(int(bits.ravel()[u])); where.append((wires[u // V], u % V))
                y += sum(c * (int(a) - m) for c, a in zip(chi, d["e"]))
            s.tree(p, D, KK.add(gpow(eta), KK.one), np.array(beta), where, gpow([y % ORDER])[0], pos)

    def tree(s, p, D, coef, beta, where, root, pos):
        d, (x, true), g = D["depth"], D["tree"], s.G("E")
        pts = lambda t: (KK.whole(x[9 * t:9 * t + 9])); mask = KK.pack(g.slots(true).reshape(-1, 9, s.k, 8))
        layers = [np.r_[KK.add(coef * beta[:, None].astype(np.uint8), KK.one), np.tile(KK.one, ((1 << d) - len(beta), 1))]]
        for _ in range(d): layers.insert(0, KK.lm(layers[0][0::2], layers[0][1::2]))
        eq = lambda u: __import__("functools").reduce(lambda t, a: np.stack([KK.lm(t, KK.add(a, KK.one)), KK.lm(t, a)], 1).reshape(-1, 9), u, KK.one[None])
        c, val, u, h, at, rows = [], root, [], s.g[-1], 0, []      # c: terms (factor, wire, slot); cc: its constant; val: the value of c
        cc, fix = root, "tree lists in Deal" in s.drop or "try the late fix" in s.move
        def send(a, b):
            nonlocal h, at
            w0, sl = 2 * (at // s.k), at % s.k; e = KK.sub(np.array([a, b]), mask[[w0, w0 + 1], :, sl]); at += 1
            h = H("link", h, p, e, size=64); s.reply(("tree", p, at), e)
            return (w0, sl, e[0]), (w0 + 1, sl, e[1]), KK.rnd((), "tree coin", h)
        for k in range(d):
            A, B, pt = layers[k + 1][0::2], layers[k + 1][1::2], []
            for i in range(k):
                n, w = len(A) // 2, eq(u[i + 1:]); dA, dB = KK.add(A[:n], A[n:]), KK.add(B[:n], B[n:])
                t1, t2 = KK.sum(KK.lm(w, KK.add(KK.lm(A[:n], dB), KK.lm(dA, B[:n])))), KK.sum(KK.lm(w, KK.lm(dA, dB)))
                h1, h2, z = send(t1, t2); A, B = KK.add(A[:n], KK.lm(z, dA)), KK.add(B[:n], KK.lm(z, dB)); pt.append(z)
                f1, f2 = KK.add(u[i], z), KK.add(u[i], KK.lm(z, z)); val = KK.add(val, KK.add(KK.lm(f1, t1), KK.lm(f2, t2)))
                true_val = KK.sum(KK.lm(eq(u[i + 1:]), KK.lm(A, B)))
                if fix and s.cheat and p < s.f and (val != true_val).any():      # a cheater moves its value of t1 after the coin, if its mask may still move
                    shift = KK.lm(KK.add(val, true_val), KK.inv(f1)); val = true_val
                    if "tree lists in Deal" in s.drop:
                        sl = np.zeros((9, s.k, 8), np.int64); sl[:, h1[1]] = KK.bits(shift); x[9 * h1[0]:9 * h1[0] + 9] ^= s.bend("E", sl.reshape(9, -1), ())
                c += [(f1, h1[0], h1[1]), (f2, h2[0], h2[1])]; cc = KK.add(cc, KK.add(KK.lm(f1, h1[2]), KK.lm(f2, h2[2])))
            a, b = A[0], B[0]
            if k == 0 and (KK.lm(a, b) != val).any(): b = KK.lm(val, KK.inv(a))      # a false root is carried down
            ha, hb, z = send(a, b)
            rows.append(([(ha, hb)], [(hb[2], ha[0], ha[1]), (ha[2], hb[0], hb[1])] + c, KK.add(KK.lm(ha[2], hb[2]), cc)))
            f1 = KK.add(z, KK.one); c, cc, val, u = [(f1, ha[0], ha[1]), (z, hb[0], hb[1])], KK.add(KK.lm(f1, ha[2]), KK.lm(z, hb[2])), KK.add(KK.lm(f1, a), KK.lm(z, b)), pt + [z]
        if "tie" in s.drop: return
        for pairs, terms, const in rows: s.wrows.append(dict(pairs=[(pts(a[0]), pts(b[0]), a[1]) for a, b in pairs], terms=[(f, pts(w), sl) for f, w, sl in terms], traces=[], const=const))
        cf, tr = KK.lm(eq(u)[:len(coef)], coef), []
        for sl in range(s.k):
            at_ = [i for i, (_, v) in enumerate(where) if pos[v][0] == sl]
            tr.append((cf[at_], np.array([where[i][0] for i in at_]), sl, np.array([pos[where[i][1]][1] for i in at_])))
        s.wrows.append(dict(pairs=[], terms=[(f, pts(w), sl) for f, w, sl in c], traces=tr, const=KK.add(cc, KK.one)))


import _exact_gates as EG


class Node:
    """A form on bits: a wire, and wires times public factors by position. e holds the reply once it has opened."""
    def __init__(s, pts=None, lin=(), e=None): s.pts, s.lin, s.e = pts, list(lin), e
    def __invert__(s): return ("not", s)
    def __and__(s, o): return s if o is None else Node(None, [(s.pts, 1 - o[1].e)])


class Wired(EG.Circuit):
    """The circuits of _exact_gates.py, with each place run on the engine at once."""
    def __init__(s, b, name): super().__init__(1); s.all, s.b, s.name, s.n = None, b, name, 0

    def xor(s, *ws):
        live, flip = [w for w in ws if w[0] not in ("0", "1")], sum(w[0] == "1" for w in ws) & 1
        if not live: return EG.ONE if flip else EG.ZERO
        pts = (sum(w[0].pts for w in live if w[0].pts is not None) + flip * np.tile(RINGS["E"].one, (s.b.M, 1))) % 2
        return Node(pts, [t for w in live for t in w[0].lin]), 0

    def place(s, pairs, lin=(), kind="kept"):
        lin, keep = list(lin), []
        for a, b in pairs:
            if a[0] == "0" or b[0] == "0": continue
            if a[0] == "1" or b[0] == "1": lin.append(b if a[0] == "1" else a)
            else: keep.append((a[0].pts, b[0].pts))
        w = s.xor(*lin)
        if not keep and kind == "kept": return w
        s.n += 1; name = "%s#%d" % (s.name, s.n)
        terms, const = ([], int(w[0])) if isinstance(w[0], str) else ([(w[0].pts, None)] + w[0].lin, 0)
        if kind == "kept": return Node(s.b.keep("E", keep, terms, name, const)), 0
        return Node(e=s.b.opens("E", keep, terms, name, const)), 0

    def wires(s, x): return [(Node(w), 0) for w in x]
    def pts(s, ws): return [s.b.In("E", [int(w[0])] * 4 * s.b.k) if isinstance(w[0], str) else w[0].pts for w in ws]
    def line(s, numbers, top): return EG.lines(s, {"k": 1, "cols": [[[1], len(numbers)]]}, [s.wires(x) for x in numbers], top)[0][0]
    def triple(s, T, keep, more):
        L, K = (T + [EG.ZERO] * 10)[:10], T[10:]
        return s.add([L[i:i + 1] + K[i:i + 1] + (K[i - 1:i] if i else []) + [EG.ONE] * (more >> i & 1) for i in range(keep)], keep)


bits = lambda v, n: np.asarray(v)[None] >> np.arange(n)[:, None] & 1
word = lambda rows: sum(np.asarray(r).astype(np.int64) << i for i, r in enumerate(rows))


def columns(s, r, dealers, n, name):
    """n lines at each position: rows of a mixed source, with four wires for a line, and the values of each dealer by line and position."""
    E = np.zeros((4 * n, 4 * n * s.M), np.int64)
    for p in dealers: E[np.arange(4 * n), 4 * n * p + np.arange(4 * n)] = 1
    x, vals = s.mixed(r, E, name)
    return x.reshape(n, 4, s.M, 1), {p: vals[4 * n * p:4 * n * (p + 1)].reshape(n, 4, s.k).transpose(0, 2, 1).reshape(n, -1) for p in dealers}
