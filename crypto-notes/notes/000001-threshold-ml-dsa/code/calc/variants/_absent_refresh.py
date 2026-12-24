"""Repair (proofs/tables-large-absent.md, section 5) and refresh (ideas/across/large-robust.md) on real dealings from pair keys, with real pads, MACs and lists.

A vector has three parts: elements of GR(2^17, w), of GR(2^64, w) and of F_q. The check rings have 260 or 264 bits of residue field, and 11 residues.
"""
from _absent_signer import *
from _moulin_large import ROOT, dot, fdot

BITS = (17, 64)


@njit(cache=False)
def weigh(alpha, x, taps):
    """sum_i alpha[i] x[i], for alpha in the check ring and x in the ring of points."""
    out = np.zeros(alpha.shape[1:], np.uint64)
    for i in range(len(x)):
        for t in range(alpha.shape[1]):
            out[t] += mul(alpha[i, t], x[i], taps)
    return out


class Stopped(Exception):
    pass


class Committee(Holders):
    def red(s, v): return [x & U(2 ** n - 1) for x, n in zip(v, BITS)] + [v[2] % q]
    def plus(s, a, b, c=1): return s.red([x + y * U(c % 2 ** 64) for x, y in zip(a[:2], b)] + [a[2] + c * b[2]])
    def total(s, xs): return s.red([sum(x[i] for x in xs) for i in range(3)])
    def times(s, wr, wq, v): return s.red([s.by(wr, x) for x in v[:2]] + [wq * v[2]])
    def same(s, a, b): return all((x == y).all() for x, y in zip(s.red(a), s.red(b)))
    def size(s, lam=0): return [len(s.store[next(iter(s.store))][i]) * (lam == 0) + lam * n for i, n in enumerate((s.R.n, s.R.n, 11))]

    def draw(s, size, *label):
        b = np.frombuffer(H(*label, size=8 * (s.R.w * sum(size[:2]) + size[2])), U)
        a = s.R.w * size[0]
        return s.red([b[:a].reshape(-1, s.R.w), b[a:-size[2]].reshape(-1, s.R.w), (b[-size[2]:] % U(q)).astype(I)])

    def line(s, pts, at):
        """The polynomials through the points in pts, at the holders (or slots) in 'at'."""
        who = list(pts)
        r = [apply(s.wt(who, at, True), np.array([pts[j][i] for j in who]), s.R.taps) for i in (0, 1)]
        z = s.wt(who, at, False) @ np.array([pts[j][2] for j in who]) % q
        return {a: s.red([r[0][n], r[1][n], z[n]]) for n, a in enumerate(at)}

    def value(s, pts): return s.line(dict(list(pts.items())[:s.f + 1]), [-1])[-1]

    def masks(s, L, pair, rid, size, do):
        """Single whole wires, drawn by all of L: streams, lists, the mix and slices."""
        f, rows = s.f, len(L) - s.f
        each, draft, corr = [-(-n // rows) for n in size], {}, {}
        for p in L:
            st = {j: s.draw(each, pair[p, j], "deal", rid, p, j) for j in L if j != p}
            word = s.line({j: st[j] for j in list(st)[:f + 1]}, L)
            draft[p], corr[p] = {**st, p: word[p]}, do("list", {j: s.plus(st.get(j, word[p]), word[j], -1) for j in L}, p)
        cell = [[(inv(s.R.at([i])[0] - s.R.at([rows + J])[0], s.R.taps), pow(i - rows - J, -1, q)) for J in range(f)] for i in range(rows)]
        wr, wq = np.array([[c[0] for c in r] for r in cell]), np.array([[c[1] for c in r] for r in cell])

        def mix(x, j):
            top, rest = [np.array([x[p][j][i] for p in L[:rows]]) for i in range(3)], [np.array([x[p][j][i] for p in L[rows:]]) for i in range(3)]
            out = [top[i] + apply(wr, rest[i], s.R.taps) for i in (0, 1)] + [top[2] + wq @ rest[2] % q]
            return s.red([y.reshape((-1,) + y.shape[2:])[:n] for y, n in zip(out, size)])
        c = {j: mix(corr, j) for j in L}
        P = s.line({j: c[j] for j in L[:f + 1]}, L)
        cut = do("slices", {j: s.plus(P[j], c[j], -1) for j in L})
        return {j: s.plus(mix(draft, j), cut[j]) for j in L}

    def alpha(s, size, *label):
        b = np.frombuffer(H("weights", *label, size=8 * (s.R.n * s.R.w * sum(size[:2]) + 11 * size[2])), U)
        a, e = s.R.n * s.R.w * size[0], s.R.n * s.R.w * sum(size[:2])
        return b[:a].reshape(-1, s.R.n, s.R.w), b[a:e].reshape(-1, s.R.n, s.R.w), (b[e:] % U(q)).astype(I).reshape(-1, 11)

    def sum(s, al, x):
        return s.red([weigh(al[i], x[i], s.R.taps) for i in (0, 1)] + [sum((al[2].T * (x[2] >> h & 4095) % q).sum(1) % q << h for h in (0, 12))])

    def product(s, a, b): return s.red([dot(a[i][None], b[i][None], s.R.k, s.R.taps) for i in (0, 1)] + [fdot(a[2][None], b[2][None], ROOT)])

    def listed(s, name, pts, to, pairs, g, do):
        """Bare points of degree f. A receiver computes all points from f + 1, tests its own and one sum of MACs of all senders, under each family of keys."""
        who, out = list(pts), {}
        mac = lambda j, v, x: xor([raw(32, p[j, v], name, g[v], j, v, *x) for p in pairs])
        plain = s.line({j: pts[j] for j in who[:s.f + 1]}, who + [v for v in to if v not in who] + [-1])
        for v in to:
            sent = {j: xor([raw(32, p[j, v], name, g[j], j, v, *pts[j]) for p in pairs]) for j in who if j != v}
            seen, macs = do(name, (plain, sent), v, pts, lambda p, j, x: raw(32, p[j, v], name, g[v], j, v, *x))
            if (v not in pts or s.same(seen[v], pts[v])) and (xor(list(macs.values())) == xor([mac(j, v, seen[j]) for j in who if j != v])).all():
                out[v] = seen
        if len(out) < len(to): raise Stopped(name)
        return out

    def batch(s, L, pairs, rid, size, do, name, stored=None):
        """A batch with no row: Deal, notes after the slices, and the test of form, which may also sum stored wires."""
        x = s.masks(L, pairs[0], rid, [a + b for a, b in zip(size, s.size(1))], do)
        g = H(rid, s.rng.bytes(32 * len(L)))
        cut = lambda v, a: [y[:n] if a else y[n:] for y, n in zip(v, size)]
        al = s.alpha(s.size() if stored else size, "form", g)
        y = {j: s.plus(cut(x[j], 0), s.sum(al, stored[j] if stored else cut(x[j], 1))) for j in L}
        s.listed(name, y, L, pairs, dict.fromkeys(L, g), do)
        return {j: cut(x[j], 1) for j in L}, g

    def repair(s, O, back, adv=None):
        """The holders in O give the holders in 'back' their points of the stored polynomials."""
        do = lambda name, v, *more: adv[name](v, *more) if adv and name in adv else v
        if len(O) < 2 * s.f + 1 and "listers" not in s.drop: raise Stopped("request")
        L = sorted(O + back)
        rho, g = s.batch(L, [s.pair], H("repair", s.kid, O, back, s.rng.bytes(16)), s.size(), do, "form")
        V = {j: s.plus(s.store[j], rho[j], -1) for j in O}
        given = do("V", s.line({j: V[j] for j in O[:s.f + 1]}, back), g)
        g = H("repair", g, *([] if "late weights" in s.drop else [y for l in back for y in given[l]]))
        al = s.alpha(s.size(), g)
        seen = s.listed("W", {j: s.sum(al, V[j]) for j in O}, back, [s.pair], dict.fromkeys(L, g), lambda n, v, *more: do(n, v, *more, al, given))
        if not all(s.same(seen[l][l], s.sum(al, given[l])) for l in back): raise Stopped("W")
        s.store.update({l: s.plus(given[l], rho[l]) for l in back})

    def reseat(s, l):
        """A new machine with a new key takes seat l. It has no store and no item, and a star run gives its pair keys."""
        s.seat[l] += 1
        s.store.pop(l)
        s.mark[l], s.pair = {}, s.run_keys()
        s.turns.L.remove(l)

    def pads(s, j, O, pairs, size, *label):
        return s.total([s.plus(s.draw(size, b""), s.draw(size, b""), -1)] + [s.times(s.R.at([1])[0] * U((1 if j < l else -1) % 2 ** 64), 1 if j < l else q - 1, s.cached(p[j, l], size, label)) for p in pairs for l in O if l != j])

    def cached(s, key, size, label):
        if (key, label) not in s.known: s.known[key, label] = s.draw(size, key, *label)
        return s.known[key, label]

    def refresh(s, O, L, adv=None):
        """New places on L, with new keys. The machines in O hold both places."""
        do = lambda name, v, *more: adv[name](v, *more) if adv and name in adv else v
        if len(O) < 2 * s.f + 1 and "panel" not in s.drop: raise Stopped("request")
        old, s.epoch = s.pair, s.epoch + 1
        new, n, one = s.run_keys(), s.size(), s.size(1)
        if adv and "runs" in adv and "own runs" in s.drop: new = old      # the request names the old run in both lists
        pi = H("move", s.kid, s.epoch, O, L, s.rng.bytes(16))
        log = s.log = Box(old=old, new=new, O=O, store=s.store)
        g0 = b"" if "F0" in s.drop else s.batch(O, [old] + [new] * ("both MACs" not in s.drop), H(pi, "old"), [0, 0, 0], do, "F0", s.store)[1]
        x, g = s.batch(L, [new], H(pi, "new"), [a + 2 * b for a, b in zip(n, one)], do, "form")
        rho, beta, mu = ({j: [y[a:b] for y, a, b in zip(x[j], lo, hi)] for j in L} for lo, hi in (([0] * 3, n), (n, np.add(n, one)), (np.add(n, one), [None] * 3)))
        both, g = [old] * ("old pads" not in s.drop) + [new] * ("new pads" not in s.drop), H(g0, g)
        wr, wq = s.wt(O, [-1], True)[0], s.wt(O, [-1], False)[0]
        log.rho, log.beta, log.label, log.w = rho, beta, ("shift", g), dict(zip(O, zip(wr, wq)))
        log.m = {j: s.plus(s.times(*log.w[j], s.plus(s.store[j], rho[j], -1)), s.pads(j, O, both, n, *log.label)) for j in O}
        log.true = s.total(list(log.m.values()))
        log.shift = shift = do("shift", log.true)
        g = H("shift", g, *shift)
        al = s.alpha(n, g)
        W = {j: s.sum(al, s.plus(s.plus(s.store[j], rho[j], -1), shift, -1)) for j in O}
        term = {j: W[j] if "blind" in s.drop else s.product(beta[j], W[j]) for j in O}
        e = do("e", s.total([s.plus(s.times(*log.w[j], s.plus(term[j], mu[j], -1)), s.pads(j, O, both, one, "blind", g)) for j in O]), al, log)
        log.al, log.e, log.mu = al, e, mu
        g = H("blind", g, *e)
        seen = s.listed("last", mu, L, [new], dict.fromkeys(L, g), do)
        if any(y.any() for v in L for y in s.plus(seen[v][-1], e)): raise Stopped("error")
        s.store, s.pair, s.kid, s.known = {j: s.plus(rho[j], shift) for j in L}, new, H("moved", pi, g), {}
        s.mark, s.ready, s.kits = [{} for _ in range(s.M)], [], []

    def holds(s):
        """Whether all stored points lie on polynomials of degree f whose values are the key."""
        who = list(s.store)
        line = s.line({j: s.store[j] for j in who[:s.f + 1]}, who + [-1])
        key = s.red([s.cut(s.K.s % 2 ** 17), s.cut(s.K.gam), s.K.s[:1280]])
        return all(s.same(line[j], s.store[j]) for j in who) and s.same(line[-1], key)
