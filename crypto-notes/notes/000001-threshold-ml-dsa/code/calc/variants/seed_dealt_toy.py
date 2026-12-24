"""The steps of proofs/seed-engine-dealt.md that differ from the engine on seeds, on real dealings and at the true fields.

Run:  python3 seed_dealt_toy.py

A batch adds numbers of f + 1 owners and of one set on wires of three bits, takes a carry against public digits, multiplies by a carried wire,
lifts a top into Z_16 and proves a product of eight leaves. Residues, ties and tags are not run here. Each move is made under all rules, and most also with one rule dropped. Section 6 runs three moves apart from a batch.

Dealings, pads, the chain, MACs and the check are real, and all parties lie in one state. Keys, seeds of sets and fresh notes are given strings that no move reads, there is no
set-up, salt or Join, and squares open modulo 16. The parties that subtract turn with the dealer, so each party takes whole slices of drawn sources. A false slice is played by
moving the point that it forms. A move reads replies, sums, lists that have left, the points of cheaters and, in section 5, the top, which is public there. The last move runs on values.
"""
import sys
from itertools import product
from math import ceil, isqrt

import numpy as np

from _seed_dealt import B, Z, H, solve, wedge

N, bad = 2, []
ONE, P = np.ones((N, 3), np.int64), lambda R: (lambda c, v: v @ R.mat(c))
key = lambda G: repr(sorted(G))
whole = lambda a, k: a.reshape(len(a), -1, 52, 5).transpose(0, 1, 3, 2) if k == 2 else a.reshape(len(a), -1, 260, 5).transpose(0, 1, 3, 2).reshape(len(a), -1, 5, 5, 52)


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds:
        bad.append(name)


def blocks(n): return [max(2, ceil(n / 8)), 8] if n > 8 else [n]


def spread(R, V, b):
    """The values of a vector of blocks at the nodes 0 .. 2b - 2."""
    V = V.reshape((b, -1) + V.shape[1:])
    return list(V) + [sum(R.sl(R.weight(m, i, range(b)), V[i]) for i in range(b)) % R.mod for m in range(b, 2 * b - 1)]


def fold(R, V, b, w): return R.lm(w[:, None, None], V.reshape((b, -1) + V.shape[1:]), 0)


class Run:
    def __init__(s, M, f, g, C=(), drop=(), tree=True, tag=0, **adv):
        s.M, s.f, s.g, s.C, s.drop, s.adv, s.rid = M, f, g, set(C), set(drop), adv, H("rid", M, f, g, tag, size=64)
        s.all, s.r, s.src, s.w, s.read, s.U, s.rows, s.tau, s.left = range(M), 1, [], {}, {}, {}, [], {}, []
        s.alive, s.dg, s.good = set(s.all), [H("chain", 1, s.rid, size=64)] * M, [j for j in s.all if j not in s.C]
        s.own, s.set = list(range(f + 1)), tuple(range(1, f + 1))
        for p in s.own:
            s.deal(B, "num%d" % p, "wire", 6 * N, p)
        for R, name, dom, n, p in [(B, "mask", "wire", (5 * f + 7) * N, None), (B, "lf", "wire", N, None), (Z, "rho", "wire", 4 * N, None), (Z, "b0", "ker", 260, None),
                                   (B, "wit", "all", 1, 0), (B, "tm", "all", 52 * 12, 0)] + [(R, n + str(R.mod), "all", k, None) for R in (B, Z) for n, k in (("b", 52), ("xy", 520), ("lm", 52 * 28))]:
            s.deal(R, name, dom, n, p)
        s.car = wedge(B, M, f, 2, 0, N, key, "older")[0]
        s.car = (s.car - B.value(s.car, range(f + 1), 0, P(B)) @ B.off["wire"]) % 2
        s.seed = {j: H("seed", s.rid) for j in s.all if j not in s.set}
        s.hook("slices")
        s.program(tree)

    def hook(s, name, *a): return s.adv[name](s, *a) if name in s.adv else None
    def val(s, R, w, who=None, scale=None): return R.value(w, who or s.good[:s.f + 1], 0, scale or P(R))
    def out(s, R, w, who=None): return s.val(R, w, who) @ R.OUT % R.mod
    def panel(s, i, n): return [(i + k) % s.M for k in range(n)]

    def deal(s, R, name, dom, n, p):
        def one(d, n):
            pts, cut, s.U[name] = wedge(R, s.M, s.f, s.g, d, n, key, (s.rid, name))
            off = R.value(pts, range(s.f + 1), 0, P(R)) @ R.off[dom] % R.mod
            return (pts - off) % R.mod, (cut + off) % R.mod
        if p is not None:
            s.w[name], s.read[name] = one(p, n)
            s.read[name] = (p, s.read[name], s.read[name].copy())
        else:
            out, grp = s.M - s.f, dom != "all" and "field weights" not in s.drop
            got = [one(d, 5 * ceil(n / out / 5))[0].reshape(s.M, -1, 5, 5) for d in s.all]
            mats = lambda o: [R.mat(R.power(R.at(d + 1), o, R.mul, R.one)) for d in s.all]
            s.w[name] = np.concatenate([sum(np.einsum("ab,jgbx->jgax", m, x) if grp else x @ m for m, x in zip(mats(o), got)) % R.mod for o in range(out)], 1).reshape(s.M, -1, 5)[:, :n]
        s.src.append((R, name, dom))

    def step(s, places=(), notes=None):
        """One round: padded terms, sums, replies, chain. A place is (name, ring, panel, term of j)."""
        s.r += 1
        reply = dict(notes or {})
        for name, R, pan, term in places:
            tot = 0
            for j in pan:
                t = term(j, R.weight(0, j + 1, [i + 1 for i in pan]))
                pad = sum((1 if j < l else -1) * R.rnd(t.shape, key((j, l)), "pad", s.r, s.dg[l if j in s.C else j], name) for l in pan if l != j)
                tot = tot + (t + pad if j in s.alive else R.rnd(t.shape, "none", j, name))
            reply[name] = s.tau[name] = tot % R.mod
        got = [dict(reply) for _ in s.all]
        s.hook("reply", got)
        for j in s.all:
            if notes and j in notes and got[j][j] != notes[j] and j not in s.C:
                s.alive.discard(j)
            s.dg[j] = H("chain", s.r, s.dg[j], *[got[j][k] for k in reply], size=64)
        return {k: np.array([x[k] for x in got]) for k in reply if k not in (notes or {})}

    def macs(s, rule, sent, seen):
        for v in [v for v in s.good if v in s.alive and rule not in s.drop]:
            mac = lambda j, lab: int.from_bytes(H(key((j, v)), rule, j, v, *lab), "little")
            x = 0
            for j in s.good:
                if j != v:
                    x ^= mac(j, seen(j, v)) ^ (mac(j, sent(j, v)) if j in s.was else 0)
            if x:
                s.alive.discard(v)

    def weights(s, R, dg, n, label):
        k = isqrt(n) + 1
        a, b = R.rnd((k, 1, 5, 52), dg, label, 0), R.rnd((k, 5, 52), dg, label, 1)
        return R.lm(a, b).reshape(-1, 5, 52)[:n]

    def combo(s, R, dg):
        x = np.concatenate([s.w[n] for Q, n, _ in s.src if Q is R and n != "b%d" % R.mod and n + " form" not in s.drop], 1)
        om = s.weights(R, dg, x.shape[1], "form")
        return om, (whole(s.w["b%d" % R.mod], 2)[:, 0] + np.einsum("jnab,nat->jbt", R.mul(np.eye(5, dtype=np.int64), x[:, :, None]), om)) % R.mod

    def lists(s, rule, pts, dg):
        """pts[j]: the points that j lists. Gives what each party was shown."""
        s.was = set(s.alive)
        s.left.append((rule, sorted(s.was - s.C)))
        shown = {v: [pts[j] for j in s.all] for v in s.all}
        s.hook(rule, shown)
        s.macs(rule, lambda j, v: (dg[j], *pts[j]), lambda j, v: (dg[v], *shown[v][j]))
        s.alive -= {v for v in s.good if not s.was >= set(s.good) or any((a != b).any() for a, b in zip(shown[v][v], pts[v]))}
        return shown

    def side(s):
        """The steps beside the program: notes are in round 2, the first echo in round 3 and the test of form in round 4."""
        if s.r == 2:
            s.g2 = list(s.dg)
        if s.r == 3:
            s.was = set(s.alive)
            both = lambda j, v, i: [s.seed[i]] if j in s.seed and v in s.seed and "seeds in words" not in s.drop else []
            words = lambda j, v, k: [x[k][v] for x in s.read.values() if x[0] == j and "words" not in s.drop]
            s.macs("first echo", lambda j, v: (s.g2[j], *words(j, v, 1), *both(j, v, j)), lambda j, v: (s.g2[v], *words(j, v, 2), *both(j, v, v)))
        if s.r == 4 and "test of form" not in s.drop:
            ys = {d: [s.combo(R, d)[1] for R in (B, Z)] for d in set(s.g2)}
            s.y = [[y[j] for y in ys[s.g2[j]]] for j in s.all]
            shown = s.lists("form lists", s.y, s.prev)
            s.alive -= {v for v in s.good if not all(R.fits([x[i] for x in shown[v]], s.f, R.sl) for i, R in enumerate((B, Z)))}
            s.form, s.dg = sorted(s.alive - s.C), [H(s.dg[v], *[x for y in shown[v] for x in y], size=64) for v in s.all]

    def places(s, spec, notes=None):
        """spec: name -> (ring, products, linear terms, mask). Gives the new wires and the replies."""
        def term(R, prods, lins, mask):
            def f(j, L):
                t = sum(a * (R.mul(L, R.mul(x[j], y[j])) @ R.OUT) for a, x, y in prods) + sum(a * (R.mul(L, w[j]) @ R.OUT) for a, w in lins)
                return (t - (R.mul(L, mask[j]) @ R.OUT if mask is not None else 0)) % R.mod
            return f
        s.prev = list(s.dg)
        e = s.step([(k, v[0], s.panel(i + 1, 2 * s.f + 1 if v[1] else s.f + 1), term(*v)) for i, (k, v) in enumerate(spec.items())], notes)
        for k, (R, prods, lins, mask) in spec.items():
            more = [(-ONE, mask)] if mask is not None else []
            if k not in s.drop:
                s.rows.append((R, R.theta, prods, lins + more, e[k], k))
            if "rows on whole products" in s.drop and k[0] == "c":
                s.rows.append((R, R.ann["wire"], [(a[:, :2], x, y) for a, x, y in prods], [], 0 * e[k][..., :2], k))
        s.side()
        return {k: (v[3] + e[k] @ v[0].IN) % v[0].mod for k, v in spec.items() if v[3] is not None}, e

    def program(s, tree):
        w, masks = s.w, iter(s.w["mask"].reshape(s.M, -1, N, 5).transpose(1, 0, 2, 3))
        nums = [list(w["num%d" % p].reshape(s.M, 6, N, 5).transpose(1, 0, 2, 3)) for p in s.own]
        phi = [B.weight(j + 1, 0, [0] + [u + 1 for u in s.set]) for j in s.all]
        nums.append([np.array([B.mul(B.rnd((N, 3), s.seed.get(j, 0), i) @ B.IN % 2, phi[j]) for j in s.all]) for i in range(6)])
        s.nums, acc = nums, nums[0]
        for k, y in enumerate(nums[1:]):
            c, new = 0 * acc[0], []
            for i in range(6):
                new.append((acc[i] + y[i] + c) % 2)
                if i < 5:
                    notes = {j: H("fresh", s.rid, j) for j in s.all} if s.r == 1 and "notes" not in s.drop else None
                    c = s.places({"c%d%d" % (k, i): (B, [(ONE, (acc[i] + c) % 2, (y[i] + c) % 2)], [(ONE, c)], next(masks))}, notes)[0]["c%d%d" % (k, i)]
            acc = new
        rho = w["rho"].reshape(s.M, 4, N, 5).transpose(1, 0, 2, 3)
        spec = {"and": (B, [(ONE, w["lf"], s.car)], [], next(masks)), "m01": (B, [(ONE, acc[0], acc[1])], [], next(masks))}
        spec.update({"sq%d" % t: (Z, [(ONE, rho[t], rho[t])], [(ONE, rho[t])], None) for t in range(4)})
        new, sq = s.places(spec)
        s.alive -= {j for j in s.good if any((sq["sq%d" % t][j] & 1).any() for t in range(4))}
        J = s.J = B.rnd((3, N, 3), s.rid, "J")
        g1 = [(J[0] * J[1], acc[0]), (J[1], acc[1]), (J[0], new["m01"])]        # the carry out of two digits, on the kept monomials
        spec = {"t%d" % t: (B, [], [(ONE, acc[3 + t])], rho[t] % 2) for t in range(3)}
        spec["t3"] = (B, [(a, acc[2], x) for a, x in g1], [(J[2], acc[2])] + [(a * J[2], x) for a, x in g1], rho[3] % 2)
        _, e = s.places(spec)
        s.acc, s.rho, s.top, s.fac, s.con = acc, rho, new["and"], [], 0
        for t, wt in enumerate((1, 2, 4, 1)):
            v, ee = sq["sq%d" % t][s.good[0]], e["t%d" % t][s.good[0]]
            root = np.array([next((x for x in range(0, 16, 2) if (x * x + x - y) % 16 == 0), 0) for y in v.ravel()]).reshape(N, 3)
            a = wt * (1 - 2 * ee) * np.vectorize(lambda x: pow(int(x), -1, 16))((-1 - 2 * root) % 16) % 16
            s.fac, s.con = s.fac + [(a, root, ee)], (s.con + wt * ee - a * root) % 16
        s.whole = s.tree() if tree else None
        s.close()

    def tree(s):
        """Party 0 proves the product of eight leaves, on three lanes of a wire and five bits of a witness."""
        th, ws = np.r_[B.theta, B.dual], [s.nums[0][0][:, 0]] * 3 + [s.w["wit"][:, 0]] * 5
        a, one, tm, h = B.rnd((8, 5, 52), s.dg[0], "leaf"), B.up(B.one), whole(s.w["tm"], 2), [s.dg[0]]
        beta = [B.mul(t, s.val(B, x)) @ B.tr % 2 for t, x in zip(th, ws)]
        V = [np.array([(one + b * (x + one)) % 2 for b, x in zip(beta, a)])]
        while len(V[0]) > 1:
            V.insert(0, B.lm(V[0][0::2], V[0][1::2]))
        root = (V[0][0] + ("root" in s.adv) * one) % 2
        c, r, rows, at, sent = np.array([root] * s.M), [], [], iter(range(12)), {0: root.tobytes()}
        eq = lambda r: np.array([one]) if not r else np.concatenate([B.lm(eq(r[1:]), (one + r[0]) % 2), B.lm(eq(r[1:]), r[0])])

        def enter(*m):
            idx = [next(at) for _ in m]
            e = [(x + B.value(tm[:, i], range(s.f + 1), 0, B.sl)) % 2 for i, x in zip(idx, m)]
            h.append(H("link", h[-1], root, *e, size=64))
            sent[0] += b"".join(x.tobytes() for x in e)
            return [(tm[:, i] + x) % 2 for i, x in zip(idx, e)], B.rnd((5, 52), h[-1], "coin")
        for k in range(3):
            L, Rr, pt = V[k + 1][0::2], V[k + 1][1::2], []
            for i in range(k):
                n, q = len(L) // 2, eq(r[i + 1:])
                dl, dr = (L[:n] + L[n:]) % 2, (Rr[:n] + Rr[n:]) % 2
                (t1, t2), z = enter(B.lm(q, (B.lm(L[:n], dr) + B.lm(dl, Rr[:n])) % 2, 0), B.lm(q, B.lm(dl, dr), 0))
                c = (c + B.lm(r[i], (t1 + t2) % 2) + B.lm(z, t1) + B.lm(B.lm(z, z), t2)) % 2
                L, Rr, pt = (L[:n] + B.lm(z, dl)) % 2, (Rr[:n] + B.lm(z, dr)) % 2, pt + [z]
            (A, Bb), z = enter(L[0], Rr[0])
            rows.append((A, Bb, c))
            c, r = (A + B.lm(z, (A + Bb) % 2)) % 2, pt + [z]
        s.step(notes=sent)
        return rows, c, B.lm(eq(r), (a + one) % 2), th, ws

    def vectors(s, R, j, dg):
        rows = [x for x in s.rows if x[0] is R]
        rows += [(R, R.ann[d], [], [(np.ones((s.w[n].shape[1], len(R.ann[d])), np.int64), s.w[n])], None, n) for Q, n, d in s.src if Q is R and d != "all" and n + " rows" not in s.drop]
        om = s.weights(R, dg, sum((x[2] + x[3])[0][0].size for x in rows) + 4, "rows")
        X, Y, lin, Zz, at, s.known = [], [], 0, 0, 4, 0
        for _, th, prods, lins, e, name in rows:
            n, k = (prods + lins)[0][0].shape
            o, at = om[at:at + n * k].reshape(n, k, 5, 52), at + n * k
            for a, x, y in prods:
                X.append(R.sw(x[j], np.einsum("isxt,is,sp->ipxt", o, a, th) % R.mod))
                Y.append(R.right(y[j]))
            lin = lin + sum(np.einsum("isxt,is,isp->pxt", o, a, R.mul(th, w[j][:, None])) for a, w in lins)
            if e is not None:
                Zz, s.known = Zz + np.einsum("isxt,is->xt", o, e[j]), s.known + np.einsum("isxt,is->xt", o, s.tau[name][:, :k] - e[j])
        if R is B and s.whole:
            tr, c, coef, th, ws = s.whole
            for i, (A, Bb, cc) in enumerate(tr):
                X, Y, Zz = X + [R.lm(R.eps, R.lm(om[i], A[j]))[None]], Y + [R.lm(R.eps, Bb[j])[None]], Zz + R.lm(om[i], cc[j])
            lin = lin + np.einsum("ixt,ip->pxt", R.lm(om[3], coef), np.array([R.mul(t, x[j]) for t, x in zip(th, ws)]))
            Zz = Zz + R.lm(om[3], (c[j] + R.up(R.one)) % 2)
        xy = whole(s.w["xy%d" % R.mod], 3)[j]
        X = np.concatenate(X + [lin[None] % R.mod, xy[:1], 0 * xy[:1]])
        Y = np.concatenate(Y + [R.right(R.one)[None], 0 * xy[:1], xy[1:] * ("y0" not in s.drop)])
        pad = np.zeros((int(np.prod(blocks(len(X)))) - len(X), 5, 5, 52), np.int64)
        return np.r_[X, pad], np.r_[Y, pad], Zz % R.mod, len(X)

    def close(s):
        rings = [R for R in (B, Z) if any(x[0] is R for x in s.rows)]
        st = {R: [list(s.vectors(R, j, s.dg[j])) for j in s.all] for R in rings}
        s.start, s.batch = {R: [x[:2] for x in st[R]] for R in rings}, list(s.dg)
        s.bl, s.coins = {R: blocks(st[R][0][3]) for R in rings}, {R: [] for R in rings}
        for lv in range(2):
            now, G = [R for R in rings if lv < len(s.bl[R])], {}
            mu = {R: whole(s.w["lm%d" % R.mod], 2)[:, 14 * lv:14 * lv + 2 * s.bl[R][lv] - 2] for R in now}
            for R in now:
                b = s.bl[R][lv]
                G[R] = [np.array([R.big(x, y, 3, 0) for x, y in list(zip(spread(R, X, b), spread(R, Y, b)))[1:]]) for X, Y, *_ in st[R]]
            e = s.step([("lv%d%d" % (lv, R.mod), R, s.panel(lv, 2 * s.f + 1), (lambda R: lambda j, L: (R.T(R.sw(L, G[R][j])) - R.sl(L, mu[R][j])) % R.mod)(R)) for R in now])
            for R in now:
                b, ws = s.bl[R][lv], {}
                for d in set(s.dg):
                    z = R.rnd((5, 52), d, "zeta")
                    ws[d] = R.basis(b, z), R.basis(2 * b - 1, z)
                s.coins[R].append([ws[d] for d in s.dg])
                for j in s.all:
                    g = (mu[R][j] + e["lv%d%d" % (lv, R.mod)][j]) % R.mod
                    g = np.r_[((st[R][j][2] - g[:b - 1].sum(0)) % R.mod)[None], g]
                    st[R][j][:3] = fold(R, st[R][j][0], b, ws[s.dg[j]][0]), fold(R, st[R][j][1], b, ws[s.dg[j]][0]), R.lm(ws[s.dg[j]][1], g, 0)
        s.was = set(s.alive)
        s.macs("second echo", lambda j, v: (s.dg[j],), lambda j, v: (s.dg[v],))
        s.last = [[x for R in rings for x in (st[R][j][0][0], st[R][j][1][0], st[R][j][2])] for j in s.all]
        shown = s.lists("last lists", s.last, s.dg)
        for v in [v for v in s.good if v in s.alive]:
            for i, R in enumerate(rings):
                L = [[x[3 * i + k] for x in shown[v]] for k in range(3)]
                x, y, z = (R.value(a, range(s.f + 1), 0, sc) for a, sc in zip(L, (R.sw, R.sw, R.sl)))
                if not (all(R.fits(a, s.f, sc) for a, sc in zip(L, (R.sw, R.sw, R.sl))) and (R.T(R.big(x, y, 3)) == z).all()):
                    s.alive.discard(v)
        s.passed = sorted(s.alive - s.C)

    def number(s, ws): return sum(s.out(B, w) << i for i, w in enumerate(ws))

    def true(s, nums=None):
        """Are the sum, the product, the carry and the lifted top those of the owners' numbers?"""
        total = sum(nums or [s.number(x) for x in s.nums]) % 64
        carry, both = ((total & 7) + sum(s.J[i] << i for i in range(3))) >> 3, s.out(B, s.w["lf"]) * s.out(B, s.car)
        s.W = (s.con + sum(a * s.out(Z, r) for (a, _, _), r in zip(s.fac, s.rho)) + 8 * s.out(B, s.top)) % 16
        s.carry = carry
        return (s.number(s.acc) == total).all() and (s.W == ((total >> 3) + 8 * both + carry) % 16).all()


def vanish(R, at, x, v): return R.mul(R.weight(x, 0, [0] + [i + 1 for i in at]), v)      # v at 0, and zero on the parties 'at'
def read(r, R, pts, j, scale): return R.value(pts, sorted(r.C) + [j], 0, scale)            # what the cheaters' points and one more give
def twin(name, rule, alone): check("%s | all rules: %s | twin: %s" % (name, rule[0], alone[0]), rule[1] and alone[1])
def refused(r): return "no honest party passes", not r.passed
def false(r, nums=None): return "all %d pass, with a false output" % len(r.passed), r.passed == r.good and not r.true(nums)


def flip(name, by=1):
    def f(s, got):
        for g in got:
            if name in g:
                g[name] = g[name].copy()
                g[name].flat[0] = (g[name].flat[0] + by) % (16 if by > 1 else 2)
    return f


print("1. Honest runs (M, f, size of groups, cheaters)")
for c in ((3, 1, 2, ()), (4, 1, 3, (2,)), (5, 2, 2, (1, 3)), (5, 2, 3, ()), (6, 2, 2, (0,)), (7, 2, 3, (0, 5)), (7, 3, 3, (1, 2, 6))):
    r = Run(*c)
    check("%s: all pass, and sum, product, carry in one place and lifted top are true" % (c,), r.passed == r.good and r.true())
check("control: weights of the field on wires leave the image, and an honest run fails", not Run(5, 2, 2, drop=["field weights"]).passed)
check("control: rows on the whole product in place of its traces fail an honest run", not Run(5, 2, 2, drop=["rows on whole products"]).passed)

print("\n2. False replies")
twin("a false carry", refused(Run(5, 2, 2, (1, 3), reply=flip("c02"))), false(Run(5, 2, 2, (1, 3), ["c02"], reply=flip("c02"))))
twin("a false carry against public digits", refused(Run(5, 2, 3, (1, 3), reply=flip("t3"))), false(Run(5, 2, 3, (1, 3), ["t3"], reply=flip("t3"))))
twin("a false lifted square", refused(Run(5, 2, 2, (1, 3), reply=flip("sq3", 2))), false(Run(5, 2, 2, (1, 3), ["sq3"], reply=flip("sq3", 2))))
check("a false trace at a level, on bits and on the ring, and a false product of leaves are refused",
      not any(Run(5, 2, 2, (0, 3), **k).passed for k in (dict(reply=flip("lv02")), dict(reply=flip("lv12")), dict(reply=flip("lv116", 8)), dict(root=1))))


def mend(s, shown):
    D = (B.T(B.big(*(s.val(B, [x[k] for x in s.last], scale=B.sw) for k in (0, 1)), 3)) + s.val(B, [x[2] for x in s.last], scale=B.sl)) % 2
    for v in s.good:
        shown[v] = [x[:2] + [(x[2] + B.sl(B.weight(j + 1, 0, [0, v + 1]), D)) % 2] + x[3:] for j, x in enumerate(shown[v])]


twin("a false carry, and last lists bent through each party's own point", refused(Run(5, 2, 2, (1, 3), reply=flip("c02"), **{"last lists": mend})),
     false(Run(5, 2, 2, (1, 3), ["last lists"], reply=flip("c02"), **{"last lists": mend})))

print("\n3. False points")
before = []


def shift(s):
    """Digit 4 (of 0 to 5) of honest owner 0 moves by a polynomial that fits. Only one honest party reads a false slice."""
    before[:] = [sum((s.val(B, s.w["num%d" % p][:, i * N:i * N + N]) @ B.OUT % 2) << i for i in range(6)) for p in s.own]
    u = s.U["num0"][0]
    for j in s.all:
        d = vanish(B, [0, next(o for o in s.good if o not in (0, u))], j + 1, B.IN[0])
        s.w["num0"][j, 4 * N] = (s.w["num0"][j, 4 * N] + d) % 2
        s.read["num0"][2][j, 4 * N] = (s.read["num0"][2][j, 4 * N] + d) % 2


r = Run(5, 2, 2, (2, 3), ["words"], slices=shift)
twin("an owned digit shifted by a polynomial that fits", refused(Run(5, 2, 2, (2, 3), slices=shift)), false(r, before + [r.number(r.nums[-1])]))
r = Run(5, 2, 2, (2, 3), ["first echo"], slices=shift)
check("the same move passes with no first echo at all", false(r, before + [r.number(r.nums[-1])])[1])


def off(s): s.w["num1"][:, N] = (s.w["num1"][:, N] + B.rest[0]) % 2


twin("a cheater's wire off the image", refused(Run(5, 2, 2, (1, 3), slices=off)), false(Run(5, 2, 2, (1, 3), ["num%d rows" % p for p in range(3)], slices=off)))


def inside(s):
    """A drawn wire moves inside its domain by a polynomial that fits. One honest party reads a false slice."""
    before[:] = [s.out(B, s.w["lf"])]
    for j in s.all:
        s.w["lf"][j] = (s.w["lf"][j] + vanish(B, [2, 4], j + 1, B.IN[0])) % 2


r = Run(5, 2, 2, (1, 3), slices=inside)
check("a drawn wire moved inside its domain passes under all rules, with true outputs on the value plus the known amount",
      r.passed == r.good and r.true() and ((r.out(B, r.w["lf"]) + before[0]) % 2 == [1, 0, 0]).all())


def two_seeds(s): s.seed[3] = H("another seed")


r, t = Run(5, 2, 2, (0,), slices=two_seeds), Run(5, 2, 2, (0,), ["seeds in words"], slices=two_seeds)
twin("a maker gives two seeds", ("no list of all honest points leaves", len(r.left[0][1]) < 4 and not r.left[1][1]), ("last lists leave on points that do not fit", t.left[1][1] == t.good and (B.value([x[1] for x in t.last], [1, 2, 3], 5, B.sw) != t.last[4][1]).any()))
J0, DELTA = 0, B.inv(B.mul(B.weight(0, 1, [1, 2, 3, 4, 5]), B.weight(1, 0, [0, 3, 5])))      # chosen so that each lane shows


def point(s): s.w["lf"][J0] = (s.w["lf"][J0] + DELTA) % 2


def ahead(s):
    """The coordinator fixes the reply of round 2, computes the coin, and cancels the false point in the blind."""
    point(s)
    notes = [] if "notes" in s.drop else [b"guess"] * s.M
    om = s.combo(B, H("chain", 2, s.dg[0], *notes, 0 * ONE, size=64))[0]
    at = sum(s.w[n].shape[1] for _, n, _ in s.src[:[n for _, n, _ in s.src].index("lf")])
    s.w["b2"][J0] = (s.w["b2"][J0] + B.sl(DELTA, om[at:at + N].sum(0)).T) % 2


def zero(s, got):
    for g in got:
        if s.r == 2:
            g["c00"] = 0 * ONE


def steal(r, point=point, count=False):
    """From the last lists, solve for the right factors of all products, and compare the carried wire."""
    X0, Y0 = r.start[B][J0]
    point(r)
    dX, others = (X0 + r.vectors(B, J0, r.batch[J0])[0]) % 2, [j for j in r.all if j != J0][:r.f + 1]      # dX reads only the false amount and public weights

    wide = []
    for lv, b in enumerate(r.bl[B]):
        pan = r.panel(lv, 2 * r.f + 1)
        wide.append(B.sw(B.weight(0, J0 + 1, [i + 1 for i in pan]), np.array(spread(B, dX, b)[1:])) * (J0 in pan))
        dX = fold(B, dX, b, r.coins[B][lv][J0][0])

    def sim(Y, D):
        for lv, b in enumerate(r.bl[B]):
            (w1, w2), use = r.coins[B][lv][J0], wide[lv].any((0, 2, 3, 4))
            ex = B.T(B.big(wide[lv][:, use], np.array(spread(B, Y, b)[1:])[:, use], 3, 1))
            D, Y = (B.lm(w2[1:], ex, 0) + B.lm(w2[0], (D + ex[:b - 1].sum(0)) % 2)) % 2, fold(B, Y, b, w1)
        return Y[0], D
    n = r.vectors(B, J0, r.batch[J0])[3] - 3
    unit = lambda i, v: np.array([v if k == i else 0 * v for k in range(len(Y0))])
    u = B.linv(sim(unit(n + 2, B.right(B.one)), 0 * B.up(B.one))[0][0])
    free = lambda Y, D, seen=0: (lambda y, d: (d + sim(unit(n + 2, B.lm(u, (y + seen) % 2)), 0 * d)[1]) % 2)(*sim(Y, D))
    known = sum(B.sw(B.weight(J0 + 1, c + 1, [0] + [i + 1 for i in r.C]), r.start[B][c][1]) for c in r.C) % 2
    known[n], known[n + 2] = B.right(B.one), 0
    seen = (B.T(B.big(*(B.value([x[k] for x in r.last], others, 0, B.sw) for k in (0, 1)), 3)) + B.value([x[2] for x in r.last], others, 0, B.sl)) % 2
    A = [free(unit(i, B.right(vanish(B, r.C, J0 + 1, B.IN[s]))), 0 * seen).ravel() for i in range(n) for s in range(3)]
    x, sure = solve(A, (seen + free(known, r.known % 2, r.last[J0][1])).ravel() % 2)
    sure = sure if r.left[-1][1] == r.good else []      # the move needs the lists of all honest parties
    if count:
        true = (r.val(B, [y for _, y in r.start[B]], scale=B.sw)[:n, :, 0, 0] @ B.OUT % 2).ravel()
        return "the last lists fix %d of %d bits of right factors" % (len(sure), len(true)), len(sure) > 0 and all(x[i] == true[i] for i in sure)
    at = 3 * N * 5 * (r.f + 1)
    got = [i for i in range(at, at + 3 * N) if i in sure and x[i] == r.out(B, r.car).ravel()[i - at]]
    return "the last lists give %d of %d bits of the carried wire" % (len(got), 3 * N), len(got) == 3 * N


none = lambda r, k: ("no last list leaves", not r.left[-1][1])
twin("a point off its polynomial, six parties", none(Run(6, 2, 2, (2, 4), tree=False, slices=point), 1), steal(Run(6, 2, 2, (2, 4), ["test of form"], tree=False, slices=point)))
t = Run(6, 2, 2, (2, 4), ["notes"], tree=False, slices=ahead, reply=zero)
twin("the same, with the coin of the test computed ahead", none(Run(6, 2, 2, (2, 4), tree=False, slices=ahead, reply=zero), 1), (lambda x: (x[0] + ", after the test has passed", x[1] and t.form == t.good))(steal(t)))



def mask_off(s): s.w["mask"][:, 2 * N] = (s.w["mask"][:, 2 * N] + B.rest[0]) % 2
def point0(s): s.w["xy2"][J0, :3] = (s.w["xy2"][J0, :3] + B.mul(DELTA, B.theta)) % 2


twin("nobody corrupt, a mask of a carry off the image", refused(Run(5, 2, 2, tree=False, slices=mask_off)), false(Run(5, 2, 2, (), ["mask rows"], tree=False, slices=mask_off)))
twin("a false point of x_0, six parties", none(Run(6, 2, 2, (2, 4), tree=False, slices=point0), 1), steal(Run(6, 2, 2, (2, 4), ["xy2 form"], tree=False, slices=point0), point0, True))

print("\n4. Split views and masks")


def split(at, name):
    def f(s, got):
        if (s.r == 2 and at == 2) or (at > 2 and name in got[0]):
            got[4][name] = b"other" if at == 2 else (got[4][name] + 1) % 2
    return f


r, t = Run(5, 2, 2, (1, 3), reply=split(2, 1)), Run(5, 2, 2, (1, 3), ["first echo"], reply=split(2, 1))
x = np.concatenate([t.w[n] for Q, n, _ in t.src if Q is B and n != "b2"], 1)
seen = sum(read(t, B, {**dict(enumerate(t.combo(B, t.g2[j])[1])), j: t.y[j][0]}, j, B.sl) for j in (0, 4)) % 2
form = B.sl(t.val(B, x), (t.combo(B, t.g2[0])[0] + t.combo(B, t.g2[4])[0]) % 2).sum(0) % 2
twin("two coins for the test of form", ("no list leaves", not r.left[0][1]), ("two lists give a sum without b_y, which still holds x_0, y_0 and other masks that nothing reads, since all stop", t.left[0][1] == t.good and (seen == form).all() and form.any() and not t.form))
r, t = Run(5, 2, 2, (1, 3), reply=split(3, "lv12")), Run(5, 2, 2, (1, 3), ["second echo"], reply=split(3, "lv12"))
n = t.vectors(B, 0, t.batch[0])[3] - 2


def folded(X, j):
    for lv, b in enumerate(t.bl[B]):
        X = fold(B, X, b, t.coins[B][lv][j][0])
    return X[0]


vals = t.val(B, [a for a, _ in t.start[B]], scale=B.sw)
u = {j: folded(np.array([B.right(B.one) * (i == n) for i in range(len(vals))]), j)[0] for j in (0, 4)}
seen = sum(B.lm(u[4 - j], read(t, B, {**{c: folded(t.start[B][c][0], j) for c in t.C}, j: t.last[j][0]}, j, B.sw)) for j in (0, 4)) % 2
vals[n] = 0
form = sum(B.lm(u[4 - j], folded(vals, j)) for j in (0, 4)) % 2
twin("two coins at the last level", ("no last list leaves", not r.left[1][1]), ("two lists give a form in the left factors with no mask", t.left[1][1] == t.good and (seen == form).all() and form.any()))


def right(r):
    n, size = r.vectors(B, 0, r.batch[0])[3] - 3, len(r.start[B][0][1])
    def f(Y):
        for lv, b in enumerate(r.bl[B]):
            Y = fold(B, Y, b, r.coins[B][lv][0][0])
        return Y[0].ravel()
    unit = lambda i, v: np.array([B.right(v) * (k == i) for k in range(size)])
    x, _ = solve([f(unit(i, B.IN[s])) for i in range(n) for s in range(3)], (r.val(B, [x[1] for x in r.last], scale=B.sw).ravel() + f(unit(n, B.one))) % 2)
    true = (r.val(B, [y for _, y in r.start[B]], scale=B.sw)[:n, :, 0, 0] @ B.OUT % 2).ravel()
    return int((x == true).sum()), len(true)


a, b = right(Run(5, 2, 2, (1, 3), tree=False)), right(Run(5, 2, 2, (1, 3), ["y0"], tree=False))
twin("the mask y0", ("%d of %d bits of right factors guessed" % a, a[0] < 0.7 * a[1]), ("%d of %d read" % b, b[0] == b[1]))

print("\n5. The ring")
v = np.array(list(product(range(16), repeat=3)))
good = True
for i in range(40):
    a = Z.rnd((5,), "a", i)
    w = (v @ Z.IN + a) % 16
    shown = ((Z.mul(w, w) + w) @ Z.OUT - (Z.mul(a, a) + a) @ Z.OUT) % 16
    good &= not (shown & 1).any() and len({(*p, *q) for p, q in zip(v & 1, shown)}) == 4096
check("off the domain, a lifted square is one to one from the upper digits onto even triples for each parity (40 offsets, all 4,096 values)", good)
check("control: the cube in place of the square is not", len({(*p, *q) for p, q in zip(v & 1, Z.mul(w, Z.mul(w, w)) @ Z.OUT % 16)}) < 4096)
fit, hits = True, {0: [], 1: []}
for tag in range(4):
    r = Run(5, 2, 2, (1, 3), tree=False, tag=tag)
    r.true()
    chi = Z.rnd((N, 3, 5, 52), r.dg[0], "chi")
    comb = lambda ws, top: (sum(np.einsum("isxt,is,isp->pxt", chi, a, Z.mul(Z.theta, w[:, None])) for (a, _, _), w in zip(r.fac, ws)) + 8 * np.einsum("isxt,isp->pxt", chi, Z.mul(Z.theta, top[:, None]))) % 16
    for blind in (1, 0):
        pts = [(comb([w[j] for w in r.rho], r.top[j]) + blind * whole(r.w["b0"], 3)[j, 0]) % 16 for j in r.all]
        y, claim = Z.value(pts, range(3), 0, Z.sw), lambda W: np.einsum("isxt,is->xt", chi, W - r.con) % 16
        fit &= Z.fits(pts, 2, Z.sw) and (Z.T(y) == claim(r.W)).all() and not (Z.T(y) == claim(r.W + 8 * np.eye(N, 3, dtype=np.int64))).all()
        trace, near = 0, []
        for c in product((0, 1), repeat=3 * N):
            c = np.array(c).reshape(N, 3)
            T = (r.W - c) % 16
            ws = [(root + ((bit + e) & 1) * (-1 - 2 * root)) @ Z.IN % 16 for bit, (_, root, e) in zip((T & 1, T >> 1 & 1, T >> 2 & 1, c), r.fac)]
            g = comb(ws, (T >> 3) @ B.IN % 2)
            trace += (Z.T(g) == Z.T(y)).all()
            near.append((int((g == y).sum()), bool((c == r.carry).all())))
        hits[blind].append((trace, sum(k == y.size for k, _ in near), max(near)[1]))
check("the trace test takes the true top and refuses a false one", fit)
twin("the blind of the trace test, four runs", ("all 64 values of six carries give the trace of the list, and the nearest to the list is a false one", hits[1] == [(64, 0, False)] * 4),
     ("one value gives the list, the true one", hits[0] == [(64, 1, True)] * 4))

print("\n6. Apart from a batch")
run, n = Run.__new__(Run), 131
ahead, later = (run.weights(B, H(x, size=64), 2 * n, "rows").reshape(2 * n, 260) for x in ("g1", "g4"))
A, rk = np.c_[ahead, np.eye(2 * n, dtype=np.int64)].astype(np.uint8), 0
for c in range(260):
    piv = np.flatnonzero(A[rk:, c])
    if len(piv):
        A[[rk, rk + piv[0]]] = A[[rk + piv[0], rk]]
        m = A[:, c].astype(bool)
        m[rk] = False
        A[m] ^= A[rk]
        rk += 1
moved = A[rk, 260:].reshape(n, 2).astype(np.int64)
rows = np.array([[B.mul(t, x) @ B.tr % 2 for t in B.ann["wire"]] for x in moved @ B.rest % 2]).reshape(-1, 1)
twin("wires moved off the image, chosen for the weights of round 1", ("under later weights the sum of the rows is not zero", ((rows * later).sum(0) % 2).any()),
     ("%d of %d moved, and the sum is zero" % (moved.any(1).sum(), n), moved.any() and not ((rows * ahead).sum(0) % 2).any()))


def bare(tag, term):
    """Two outputs hold values of the sets {1, 2} and {1, 3}, and a later step lists bare points of each plus one lasting wire. A wire of a set is zero on its set, so three points of
    the lasting wire show. term: none, or the output is a drawn mask plus the reply of a kept place, or it adds a value owned by party 0, or by party 1, which cheats and knows it whole.
    Gives the bits of the lasting wire that are read right."""
    s, got = Run.__new__(Run), {}
    s.M, s.f, s.g, s.all, s.good, s.drop, s.w, s.src, s.U, s.read, s.rid = 5, 2, 2, range(5), list(range(5)), set(), {}, [], {}, {}, H("lasting", tag)
    s.deal(B, "lasting", "wire", N, None)
    for U in ((1, 2), (1, 3)):
        s.rid = H("rid", tag, U)
        w = np.array([vanish(B, U, j + 1, B.rnd((N, 3), H("seed", s.rid)) @ B.IN % 2) for j in s.all])
        known = 0 * w
        if term == "drawn":
            s.deal(B, "mask", "wire", N, None)
            known = known + (s.out(B, w) + s.out(B, s.w["mask"])) @ B.IN
            w = (s.w["mask"] + known) % 2
        elif term != "none":
            s.deal(B, "own", "wire", N, term)
            w, known = (w + s.w["own"]) % 2, term * s.w["own"]
        listed = (w + s.w["lasting"]) % 2
        got.update({j: (listed[j] + known[j]) % 2 for j in U if j not in got})
    return int((s.out(B, got, list(got)) == s.out(B, s.w["lasting"])).sum())


a, b, c, d = (sum(bare(t, term) for t in range(50)) for term in ("drawn", 0, "none", 1))
twin("bare lists of a lasting wire plus an output", ("%d and %d of 300 bits are guessed, with a drawn term and with one of an honest owner" % (a, b), max(a, b) < 185),
     ("on wires of sets %d of 300 are read with nobody corrupt, and %d beside a term that a cheater owns" % (c, d), c == d == 300))


def read_key(subset, turn=False, n=1 << 18, ch=1 << 14, q=8380417):
    """Openings of blocks less the numbers of the cheaters, gamma(B) - 16 c s2 with one honest dealer at a place. Residues with two preimages point at c s2 modulo 1023.
    With turn, the two dealers of a place go in turn among three holders with one cheater. One place in three then has two honest dealers, and the move leaves it out."""
    rng, lone = np.random.default_rng(7), (np.arange(256) % 3 != 1) | (not turn)

    def deal():
        b = rng.integers(0, 1 << 23, (ch, 256))
        while subset and (small := ((b & 1023) == 1023) & (b != (1 << 23) - 1)).any():
            b[small] = rng.integers(0, 1 << 23, small.sum())
        return b - (b >> 10)
    s, idx, i = rng.integers(-4, 5, 256), np.arange(256)[None, :] - np.arange(256)[:, None], np.arange(256)
    sg = np.where(idx >= 0, 1.0, -1.0)
    mat = lambda v: (sg * v[idx % 256]).astype(np.float32)
    C, T = np.zeros((n, 256), np.int8), np.zeros((n, 256), np.int16)
    for a in range(0, n, ch):
        np.put_along_axis(C[a:a + ch], np.argpartition(rng.random((ch, 256), np.float32), 49, 1)[:, :49], (2 * rng.integers(0, 2, (ch, 49)) - 1).astype(np.int8), 1)
        psi = (deal() + (deal() * ~lone if turn else 0) - 16 * np.rint(C[a:a + ch].astype(np.float32) @ mat(s)).astype(np.int64)) % q
        T[a:a + ch] = ((-psi * pow(16, -1, 1023)) % 1023 + 511) % 1023 - 511
    est, var, k = np.zeros(256), 20 / 3, np.arange(-4, 5)
    for _ in range(5):
        sig2, G, M = max(49 * var, 0.6), np.zeros((256, 256)), mat(est)
        for a in range(0, n, ch):
            c = C[a:a + ch].astype(np.float32)
            r = T[a:a + ch] - c @ M
            G += c.T @ (lone * r * np.exp(-r * r / (2 * sig2), dtype=np.float32))
        m = n * lone.mean()
        gain = m * 49 / 1024 / 2 ** 1.5
        raw, noise = est + np.array([(sg[i, (i + j) % 256] * G[i, (i + j) % 256]).sum() for j in range(256)]) / gain, np.sqrt(m * 49 / 1024 * np.sqrt(np.pi) / 2 * sig2 ** 1.5) / gain
        w = np.exp(-((raw[:, None] - k) ** 2 - ((raw[:, None] - k) ** 2).min(1, keepdims=True)) / (2 * noise ** 2))
        w /= w.sum(1, keepdims=True)
        est = w @ k
        var = float((w @ k ** 2 - est ** 2).mean()) + 0.01
    return int((np.rint(est) == s).sum())


a, b = read_key(True), read_key(False)
twin("larger preimages, 2^18 openings", ("under 60 of 256 coefficients are right", a < 60), ("all 256 are read", b == 256))
a, b = read_key(True, True, 3 << 17), read_key(False, True, 3 << 17)
twin("the same among three with dealers in turn, 1.5 * 2^18 openings", ("under 60 of 256 coefficients are right", a < 60), ("all 256 are read", b == 256))
sys.exit(1 if bad else 0)
