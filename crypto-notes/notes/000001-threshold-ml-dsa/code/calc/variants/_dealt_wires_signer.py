"""The program of a batch in seed_dealt_wires.py, and what a signer keeps at its pass.

A block adds numbers of seven bits of f + 1 owners and of one set. Its three low digits meet the digits of J in one place, and its top has four digits.
The low part of an attempt is a drawn source of its own, in M blocks whose lengths the profile lists.
"""
import numpy as np

from _dealt_wires_party import Preparer, shaped
from _dealt_wires_rings import blocks
from _inputs_kit import H, Refused, rising, step


def small(bits): return bits[:4].all(0)                          # the numbers that an owner must skip
def inside(psi): return not (psi[0, 0] and psi[0, 1])            # the window of the low part
def even_root(v, m): return np.vectorize(lambda y: next((x for x in range(0, m, 2) if (x * x + x - y) % m == 0), 0))(v)
def unit(root): return np.vectorize(lambda x: pow(int(x), -1, 16))((-1 - 2 * root) % 16)


def plan(pro, kind, K):
    """The sources of a batch: name, ring, domain, count, owner."""
    N, f, d, ring = pro["N"], pro["f"], pro["d"], pro["form"] == "ring"
    src = [("mask", "E", "wire", N * ((6 * f + 7) * (kind == "new") + K * (1 if ring else 9)), None)]
    if kind == "new":
        src += [x for p in range(f + 1) for x in (("num%d" % p, "E", "wire", 6 * (N + pro["spares"]), p), ("inm%d" % p, "E", "wire", N, p))]
        src += [("pl", "E", "plain", 2, 0), ("plm", "E", "plain", 1, None)] + [("top", "R", "wire", 3 * N, None)] * ring
        src += [("wim", "E", "all", 1, 0), ("tm", "E", "all", 12 * d, 0), ("ow", "E", "all", 1, None), ("coin", "E", "all", d, None)] * pro["tree"]
    for a in range(K):
        src += [("lf%d" % a, "E", "wire", N, None), ("low%d" % a, "E", "all", sum(pro["low"]), None)]
        src += [("rho%d" % a, "R", "wire", N, None), ("b%d" % a, "R", "ker", 5 * d, None)] if ring else [("zeta%d" % a, "E", "all", d * pro["M"], None)]
    new = kind == "new"
    entries = {"E": 3 + N * (2 + (7 * f + 8) * new + 3 * K * (not ring)) + (1 + 3 * pro["tree"]) * new, "R": 3 + N * (3 * new + K) * ring}
    return src + [(n + R, R, "all", k * d, None) for R in "ER" for n, k in (("by", 1), ("xy", 10), ("lm", sum(2 * b - 2 for b in blocks(entries[R]))))]


class Signer(Preparer):
    def plan(s):
        s.src = [(n, s.E if R == "E" else s.R, *x) for n, R, *x in plan(s.pro, *s.req[:2])]
        s.N, s.ring, s.varpi, s.att = s.pro["N"], s.pro["form"] == "ring", {}, {}
        s.use, s.one = np.ones((s.N, 3), np.int64), np.ones((s.N, 3), np.int64)
        s.use[-1, 2] = not s.pro["fill"]
        s.openers = list(range(s.M // 2 + 1))
        s.due = set() if s.ring else {"tag%d.%d" % (a, s.j) for a in range(s.req[1])}
        for a in range(s.req[1]) if s.ring and s.j in s.openers else []:
            s.varpi[a] = s.fresh(48) if s.keeps("fresh dithers") or s.corrupt else s.store.setdefault("varpi", s.fresh(48))

    def first(s):
        """Round 1: notes on skipped units, and the input of bit 6, which is b0 b1 + b2."""
        new, sent = s.req[0] == "new", {}
        want = {p: {"skip": None, "in": ((s.N, 3), 2)} for p in range(s.f + 1)} if new else {}
        if new and s.pro["tree"]:
            want[0]["wit"] = ((1, 5), 2)
        if s.j in want:
            b = (s.val["num%d" % s.j] @ s.E.OUT % 2).reshape(6, -1, 3)
            bad = small(b).any(1) * s.keeps("owners skip units")
            skip, spare = [int(i) for i in np.flatnonzero(bad[:s.N])], [i for i in range(s.N, len(bad)) if not bad[i]]
            if len(skip) > len(spare):
                raise Refused("spares")
            skip += [i for i in range(s.N, spare[len(skip) - 1]) if bad[i]] if skip else []
            s.bits = b[:, s.units(skip)]
            sent = {"skip": skip, "in": (s.bits[0] * s.bits[1] + s.bits[2] + s.val["inm%d" % s.j] @ s.E.OUT + s.lie.get("in", 0)) % 2}
            if "wit" in want[s.j]:
                s.wit = s.E.rnd((1, 5), s.fresh())
                sent["wit"] = (s.wit - s.val["wim"]) % 2
        return sent, want

    def units(s, skip):
        rest = iter([i for i in range(s.N, s.N + s.pro["spares"]) if i not in skip] + [0] * s.N)
        return [next(rest) if i in skip else i for i in range(s.N)]

    def place(s, name, R, prods, lins, mask=None, mod=None, dom="wire", row=None):
        IN, OUT, th = R.kind[dom]
        mod = mod or R.mod

        def term(pan):
            L = R.over(s.j, pan)
            return sum(a * (R.mul(L, R.mul(x, y)) @ OUT) for a, x, _, y in prods) + sum(a * (R.mul(L, w) @ OUT) for a, w in lins)
        one = np.ones((len((prods + lins)[0][0]), len(IN)), np.int64)
        lins = lins + ([] if mask is None else [(-one, mask)])
        e = yield ("keep", name, 2 * s.f + 1 if prods else s.f + 1, term, one.shape, mod, None)
        k = R.mod // mod
        if s.form("rows of " + (row or ("open places" if mask is None else "kept places"))):
            s.rows.append((R, th, [(k * a, *x) for a, *x in prods], [(k * a, w) for a, w in lins], k * e))
            s.named[name] = s.rows[-1]
        if prods and R is s.E and dom == "wire" and not s.form("rows on traces"):
            s.rows.append((R, R.ann["wire"], [(a[:, :2], *x) for a, *x in prods], [], None))
        if mask is not None:
            s.w[name] = (mask + e @ IN) % R.mod
        return e

    def after(s, *names, r=2):
        while s.r < r or any(n not in s.w for n in names):
            yield None

    def lift(s, name, rho, mod, wt, form, *needs):
        """Opens the square of rho, keeps a form under rho modulo 2, and gives factors and constant."""
        yield from s.after(r=5 if s.form("open places wait") else 2)
        v = yield from s.place("sq" + name, s.R, [(s.use, rho, "sq" + name, rho)], [(s.use, rho)], mod=mod, row="lifted squares")
        s.need(even_squares=not (v & 1).any())
        yield from s.after(*needs)
        e = yield from s.place(name, s.E, *form(), mask=rho % 2, row="lifted bits")
        root = even_root(v, mod)
        a = s.use * wt * (1 - 2 * e) * unit(root) % 16
        s.w["f" + name] = (a, rho, s.use * (wt * e - a * root) % 16)
        yield "end"

    def program(s, lists):
        E, w, N, f, one = s.E, s.w, s.N, s.f, s.one
        masks, tasks = iter(w["mask"].reshape(-1, N, 5)), []
        held = {s.items[n]["kind"]: (s.items[n], a) for n, a in s.req[2]}
        for item, order in held.values():
            w.update({k: item["wires"][a] for k, a in zip(item["wires"], order)})

        def keep(name, prods, lins, *needs, mask=None, r=2, **k):
            mask = next(masks) if mask is None else mask
            def go():
                yield from s.after(*needs, r=r)
                yield from s.place(name, E, prods(), lins(), mask, **k)
                yield "end"
            tasks.append(go())

        def add(k, y, start):
            c, ms = 0 * w["mask"][:N], [next(masks) for _ in range(6)]
            yield from s.after(r=start)
            y = y()
            for i in range(7):
                yield from s.after("s%d.%d" % (k, i))
                x, name = w["s%d.%d" % (k, i)], "c%d.%d" % (k, i)
                w["s%d.%d" % (k + 1, i)] = (x + y[i] + c) % 2
                if i < 6:
                    yield from s.place(name, E, [(one, (x + c) % 2, name, (y[i] + c) % 2)], [(one, c)], ms[i])
                    c = w[name]
            w.update({"a%d" % i: w["s%d.%d" % (f + 1, i)] for i in range(7)} if k == f else {})
            yield "end"

        for a in range(s.req[1]):
            keep("and%d" % a, lambda a=a: [(one, w["lf%d" % a], "car", w["car"])], list)
        if s.req[0] == "new":
            nums = []
            for p in range(f + 1):
                skip = lists[p]["skip"]
                s.need(skipped_units=isinstance(skip, list) and rising(skip) and all(0 <= i < N + s.pro["spares"] for i in skip) and len(skip) <= s.pro["spares"])
                b = list(w["num%d" % p].reshape(6, -1, 5)[:, s.units(skip)]) + [(w["inm%d" % p] + lists[p]["in"] @ E.IN) % 2]
                if s.form("own claims"):
                    s.rows.append((E, E.theta, [(one, b[0], "b%d" % p, b[1])], [(one, b[2]), (one, b[6])], None))
                nums.append(b)
            U = s.pro["set"]
            def of_set():
                s.setbits = E.rnd((7, N, 3), s.seed or b"", "set", s.rid, U)
                return list(E.mul(s.setbits @ E.IN % 2, E.weight(s.j + 1, 0, [0] + [u + 1 for u in U])))
            s.nums = nums
            w.update({"s0.%d" % i: nums[0][i] for i in range(7)})
            tasks += [add(k, lambda k=k: nums[k + 1], 2) for k in range(f)] + [add(f, of_set, 4 if s.form("sets from round 4") else 2)]
            keep("m01", lambda: [(one, w["a0"], "a1", w["a1"])], list, "a6")
            keep("plain", lambda: [(one[:1, :1], w["pl"][:1], "pl", w["pl"][1:])], list, mask=w["plm"], dom="plain")
            for t in range(3) if s.ring else []:
                tasks.append(s.lift("T%d" % t, w["top"][t * N:t * N + N], 16 >> t, 1 << t, lambda t=t: ([], [(s.use, w["a%d" % (3 + t)])]), "a6"))
            if s.pro["tree"]:
                tasks += [s.leaves(nums[0][0][0], (w["wim"] + lists[0]["wit"])[0] % 2), s.witness()]
        for a in range(s.req[1]):
            tasks += [s.cells(a)] + [s.note(a, l) for l in s.openers if s.ring]
            def carry(a=a):
                J = w["J%d" % a]
                low = [(J[0] * J[1], w["a0"]), (J[1], w["a1"]), (J[0], w["m01"])]
                return [(s.use * c, x, "a2", w["a2"]) for c, x in low], [(J[2], w["a2"])] + [(c * J[2], x) for c, x in low]
            if s.ring:
                tasks.append(s.lift("C%d" % a, w["rho%d" % a], 16, 1, carry, "m01", "J%d" % a))
                continue
            n = lambda x, a=a: "%s%d" % (x, a)
            keep(n("k0"), lambda c=carry: c()[0], lambda c=carry: c()[1], "m01", n("J"))
            for i in range(3):
                keep(n("k%d" % (i + 1)), lambda i=i, n=n: [(one, w["a%d" % (3 + i)], n("k%d" % i), w[n("k%d" % i)])], list, n("k%d" % i))
            zero = s.use if s.form("top is zero at fill") else one
            for i in range(4):
                keep(n("W%d" % i), list, lambda i=i, n=n: [(zero, (w["a%d" % (3 + i)] + w[n("k%d" % i)] + (i == 3) * w[n("and")]) % 2)], n("k3"), n("and"))
            tasks += [s.tag(a, v) for v in s.all]
        return tasks

    def cells(s, a):
        """A fixed sum that adds no wire. Its reply is J."""
        e = yield ("sum", "J%d" % a, list(s.all), lambda pan: s.R.rnd((s.N, 3), s.fresh()) % 8, (s.N, 3), 8, None)
        s.w["J%d" % a] = np.array([e >> i & 1 for i in range(3)]) * s.use
        yield "end"

    def bind(s, x, rid, a, l): return H("bind", x, rid, a, l if s.form("the opener in hash and expansion") else 0)
    def dither(s, x, rid, a, l): return s.R.rnd((s.N, 3), x, "dither", *((rid, a) if s.form("the attempt in the expansion") else ()), l if s.form("the opener in hash and expansion") else 0) * s.use

    def note(s, a, l):
        yield ("list", "h%d" % a, l, s.bind(s.varpi[a], s.rid, a, l) if l == s.j else None, None)
        yield "end"

    def pack(s, W): return s.E.two(np.r_[W.reshape(-1, 5), np.zeros((-4 * s.N % s.E.d, 5), np.int64)])
    def zeta(s, a, v): return s.E.two(s.w["zeta%d" % (a if s.form("a mask for each tag") else 0)])[v] * (1 if s.form("whole masks of tags") else np.eye(1, s.E.d, dtype=np.int64)[0])

    def tag(s, a, v):
        yield from s.after(*["W%d%d" % (i, a) for i in range(4)])
        W = s.pack(np.array([s.w["W%d%d" % (i, a)] for i in range(4)]))
        yield ("loose", "tag%d.%d" % (a, v), 2 * s.f + 1, lambda pan: s.E.sl(s.E.over(s.j, pan), s.E.lm(s.store["K"][v], W, 0) - s.zeta(a, v)), (5, s.E.d), 2, v)
        yield "end"

    def witness(s):
        """A drawn witness opens as five traces."""
        yield from s.after(r=5)
        s.traces = yield from s.place("ow", s.E, [], [(np.ones((1, 5), np.int64), s.w["ow"])], dom="all", row="opened witnesses")
        yield "end"

    def leaves(s, wire, wit):
        """A drawn coin opens. Then party 0 proves the product of eight leaves that read it, on three lanes of a wire and five bits of a witness."""
        yield from s.after(r=5)
        B = s.E
        o = B.two(s.w["coin"])[0]
        s.opened = yield ("keep", "coin", s.f + 1, lambda pan: B.sl(B.over(s.j, pan), o), (5, B.d), 2, None)
        s.whole, g = (o + s.opened) % 2, s.g
        th, a, one, tm = np.r_[B.theta, B.dual], B.rnd((8, 5, B.d), H("coin", s.rid, s.opened), "leaf"), B.up(B.one), B.two(s.w["tm"])
        eq = lambda r: np.array([one]) if not r else np.concatenate([B.lm(eq(r[1:]), (one + r[0]) % 2), B.lm(eq(r[1:]), r[0])])

        def walk(root, part):
            c, r, rows, h, at = root, [], [], [g], iter(range(0, 12, 2))
            def enter(*where):
                i = next(at)
                e = part(i, c, *where)
                h.append(H("link", h[-1], root, e))
                return (tm[i:i + 2] + e) % 2, B.rnd((5, B.d), h[-1])
            for k in range(3):
                pt = []
                for i in range(k):
                    (t1, t2), z = enter(k, i, r, pt)
                    c, pt = (c + B.lm(r[i], (t1 + t2) % 2) + B.lm(z, t1) + B.lm(B.lm(z, z), t2)) % 2, pt + [z]
                (A, C), z = enter(k, k, r, pt)
                rows.append((A, C, c))
                c, r = (A + B.lm(z, (A + C) % 2)) % 2, pt + [z]
            return rows, c, B.lm(eq(r), (a + one) % 2)
        sent = None
        if s.j == 0:
            beta = np.r_[s.bits[0][0], s.wit[0]]
            V = [np.array([(one + b * (x + one)) % 2 for b, x in zip(beta, a)])]
            s.true_root = V[0]
            V[0] = V[0].copy()
            V[0][0] = (V[0][0] + s.lie.get("leaf", 0) * one) % 2
            while len(V[0]) > 1:
                V.insert(0, B.lm(V[0][0::2], V[0][1::2]))
            parts, mask = [], B.two(s.val["tm"])
            def prove(n, c, k, i, r, pt):
                L, R = V[k + 1][0::2], V[k + 1][1::2]
                for z in pt:
                    m = len(L) // 2
                    L, R = (L[:m] + B.lm(z, (L[:m] + L[m:]) % 2)) % 2, (R[:m] + B.lm(z, (R[:m] + R[m:]) % 2)) % 2
                m, q = len(L) // 2, eq(r[i + 1:])
                dl, dr = (L[:m] + L[m:]) % 2, (R[:m] + R[m:]) % 2
                x = (L[0], R[0]) if i == k else (B.lm(q, (B.lm(L[:m], dr) + B.lm(dl, R[:m])) % 2, 0), B.lm(q, B.lm(dl, dr), 0))
                parts.append((np.array(x) + mask[n:n + 2]) % 2)
                return parts[-1]
            root = (V[0][0] + s.lie.get("root", 0) * one) % 2
            walk(root, prove)
            sent = np.r_[root[None], np.concatenate(parts)]
        got = yield ("list", "tree", 0, sent, ((13, 5, B.d), 2))
        s.root, s.leaf = got[0], a
        s.tree = walk(got[0], lambda n, *_: got[1 + n:3 + n]) + (th, [wire] * 3 + [wit] * 5)
        yield "end"

    def keep(s):
        w = s.w
        name = next((n for n, _ in s.req[2] if s.items[n]["kind"] == "block"), s.rid)
        if name == s.rid:
            s.items[name] = {"kind": "block", "wires": {k: w[k] for k in ["a%d" % i for i in range(7)] + ["m01"]}, "T": [w["fT%d" % t] for t in range(3)] if s.ring else []}
        T = s.items[name]["T"]
        if not s.form("factors from memory") and s.told:
            T = [(a, rho, c) for (_, rho, _), (a, c) in zip(T, s.told)]
        for a in range(s.req[1]):
            at = s.att[s.rid, a] = {"g": s.g, "low": w["low%d" % a], "step": 0, "rid": s.rid, "a": a}
            if s.ring:
                at.update(fac=T + [w["fC%d" % a]], top=(w["a6"] + w["and%d" % a]) % 2, varpi=s.varpi.get(a), notes={l: s.notes[l]["h%d" % a] for l in s.openers},
                          b=s.R.three(w["b%d" % (a if s.form("a blind for each trace test") else 0)])[0] * s.form("blind of the trace test"))
            else:
                at.update(W=np.array([w["W%d%d" % (i, a)] for i in range(4)]), zeta=[s.zeta(a, v) for v in s.all], tag=s.private.get("tag%d.%d" % (a, s.j), 0))
        s.tries.update({k: at for k, at in s.att.items() if k not in s.spent})
