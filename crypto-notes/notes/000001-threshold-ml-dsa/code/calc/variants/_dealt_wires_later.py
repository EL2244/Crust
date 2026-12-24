"""Moves after the message, for seed_dealt_wires.py. Where a move needs a low part inside or outside the window, the coordinator tries attempts in turn."""
from copy import copy
from functools import reduce
from itertools import combinations, product

import numpy as np

from _dealt_wires_plays import BLOCK, base, by, folded, kernel, shift, three, through, unit
from _dealt_wires_plays import shown as last
from _dealt_wires_signer import even_root, inside

TEXTS = [b"m%d" % i for i in range(12)]
def told(w, a): return (w.held(a) + w.dithers(a)) % 16
def shown(w): return {l: m["varpi"] for l, m in w.said.get("three", {}).items() if m["varpi"]}
def took(w, out, W): return sorted(out) == w.good and all((x != W).any() for x in out.values())
def add(k, x, mod, who=None): return lambda w, out: [out[v].update({k: (out[v][k] + x) % mod}) for v in who or out]
def within(w): return "d" in w.said and inside(w.said["d"][w.good[0]][1])      # the low part that was told lies inside the window
def key(w): return w.value(lambda p: p.store["key"])
def long(n): return by(n, [24] * 3, [90] * 5)      # the blocks that stay shut on two views hold 120 bits against two lists of 35, or 900 against three of 260
def uneven(n): return by(n, [48, 48, 1], [1, 90, 1, 45, 45])      # each signer still opens half of the places or more


def pick(w, a, W):
    """For honest runs: a message whose low part lies inside the window."""
    return next((t for t in TEXTS if inside(w.value(lambda p: (p.tries[w.rid, a]["low"] + p.challenge(t, W) * p.store["key"]) % 2))), None)


def bent(how, R, scale, D):
    """Moves bare points by a polynomial with the value D at 0."""
    def f(w, out):
        c = w.C[0]
        for v in [v for v in w.good if v in out and how]:
            pts = out[v]["points"]
            if how == "few":
                for l in [l for l in w.good if l != v]:
                    del pts[l]
            zero = {"others": [v], "own": [l for l in w.good if l != v], "few": [v], "one": [l for l in range(w.f + 1) if l != c]}[how]
            for l in [c] if how == "one" else pts:
                pts[l] = (pts[l] + scale(through(R, zero, l), D(w, v))) % R.mod
    return f


def ready(n, K=4, **k):
    """A world after a batch that has passed. It asks again if the spares of an owner run out."""
    more = {x: k.pop(x) for x in ("slices",) if x in k}
    w = three(n, **k)
    while w.batch(K=K, **more) != w.good:
        if w.log:
            return None
    return w


def inward(w, move, attempts=None):
    """Gives the outcome of the move on the first attempt whose low part lies inside the window."""
    for a in range(w.req[1]) if attempts is None else attempts:
        out = move(a)
        if within(w):
            return out
    return False


def opened(w, a, t=b"m"):
    """Top and Low on one view. Gives the sum of the low part, or None at a refusal."""
    top = [w.p[j].top(name=(w.rid, a), text=t) for j in w.all]
    if None in top:
        return None
    low = [w.p[j].low(name=(w.rid, a), top=sum(m["top"] for m in top if m) % 16) for j in w.all]
    return None if None in low else sum(m["low"] for m in low) % 2


def false_low(how):
    """A false low part, which the coordinator puts inside the window. The move works if honest dithers show."""
    def play(n):
        w, d = ready(n, 1), []
        def low(w, out):
            d.append(0 * out[0]["low"])
            d[0][1, 0], d[0][0, 0] = 1, not inside(out[0]["low"])
            add("low", d[0], 2)(w, out)
        D = lambda w, v: w.E.sl(d[0], w.E.rnd((len(d[0]), 5, w.E.d), w.digest((w.rid, 0), v, 0), "chi'")).sum(0) % 2
        w.sign(0, low=low, two=bent(how, w.E, w.E.sl, D))
        return 0 in shown(w)
    return play


def false_top(how, move=None, sizes=({}, {}), **k):
    """A false top, and points of the trace test that hide it."""
    def play(n):
        w = ready(n, **k, **by(n, *sizes))
        d = move(w) if move and w else 8 * np.eye(2, 3, dtype=np.int64)
        D = lambda a: lambda w, v: w.R.lm(w.R.eps, np.einsum("isxt,is->xt", w.one.tries[w.rid, a]["chi"], d) % 16)
        return w and inward(w, lambda a: took(w, w.sign(a, top=add("top", d, 16), three=bent(how, w.R, w.R.sw, D(a))), told(w, a)))
    return play


def fill_top(n):
    """In the ring form the told top gets a value at fill."""
    w = ready(n)
    d = np.zeros((w.N, 3), np.int64)
    d[-1, 2] = 8
    return inward(w, lambda a: took(w, w.sign(a, top=add("top", d, 16)), told(w, a)))


def chi_of(w, rid): return w.R.rnd((w.N, 3, 5, w.R.d), rid, "chi")
def in_kernel(w): return 8 * np.r_[kernel(chi_of(w, w.rid).reshape(3 * w.N, -1)[:-1]), 0].reshape(w.N, 3)
def off_kernel(w): [shift("b%d" % a, slice(None), (8 * chi_of(w, w.rid)[0, 0].reshape(-1, 1) * w.R.one * 13) % 16)(w) for a in range(w.req[1])]
def first(w): return 8 * np.eye(1, 3 * w.N, dtype=np.int64).reshape(w.N, 3)


def off_window(n):
    for _ in range(6):
        w = ready(n)
        for a in range(4):
            w.sign(a)
            if not within(w):
                return 0 in shown(w)


def differences(w, got):
    """Openings of one low part under several challenges give the lasting wire where two challenges differ."""
    found = {i: (x[i] + y[i]) % 2 for (c, x), (e, y) in product(got, got) for i in range(len(c)) if c[i] != e[i]}
    return len(found) == len(key(w)) and all((x == key(w)[i]).all() for i, x in found.items())


def twice(n):
    """The step Low on several tops gives the low part under several challenges."""
    w = ready(n, 1)
    name, got = (w.rid, 0), []
    top = sum(m["top"] for j in w.all if (m := w.p[j].top(name=name, text=b"m"))) % 16
    for x in range(12):
        msg = [w.p[j].low(name=name, top=(top + x * np.eye(2, 3, dtype=np.int64)) % 16) for j in w.all]
        if None in msg:
            return False
        got.append((w.one.challenge(b"m", w.one.tries[name]["W"]), sum(m["low"] for m in msg) % 2))
    return differences(w, got)


def clear(rows, keep, piv):
    """Row reduction over GF(2) on the bits of integers from 'keep' on, with the pivots so far. Gives the rows that are left with none of these bits."""
    rest = []
    for r in rows:
        while (h := r.bit_length()) > keep and h in piv:
            r ^= piv[h]
        if h > keep:
            piv[h] = r
        elif r:
            rest.append(r)
    return rest


def ints(A): return [int.from_bytes(np.packbits(r, bitorder="little").tobytes(), "little") for r in np.asarray(A, np.uint8)]
def bits_of(E, om): return E.sl(np.eye(5, dtype=np.int64)[None], om[:, None]).reshape(5 * len(om), -1).T      # the map x -> sum of om x, on bits
def true_of(piv, x): return all((r & ints([np.r_[1, x.ravel()]])[0]).bit_count() % 2 == 0 for r in piv.values())      # bit 0 of a row is its right side


def same_name(n):
    """The low part opens once, under a top whose challenge is one at all places. Then the recorded request runs again up to round 4.
    The streams and the blind repeat under new coins, and the lists of the test of form fix the low part."""
    w = ready(n, 1)
    E, salts, name = w.E, w.salts, (w.rid, 0)
    top = sum(m["top"] for j in w.all if (m := w.p[j].top(name=name, text=b"m"))) % 16
    tops = ((top + [[x, y, 0], [0, 0, 0]]) % 16 for x, y in product(range(16), repeat=2))
    top = next(t for t in tops if w.one.challenge(b"m", (t + sum(c for _, _, c in w.one.tries[name]["fac"])) * w.one.use % 16).all())
    psi = sum(w.p[j].low(name=name, top=top)["low"] for j in w.all) % 2
    names = [x for x in w.one.src if x[1] is E and x[0] != "byE"]
    low = np.repeat(np.concatenate([[x[0] == "low0"] * x[3] for x in names]), 5)
    first, others, piv = None, {}, {}
    for _ in range(60):
        w.batch(salts=salts, public=lambda w, out: out.clear() if w.r == 4 else None)
        if len(w.log.get(4, {})) < w.M:
            return False
        A = bits_of(E, w.one.blend(E, w.one.g2)[0])
        A = np.c_[E.at0({j: w.log[4][j]["points"][0] for j in base(w)}, E.sl).ravel(), A[:, low], A[:, ~low]]
        first = A if first is None else first
        if clear(clear(ints(A ^ first), 1 + psi.size, others), 1, piv):
            return False
        if len(piv) == psi.size:
            return true_of(piv, (psi + key(w)) % 2)
    return False


def split(w, a, again, seen):
    """Some honest signers are told another top, chosen so that the fewest places stay shut. Then each is told a low part of its own, which gives a list under weights of its own.
    With 'again', each signer opens once, a second Top gives all one digest, and all are told one low part.
    Gives for each honest signer the challenge, the places that open on its view, the weights, the low part that it was told and the value of its list."""
    E, name, views = w.E, (w.rid, a), {}
    opens = lambda side: [p for i in w.all if all(l in side for l in w.one.run_of(i) if l in w.good) for p in w.one.places(i)]
    sides = max((([l for l in w.good if l not in x], list(x)) for k in range(1, len(w.good)) for x in combinations(w.good, k)), key=lambda s: len(opens(s[0]) + opens(s[1])))
    def top(w, out):
        W = lambda d: (out[w.C[0]]["top"] + d + sum(c for _, _, c in w.one.tries[name]["fac"])) * w.one.use % 16
        c = lambda d: w.one.challenge(b"m", W(d))
        d = max((x * np.eye(2, 3, dtype=np.int64) for x in range(1, 16)), key=lambda d: ((c(0) != c(d)) * .5 ** seen).sum())
        views.update({j: c(x) for side, x in zip(sides, (0, d)) for j in side})
        add("top", d, 16, sides[1])(w, out)
    def low(w, out):
        views["d"] = {j: w.digest(name, j, 0) for j in w.good}
        for j in w.all if again else []:
            w.p[j].top(name=name, text=b"m")
        for j in [] if again else w.good:
            out[j]["low"][0, :] = E.at(j)
    w.sign(a, top=top, low=low, two=lambda w, out: out.clear())
    if len(w.said.get("two", {})) < w.M:
        return None
    got = []
    for j, side in [(j, side) for side in sides for j in side]:
        psi = {c: (w.p[c].tries[name]["low"] + views[j] * w.p[c].store["key"]) % 2 for c in w.C}
        val = sum(w.said["low"][l]["low"] for l in side) + sum(w.p[c].part(psi[c], views["d"][j]) for c in w.C)
        dg, low = w.said["d"][j]
        chi = E.rnd((len(low), 5, E.d), dg, "chi'")
        v = E.at0({j: w.said["two"][j]["point"], **{c: E.sl((psi[c] + low) % 2, chi).sum(0) % 2 for c in w.C}}, E.sl)
        got.append((views[j], {p: val[p] % 2 for p in opens(side)}, chi, low, v))
    return got


def split_top(again, low=long, whole=True):
    """Two views of the top in each of several attempts. The low part of an attempt is unknown where it stays shut. The move works if the sums that are left fix the lasting wire, or any sum on it."""
    def play(n):
        w, piv = three(n, low=low(n)), {}
        E, size = w.E, 5 * sum(w.pro["low"])
        seen = np.zeros((size // 5, 1))
        for a in range(24 if whole else 6):
            while a % 3 == 0 and w.batch(K=3) != w.good:
                if w.log:
                    return False
            if (got := split(w, a % 3, again, seen)) is None:
                return False
            seen, rows = seen + (got[0][0] != got[-1][0]), []
            for c, vals, chi, told, v in got:
                A = bits_of(E, chi)
                rows += ints(np.c_[(v.ravel() + A @ told.ravel()) % 2, A * np.repeat(c.ravel(), 5), A])
                rows += [int(x[b]) | int(c[p, 0]) << 1 + 5 * p + b | 1 << 1 + size + 5 * p + b for p, x in vals.items() for b in range(5)]
            if clear(clear(rows, 1 + size, {}), 1, piv):
                return False
            if len(piv) >= (size if whole else 1):
                return true_of(piv, key(w))
        return False
    return play


def shut_sums(n):
    """Two views, and each list gives a sum on a block that has not opened."""
    w = ready(n, 1, low=long(n))
    got = split(w, 0, False, 0)
    low = w.value(lambda p: p.att[w.rid, 0]["low"])
    shut = lambda: [p for p in range(len(low)) if all(p not in vals for _, vals, *_ in got)]
    return bool(got) and len(shut()) > 0 and all((v == w.E.sl((low + c * key(w) + x) % 2, chi).sum(0) % 2).all() and v.any() for c, _, chi, x, v in got)


def old_dither(n):
    w = ready(n, 5)
    seen = {**inward(w, lambda a: (w.sign(a), shown(w))[1], range(4)), **{c: w.p[c].att[w.rid, 4]["varpi"] for c in w.C if c in w.one.openers}}
    w.sign(4, top=lambda w, out: seen.update(top=out[0]["top"]))
    top = seen.pop("top") + sum(c for _, _, c in w.one.att[w.rid, 4]["fac"])
    return bool(((top - sum(w.one.dither(x, w.rid, 4, l) for l, x in seen.items())) * w.one.use % 16 == w.held(4)).all())


def late_dither(new):
    """The cheater changes its dither after it has seen the honest sum."""
    def play(n):
        w = ready(n)
        def move(a):
            d = ((w.one.dither(new, w.rid, a, 1) if new else 0) - w.one.dither(w.one.tries[w.rid, a]["varpi"], w.rid, a, 1)) % 16
            swap = lambda w, out: [out[v]["varpi"].update({1: new}) if new else out[v]["varpi"].pop(1) for v in out]
            return took(w, w.sign(a, top=add("top", d, 16), three=swap), told(w, a))
        return inward(w, move)
    return play


def traced(w, a, chi, ws, top):
    """The form of the trace test, with no blind, on values of the lifted wires and of the top wire."""
    R = w.R
    mix = lambda x, v: np.einsum("isxt,is,isp->pxt", chi, x, R.mul(R.theta, v[:, None]))
    return (sum(mix(x, v) for (x, _, _), v in zip(w.one.att[w.rid, a]["fac"], ws)) + mix(8 * w.one.use, top)) % 16


def guesses(w, a, varpi, seen):
    """Each value of the six carries, with the values of the wires that it gives once the top and the dithers have shown."""
    R = w.R
    W = (w.one.att[w.rid, a]["W"] - sum(w.one.dither(x, w.rid, a, l) for l, x in varpi.items())) % 16
    pub = [(even_root(seen["sq" + k], m), seen[k]) for k, m in (("T0", 16), ("T1", 8), ("T2", 4), ("C%d" % a, 16))]
    for c in product((0, 1), repeat=6):
        c = np.array(c).reshape(2, 3)
        T = (W - c) % 16
        yield c, [(root + ((bit + e) & 1) * (-1 - 2 * root)) @ R.IN % 16 for bit, (root, e) in zip((T & 1, T >> 1 & 1, T >> 2 & 1, c), pub)], (T >> 3) @ R.IN % 2


def count(w, a, block, fit): return len(fit) * any((c == w.top(a, block)[1]).all() for c in fit)      # 0 if the true value is not among them
def third(w): return w.R.at0({l: w.said["three"][l]["point"] for l in base(w)}, w.R.sw)


def fitting(n):
    """How many values of six carries fit the list of the trace test? If none fits with no blind, those count that fit with a blind of trace zero."""
    w = ready(n, fill=False)
    a = inward(w, lambda a: (w.sign(a), a)[1])
    rest = [(c, (third(w) - traced(w, a, w.one.att[w.rid, a]["chi"], ws, top)) % 16) for c, ws, top in guesses(w, a, shown(w), w.seen)]
    return count(w, a, w.block(), [c for c, x in rest if not x.any()] or [c for c, x in rest if not w.R.T(x).any()])


def carries(n): return 0 < fitting(n) <= 8


def one_blind(n):
    """Two attempts reach round three. Pairs of values of their carries are tried on the difference of the lists.
    The attempts read one block, so their tops alone rule out some values. The lists must rule out more."""
    w, got = ready(n, 5, fill=False), []
    for a in range(5):
        w.sign(a)
        if within(w):
            got.append((a, [(((third(w) - traced(w, a, w.one.att[w.rid, a]["chi"], ws, top)) % 16).tobytes(), np.array(ws[:3]).tobytes(), c) for c, ws, top in guesses(w, a, shown(w), w.seen)]))
    left = lambda i, a, x: count(w, a, w.block(), [y[2] for y in x if y[i] in set.intersection(*({y[i] for y in z} for _, z in got[:2]))])
    return len(got) > 1 and all(0 < left(0, a, x) <= 8 and left(0, a, x) < left(1, a, x) for a, x in got[:2])


def in_batch(test):
    """A batch with no spares carries the block, and its attempt reaches round three. Each value of the carries then gives all values over the ring: the blind of
    the trace test from round three, x0 and y0 from the last lists, and the masks of the level from its reply. The test is 'form' or 'left'."""
    def play(n):
        w = ready(n, 1, fill=False)
        block, seen, rid, R, c = w.block(), dict(w.seen), w.rid, w.R, w.one
        for _ in range(8):
            w.batch("again", 1, [(rid, BLOCK)])
            w.sign(0)
            if within(w):
                break
        seen.update(w.seen)
        flat = lambda x: x.reshape(-1, 5, x[0].size // 5).transpose(0, 2, 1).reshape(-1, 5)
        fold, (b,), k = lambda V: folded(w, V, c.j, R), *c.start[R][3:]
        u, v = (R.linv(fold(unit(w, i, R.one, R))[0]) for i in (k - 2, k - 1))
        y = R.at0({j: w.log[4][j]["points"][1] for j in base(w)}, R.sl)
        _, th, ((p, _, name, _),), ((l, _),), e = c.named["sqC0"]
        fit = []
        for x, ws, top in guesses(w, 0, shown(w), seen):
            q = copy(c)
            q.w = {**c.w, "rho0": ws[3], "b0": flat(((third(w) - traced(w, 0, c.att[w.rid, 0]["chi"], ws, top)) % 16)[None]), "xyR": 0 * c.w["xyR"], "byR": 0 * c.w["byR"]}
            q.rows, q.out = [(R, th, [(p, ws[3], name, ws[3])], [(l, ws[3])], e)], {}
            X, Y, *_ = q.vectors(R, c.coin)
            if test == "left":
                fit += [x] * bool((fold(X) == last(w, 0, R)).all())
                continue
            X[k - 2], Y[k - 1] = R.lm(u, (last(w, 0, R) - fold(X)) % 16), R.lm(v, (last(w, 1, R) - fold(Y)) % 16)
            G = np.array([R.big(s, t, 3, 0) for s, t in list(zip(R.spread(X, b), R.spread(Y, b)))[1:]])
            q.w.update(xyR=flat(np.array([X[k - 2], Y[k - 1]])), lmR=flat((R.T(G) - seen["levelR"]) % 16))
            fit += [x] * bool((q.blend(R, c.g2)[1] == y).all())
        return 0 < count(w, 0, block, fit) <= 8
    return play


def second_list(n):
    """After round three the true low part is told again. The new digest gives new weights, and a second list leaves under the same blind."""
    w = ready(n)
    R, a = w.R, inward(w, lambda a: (w.sign(a), a)[1])
    name, got = (w.rid, a), []
    seen = lambda msg: (R.at0({l: msg[l]["point"] for l in base(w)}, R.sw), w.one.tries[name]["chi"], w.value(lambda p: (p.tries[name]["p3"] - p.tries[name]["b"]) % 16, R, R.sw))
    got.append(seen(w.said["three"]))
    msg = {j: w.p[j].one_(name=name, low=w.one.tries[name]["told"]) for j in w.all}
    for f in ("two", "three"):
        if None in msg.values():
            return False
        pts = {"points": {l: m["point"] for l, m in msg.items()}} if f == "three" else {}
        msg = {j: getattr(w.p[j], f)(name=name, macs={l: m["macs"][j] for l, m in msg.items() if l != j}, **pts) for j in w.all}
    if None in msg.values():
        return False
    got.append(seen(msg))
    (y, chi, x), (z, other, v) = got
    return bool((chi != other).any() and ((y - z) % 16).any() and ((y - z - x + v) % 16 == 0).all())


def two_weights(n):
    """The true low part is told twice. Signer 0 sends round three under the first digest, and signer 2 under the second."""
    w = ready(n, fill=False)
    R, got, varpi = w.R, [], {}
    a, low = next((a, low) for a in range(4) if inside(low := opened(w, a)))
    name = w.rid, a
    for who in (0, 2):
        m = {j: w.p[j].one_(name=name, low=low) for j in w.all}
        if None in m.values():
            return False
        m = {j: w.p[j].two(name=name, macs={l: x["macs"][j] for l, x in m.items() if l != j}) for j in w.all}
        y = {j: w.p[j].three(name=name, points={l: x["point"] for l, x in m.items()}, macs={l: x["macs"][j] for l, x in m.items() if l != j}) for j in [who] + w.C}
        varpi.update({j: x["varpi"] for j, x in y.items() if x["varpi"]})
        got.append((R.at0({j: x["point"] for j, x in y.items()}, R.sw), w.one.tries[name]["chi"]))
    (y, chi), (z, other) = got
    return 0 < count(w, a, w.block(), [c for c, ws, top in guesses(w, a, varpi, w.seen) if not ((y - z - traced(w, a, chi - other, ws, top)) % 16).any()]) <= 8


def zero_low(n):
    """Signer 0 is told its own point of the low part, so that its bare point is zero. Then all are told a value under which the points of the others fit two zeros, at 0 and at signer 0."""
    w = ready(n)
    E, rest = w.E, w.good[1:]
    lead = {l: E.inv(reduce(E.mul, [(E.at(l + 1) + E.at(m + 1)) % 2 for m in [-1, 0] + rest if m != l])) for l in rest}      # they kill degree f on these f + 2 nodes
    for a in range(4):
        name, val = (w.rid, a), opened(w, a)
        line = lambda j: E.at0({-1: val, **{c: w.p[c].tries[name]["psi"] for c in w.C}}, E.mul, j + 1)
        other = E.mul(E.inv(sum(lead.values()) % 2), sum(E.mul(lead[l], line(l)) for l in rest) % 2)
        if inside(other):
            break
    else:
        return False
    tell = lambda x: {j: w.p[j].one_(name=name, low=x) for j in w.all}
    m = tell(line(0))
    z = w.p[0].two(name=name, macs={l: m[l]["macs"][0] for l in w.all if l})["point"]
    m = tell(other)
    if None in m.values():
        return False
    b = {j: w.p[j].two(name=name, macs={l: m[l]["macs"][j] for l in w.all if l != j}) for j in rest}
    pts = {0: z, **{j: b[j]["point"] for j in rest}}
    pts.update({c: E.at0(pts, E.sl, c + 1) for c in w.C})
    macs = {**{j: b[j]["macs"][0] for j in rest}, **{c: w.cheat(c, 0, "layer", "two", w.digest(name, 0, 0), pts[c]) for c in w.C}}
    out = w.p[0].three(name=name, points=pts, macs=macs)
    return bool(out and out["varpi"]) and bool((w.p[0].tries[name]["told"] != val).any())


def told_factors(n):
    w = ready(n, 1)
    b, T = w.block(), w.one.items[w.rid]["T"]
    w.batch("again", 4, [(w.rid, BLOCK)], more={"factors": [(a, (c + w.one.use * (i == 0)) % 16) for i, (a, _, c) in enumerate(T)]})
    return inward(w, lambda a: took(w, w.sign(a), (w.top(a, b)[0] + w.dithers(a)) % 16))


def at_fill(n):
    seen = []
    for _ in range(6):
        w = ready(n, 1)
        bit = (w.value(lambda p: p.tries[w.rid, 0]["top"]) @ w.E.OUT % 2)[-1, 2]
        w.sign(0, top=lambda w, out: seen.append((out[0]["top"][-1, 2], 8 * bit)))
    return all(x == y for x, y in seen) and any(x for x, _ in seen)


def false_bits(at):
    def play(n):
        w = ready(n, 1, form="binary")
        d = np.zeros((4, 2, 3), np.int64)
        d[at] = 1
        return took(w, w.sign(0, top=add("top", d, 2)), w.held(0))
    return play


def old_tag(n):
    """The top of an attempt that has opened is told again, with the difference of two tags."""
    w = ready(n, form="binary")
    seen = {}
    w.sign(0, top=lambda w, out: seen.update(out[0]))
    move = lambda a: lambda w, out: [out[v].update(top=seen["top"], tag=(out[v]["tag"] + w.seen["tag0.%d" % v] + w.seen["tag%d.%d" % (a, v)]) % 2) for v in out]
    return any(took(w, w.sign(a, top=move(a)), w.held(a)) for a in (1, 2, 3))


def bare_tag(n):
    w = ready(n, 1, form="binary")
    W = w.one.pack(w.value(lambda p: p.tries[w.rid, 0]["W"]))
    return bool((w.seen["tag0.0"][:, 1:] == w.E.lm(w.K[0], W, 0)[:, 1:]).all())


def honest_stall(n):
    w = ready(n, 3, form="binary")
    return any(sorted(w.sign(a)) != w.good for a in range(3))
