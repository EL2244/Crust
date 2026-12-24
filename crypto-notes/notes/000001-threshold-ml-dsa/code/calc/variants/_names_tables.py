"""Rings, seeds, words and accounts for names_tables_toy.py (proofs/frazil-robust.md).

A wire is a list of (coefficient, description) and a constant. A holder evaluates a description from its seeds and its stored key alone.
F_P stands for its extension, single residues modulo q for theirs, and signatures are ideal.
"""
from _moulin_tables_points import *

PP = 60392640 * Q + 1


class Ring:
    def __init__(R, name, m=0, n=0):
        R.name, R.m, R.n = name, m, n
        R.zero = (0, 0, 0) if n else 0

    def add(R, a, b): return tuple((x + y) % 2 ** R.n for x, y in zip(a, b)) if R.n else (a + b) % R.m if R.m else a ^ b
    def neg(R, a): return tuple(-x % 2 ** R.n for x in a) if R.n else -a % R.m if R.m else a
    def sub(R, a, b): return R.add(a, R.neg(b))
    def mul(R, a, b): return tuple(int(x) for x in gmul(np.array(a), np.array(b), R.n)) if R.n else a * b % R.m if R.m else kmul(a, b)
    def wt(R, zeros, at, one): return gwt(zeros, at, one, R.n) if R.n else weight(zeros, at, one, R.m)
    def draw(R, *a): return tuple(int(x) for x in res(H(*a), "g", 3, 2 ** R.n)) if R.n else kval(*a) % R.m if R.m else kval(*a)

    def form(R, v):
        """True if v is an element of the ring in its one form."""
        if R.n:
            return type(v) is tuple and len(v) == 3 and all(type(x) is int and 0 <= x < 2 ** R.n for x in v)
        return type(v) is int and 0 <= v < (R.m or 2 ** 256)

    def sum(R, xs):
        out = R.zero
        for x in xs:
            out = R.add(out, x)
        return out

    def at(R, pts, x): return R.sum(R.mul(R.wt(tuple(u for u in pts if u != j), x, j), v) for j, v in pts.items())


@lru_cache(None)
def ginv(d, n):
    d, e, inv = np.array(d), 7 * 8 ** (n - 1) - 1, np.array([1, 0, 0])
    while e:
        inv, d, e = gmul(inv, d, n) if e & 1 else inv, gmul(d, d, n), e >> 1
    return inv


@lru_cache(None)
def gwt(zeros, at, one, n):
    r = np.array([1, 0, 0])
    for u in zeros:
        r = gmul(r, gmul((gpoint(at) - gpoint(u)) % 2 ** n, ginv(tuple((gpoint(one) - gpoint(u)) % 2 ** n), n), n), n)
    return tuple(int(x) for x in r)


RK, RP, RQ, RG = Ring("K"), Ring("P", PP), Ring("q", Q), {n: Ring("G%d" % n, n=n) for n in (16, 17)}
RINGS = {R.name: R for R in (RK, RP, RQ, *RG.values())}
weights = lambda seed, rows, count, m: res(seed, "weights", rows * count, m).reshape(rows, count)


def decode(R, vals, f, need=None):
    """The polynomial of degree f on which 2f + 1 values lie, as f + 1 of them, and the holders that are off."""
    for part in combinations(sorted(vals), f + 1):
        pts = {j: vals[j] for j in part}
        off = [l for l in vals if l not in pts and R.at(pts, l) != vals[l]]
        if len(vals) - len(off) >= (need or 2 * f + 1):
            return pts, off
    return None, []


class Store(Holder):
    """What a holder computes from seeds, stored points of the key and a description."""

    def gsrc(s, label, count, n):
        out = np.zeros((count, 3), np.int64)
        for U, k in s.seeds.items():
            out = (out + res(k, label, count, 2 ** n)[:, None] * np.array(gwt(U, s.j, 0, n))) % 2 ** n
        return out

    def drawn(s, R, label, excl=(), at=0, only=None):
        return R.sum(R.mul(R.wt(U, s.j, at), R.draw(k, label)) for U, k in s.seeds.items() if not set(excl) & set(U) and (only is None or only in U))

    def known(s, R, label, excl): return R.sum(R.draw(k, label) for U, k in s.seeds.items() if not set(excl) & set(U))

    def word(s, label, P, j):
        """The wire whose value at j is the word of j over the senders P."""
        out = 0
        for U, k in s.seeds.items():
            if j not in U:
                z, r = j, 0
                for u in set(U) & set(P):
                    z = kmul(z, j ^ u)
                for t in range(len(P) - 1 - len(set(U) & set(P))):
                    r = kmul(r, j) ^ kval(k, label, t)
                out ^= kmul(kmul(z, r), weight(U, s.j, j, 0))
        return out

    def resp(s, a, c):
        """Points of mu + c s1, place by place in their lanes."""
        n, out = len(s.W.lanes), np.zeros(1280, np.int64)
        for t, at in enumerate(s.W.lanes):
            out[t::n] = ((s.src(("mu", a), 1280, Q, one=at) + times_q(np.array(c), s.lanes[t])) % Q)[t::n]
        return out

    def point(s, d):
        if d not in s.memo:
            kind = d[0]
            if kind == "w":
                v = s.drawn(RINGS[d[1]], d[2], d[3], d[4])
            elif kind == "p":
                v = int(s.src(d[1], d[2], PP, owner=d[4])[d[3]])
            elif kind == "num":
                u = s.src(("r", d[1]), 256, 2 ** 17, to=PP, mod=PP, coin=False)
                v = (sum(x * int(y) for x, y in zip(d[3], u)) + sum(x * int(y) for x, y in zip(d[4], s.gam)) + int(s.src(("mask", d[2]), 1, PP)[0])) % PP
            elif kind == "word":
                v = s.word(*d[1:])
            elif kind == "xsum":
                _, a, part, n, count, seed, t = d
                v = tuple(int(x) for x in weights(seed, 64, count, 2 ** n)[t] @ s.gsrc(("xm", a, part), count, n) % 2 ** n)
            elif kind == "musum":
                v = int((weights(d[2], 3, 1280, Q)[d[3]] * s.src(("mu", d[1]), 1280, Q) % Q).sum() % Q)
            elif kind == "lane":
                _, a, c, seed, t, lane = d
                x = s.resp(a, c)[lane::len(s.W.lanes)]
                v = int((weights(seed, 3, 1280, Q)[t][:len(x)] * x % Q).sum() % Q)
            s.memo[d] = v
        return s.memo[d]

    def value(s, R, wire): return R.add(R.sum(R.mul(c, s.point(d)) for c, d in wire[0]), wire[1])


def nodes(R, z): return [R.wt(tuple(u for u in (0, 1, 2) if u != i), z, i) for i in (0, 1, 2)]


def fold(R, X, Y, Z, masks, coins):
    """Folds values by two. masks: the values of the two inputs of each level."""
    one = 1
    for (g1, g2), z in zip(masks, coins):
        h, w = len(X) // 2, nodes(R, z)
        mix = lambda V: [R.add(R.mul(R.sub(one, z), a), R.mul(z, b)) for a, b in zip(V[:h], V[h:])]
        X, Y, Z = mix(X), mix(Y), R.sum([R.mul(w[0], R.sub(Z, g1)), R.mul(w[1], g1), R.mul(w[2], g2)])
    return X[0], Y[0], Z


def shape(R, j, st, X, Y):
    """The factors with the last mask, filled up to a power of two, and the masks of the levels."""
    mask = lambda n: ([(1, ("w", R.name, ("acct", j, st, R.name, n), (), 0))], 0)
    X, Y = X + [mask("last")], Y + [([], 0)]
    while len(X) & (len(X) - 1):
        X, Y = X + [([], 0)], Y + [([], 0)]
    return X, Y, [(mask((i, 1)), mask((i, 2))) for i in range(len(X).bit_length() - 1)]


def name_of(kid, j, kind, rows): return H("st", kid, j, kind, rows)


def prove(s, kind, rows, lie=None):
    """Steps 1 and 2 of an account. rows: ring -> (X, Y, Z), with the claim <X, Y> = Z at the point of s."""
    st, out = name_of(s.W.kid, s.j, kind, rows), {}
    for name, (X, Y, Z) in rows.items():
        R = RINGS[name]
        if not X:
            out[name] = ([], None)
            continue
        X, Y, masks = shape(R, s.j, st, X, Y)
        x, y, z = [s.value(R, w) for w in X], [s.value(R, w) for w in Y], s.value(R, Z)
        h, ins = H(st, name), []
        for m1, m2 in masks:
            n = len(x) // 2
            line = lambda V: [R.add(R.mul(R.sub(1, 2), a), R.mul(2, b)) for a, b in zip(V[:n], V[n:])]
            g1, g2 = R.sum(R.mul(a, b) for a, b in zip(x[n:], y[n:])), R.sum(R.mul(a, b) for a, b in zip(line(x), line(y)))
            if lie == "level" and not ins:
                g2 = R.add(g2, 1)
            ins.append((R.sub(g1, s.value(R, m1)), R.sub(g2, s.value(R, m2))))
            h = H(h, ins[-1])
            c = R.draw(h)
            (x, y, z) = [[R.add(R.mul(R.sub(1, c), a), R.mul(c, b)) for a, b in zip(V[:n], V[n:])] for V in (x, y)] + [fold(R, [0, 0], [0, 0], z, [(g1, g2)], [c])[2]]
        last = x[0]
        if lie == "fit" and y[0]:
            last = R.mul(z, kinv(y[0]) if R is RK else pow(y[0], -1, R.m))
        out[name] = (ins, last)
    return out


def summary(kid, j, kind, rows, proof):
    """What holders get: descriptions, coins, x and one constant for each ring."""
    st, out = name_of(kid, j, kind, rows), {}
    for name, (X, Y, Z) in rows.items():
        R, (ins, x) = RINGS[name], proof[name]
        if not X:
            out[name] = ([], [], Z[0], [], None, None, R.neg(Z[1]))
            continue
        X2, Y2, masks = shape(R, j, st, X, Y)
        if len(ins) != len(masks):
            return None
        h, coins = H(st, name), []
        for part in ins:
            h = H(h, part)
            coins.append(R.draw(h))
        th = R.draw(h, x, "theta")
        a, b, c = fold(R, [w[1] for w in X2], [w[1] for w in Y2], Z[1], ins, coins)
        out[name] = ([w[0] for w in X], [w[0] for w in Y], Z[0], coins, x, th, R.add(R.sub(R.mul(x, b), c), R.mul(th, R.sub(a, x))))
    return (kid, j, st, kind, out)


def answer(s, sm):
    """Step 4, on a summary whose signature was tested."""
    _, j, st, _, rows = sm
    out = {}
    for name, (X, Y, Z, coins, x, th, const) in rows.items():
        R = RINGS[name]
        z = s.value(R, (Z, R.zero))
        if X:
            X2, Y2, masks = shape(R, j, st, [(w, 0) for w in X], [(w, 0) for w in Y])
            a, b, c = fold(R, [s.value(R, w) for w in X2], [s.value(R, w) for w in Y2], z, [(s.value(R, m1), s.value(R, m2)) for m1, m2 in masks], coins)
            v = R.add(R.sub(R.mul(x, b), c), R.mul(th, a))
        else:
            v = R.neg(z)
        out[name] = R.sum([v, const, s.drawn(R, ("veil", j, H(sm), name), only=j)])
    return out


def places(V, h):
    """The open elements of a list up to the height h, from the view V: (name, ring, label of the pad, index, X, Y, linear part, constant)."""
    w = lambda label, excl=(): ("w", "K", label, excl, 0)
    S_, coin, out = V["S"], V["coin"], []
    num = lambda i: ("num", *V["pos"][i], *V["cw"][i])
    for t in (0, 1):
        out.append((("coin", t), RK, ("coin", V["d1"], 0, t), None, [], [], [(1, w(("kappa", coin, t)))], 0))
    for st in V["steps"]:
        d = st["d"]
        if st["first"]:
            for l in S_:
                out.append((("xi", l), RK, ("xi", d, 0, l), None, [([(1, w(("lam", coin, l, t)))], 0) for t in (0, 1)],
                            [([(1, w(("kappa", coin, t)))], V["kappa"][t]) for t in (0, 1)], [(1, w(("xi", coin, l), (l,)))], 0))
        if st["now"]:
            for g in S_[:V["f"] + 1]:
                for t in range(6):
                    out.append((("xp", st["now"][0], g, t), RP, ("xp", d, 0, g), (6, t), [([(1, ("p", ("lp", V["pos"][i][1], g), 6, t, None))], 0) for i in st["now"]],
                                [([(1, num(i))], (V["const"][i] - D) % PP) for i, D in zip(st["now"], st["reply"])], [(1, ("p", ("xp", V["pos"][st["now"][0]][1], g), 6, t, g))], 0))
        for i in st["now"]:
            if i < h:
                k, cell = V["pos"][i][1], V["cell"][i]
                for l in S_:
                    out.append((("seed", i, l), RK, ("seed", d, i, l), None, [([(1, w(("bm", k, cell)))], V["eb"][i])], [([(1, w(("delta", k, l), (l,)))], 0)], [(1, w(("sigma", k, l), (l,)))], 0))
        for i in st["new"]:
            out.append((("mask", i), RP, ("mask", d, i, 0), (1, 0), [], [], [(1, num(i))], V["const"][i]))
    return out


def pad_of(key, R, label, index, a, b):
    lab = (label, min(a, b), max(a, b))
    return kval(key, lab) if R is RK else int(res(key, lab, index[0], PP)[index[1]])


def omega(tag, pl):
    """One weight for each open element, by its number in one stream. The elements of K come first, and then those modulo P (specs/frazil-robust.md)."""
    return {p[0]: p[1].draw("omega", tag, n) for n, p in enumerate(sorted(pl, key=lambda p: p[1] is not RK))}


def sketch(key, R, pl, tag, a, b):
    w = omega(tag, pl)
    return R.sum(R.mul(w[p[0]], pad_of(key, R, p[2], p[3], a, b)) for p in pl if p[1] is R)


def statement(V, j, pl, tag, stag, sent, psi):
    """One row for each ring: the weighted terms less the open elements, plus sketches and their masks."""
    rows, w = {}, omega(tag, pl)
    for R in (RK, RP):
        if not any(p[1] is R for p in pl):
            continue
        L, X, Y, lin, const = lagrange(j, V["S"], R.m), [], [], [], 0
        for name, R2, _, _, xs, ys, li, c in pl:
            if R2 is R:
                o = w[name]
                oL = R.mul(o, L)
                X += [([(R.mul(oL, a), d) for a, d in x[0]], R.mul(oL, x[1])) for x in xs]
                Y += ys
                lin += [(R.mul(oL, a), d) for a, d in li]
                const = R.add(const, R.sub(R.mul(oL, c), R.mul(o, sent[name])))
        for l in V["S"]:
            if l != j:
                sign = 1 if j < l or R is RK else PP - 1
                lin.append((sign, ("w", R.name, ("sketch", R.name, stag, min(j, l), max(j, l)), (j, l), j)))
                const = R.add(const, R.mul(sign, psi[R.name, l]))
        rows[R.name] = (X, Y, ([(R.neg(a), d) for a, d in lin], R.neg(const)))
    return rows
