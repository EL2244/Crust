"""Ideal parts for enrol_signers_inputs.py: trees, pins, the two proofs, the engine of key generation and the cover of a release.

A share is one row of three values, each a linear form over the field of _inputs_kit. A tree is a word on 20 points under a label.
A proof shows one column of each tree. Its test reads all columns and asks for agreement on half of them, which stands for a cheater who repeats the hash for the columns.
"""
from _inputs_kit import *

ELL, LISTS, NPTS, CODE, CAP = 3, 2, 20, 1, 7      # values of a row, lists of a first record, points of a word, columns of an opening, largest committee
DOM, ZERO = list(range(101, 101 + NPTS)), bytes(32)


def kappa(code): return ELL + 2 * code + 1
def inv(x): return pow(int(x) % PRIME, -1, PRIME)
def H64(*a): return flow(64, "Hash", *a)
def vec(x): return np.array(list(x), object)
def dot(w, x): return sum((v * int(c) for c, v in zip(w, x, strict=True) if int(c) % PRIME), Lin())
def same(a, b): return a is not None and b is not None and len(a) == len(b) and all(Lin() + x == y for x, y in zip(a, b))


@functools.cache
def lag(xs, x):
    """The weights that interpolate from the points xs to x."""
    out = []
    for i, a in enumerate(xs):
        w = 1
        for b in xs[:i] + xs[i + 1:]:
            w = w * (x - b) * inv(a - b) % PRIME
        out.append(w)
    return tuple(out)


def numbers(count, *a):
    b = flow(4 * count, "numbers", *a)
    return [int.from_bytes(b[4 * i:4 * i + 4], "little") % (PRIME - 1) + 1 for i in range(count)]


def at(table, x): return dot(lag(tuple(range(1, len(table) + 1)), x), table)      # a row is its table at the nodes 1, 2, ..., and the first three hold the values
def word(tables, pts=DOM): return [[at(t, x) for x in pts] for t in tables]
def zed(x): return (x - 1) * (x - 2) * (x - 3) % PRIME
def point(label, root): g, z = numbers(2, "point", label, root); return g, 1000 + z % 30000
def pin(tables, gz): return sum((at(t, gz[1]) * pow(gz[0], r, PRIME) for r, t in enumerate(tables)), Lin())
def quotient(col, gz, y, x): return (sum((c * pow(gz[0], r, PRIME) for r, c in enumerate(col)), Lin()) - y) * inv(x - gz[1])
def column(*a): return numbers(1, "column", *a)[0] % NPTS


class World(Net):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.trees, n.cache, n.engine, n.repeat, n.key = {}, {}, n.rng.bytes(32), {}, n.secret(ELL)
        n.makers, n.fixed = {}, False
        n.board, n.tossed, n.ready, n.released, n.sent, n.signed, n.public = [], set(), [], set(), [], [], None

    def commit(n, label, w):
        root = H("root", label, w)
        n.trees[root] = (plain(label), w)
        return root

    def opened(n, label, root):
        t = n.trees.get(root)
        return t[1] if t and t[0] == plain(label) else None

    def pad(n, secret, label, code=CODE): return list(n.stream(secret, kappa(code), "pad", label))

    def left(n, form):
        """What is left of a form beside the view."""
        known = n.close()
        live = {v for (k, _, _), v in n.var.items() if k not in known} | set(n.keyvars)
        pivots = {}
        for i, f in enumerate(n.forms + [form]):
            r = {k: v for k, v in f.c.items() if k in live}
            while r and (lead := max(r)) in pivots:
                t, p = r[lead], pivots[lead]
                r = {k: v for k in r.keys() | p.keys() for v in [(r.get(k, 0) - t * p.get(k, 0)) % PRIME] if v}
            if r and i < len(n.forms):
                c = inv(r[max(r)])
                pivots[max(r)] = {k: v * c % PRIME for k, v in r.items()}
        return r

    def settle(n):
        """The cover of releases. Honest signers of one attempt whose pads the adversary cannot strip give one sum.
        For Graupel noise covers a sum that is the true value or a known one. For Moulin the MAC check does so for all sums. False public data take the cover off a true sum."""
        known, by = n.close(), {}
        for x in n.sent:
            by.setdefault(x["attempt"], []).append(x)
        n.sent = []
        for xs in by.values():
            groups = [[x] for x in xs]
            for x in xs:
                for y in xs:
                    a, b = (next(g for g in groups if z in g) for z in (x, y))
                    if a is not b and not {x["keys"].get(y["i"]), y["keys"].get(x["i"])} <= known:
                        a += b
                        groups = [g for g in groups if g is not b]
            for g in groups:
                if any(x["keys"].get(y["i"]) != y["keys"].get(x["i"]) and x["keys"].get(y["i"]) not in known for x in g for y in g if x is not y):
                    continue      # unequal pads do not cancel
                if any(k not in known for x in g for j, k in x["keys"].items() if j not in {y["i"] for y in g}):
                    continue      # a pad toward a place that sent nothing stays
                s = sum((x["value"] for x in g), Lin())
                true = not n.left(s - dot(g[0]["a"], n.key))
                if true and any(x["public"] != n.public for x in g) or not true and g[0]["signer"] == "graupel":
                    n.show(s)

    def falls(n, whole=True):
        n.settle()
        return n.fixes() >= (ELL if whole else 1)

    def dealt(n, sid, T, i):
        """The engine of key generation: the sums that receiver i gets, and at i = 0 the masks."""
        c = n.stream(n.engine, T * (ELL + LISTS), "dealt", sid).reshape(T, ELL + LISTS)
        if n.fixed:      # the sums of receiver 1 are numbers, so that a cheater there can compute on them
            c = np.array(list(c[:-1]) + [vec(Lin(v) for v in numbers(ELL + LISTS, "fixed", sid)) - sum(c[:-1])], object)
        v = [dot([pow(i, d, PRIME) if d else 1 for d in range(T)], c[:, k]) for k in range(ELL + LISTS)]
        return vec(v[:ELL]), vec(v[ELL:])


def listed(weights, tables): return [sum((dot(w, t[:ELL]) for w, t in zip(ws, tables)), Lin()) for ws in weights]


def agrees(U, comb, mask):
    head = tuple(DOM[:len(U)])
    return sum(dot(lag(head, x), U) - comb(k, x) == mask[k] for k, x in enumerate(DOM)) >= NPTS // 2


def first_parts(s, st, mroot, Y):
    """The statement, and the weights psi and chi of the proof on lists."""
    psi = numbers(len(st["lists"]), "psi", s.weighed(st), mroot)
    a = [[sum(p * ws[r][k] for p, ws in zip(psi, st["weights"])) % PRIME for k in range(ELL)] for r in range(2)]
    if Y is None:
        return a
    s1 = H("chi", s.stated(st), mroot, Y)
    chi = numbers(5, s1)

    def comb(W, M2, x):
        e = lag((1, 2, 3), x)
        phi = M2 + sum((W[r] * (sum(u * v for u, v in zip(e, a[r])) % PRIME) for r in range(2)), Lin()) - dot(e, Y)
        out = W[0] * chi[0] + W[1] * chi[1] + M2 * chi[2] + phi * (chi[3] * inv(zed(x)))
        return out + quotient(W, st["point"], st["pin"], x) * chi[4] if s.pinned() else out
    return psi, s1, comb


def prove_first(s, st, tables, M, M2):
    n, label = s.net, s.masked(s.ek, st)
    mw = word([M, M2])
    mroot = n.commit(label, mw)
    a = first_parts(s, st, mroot, None)
    Y = [M2[k] + tables[0][k] * a[0][k] + tables[1][k] * a[1][k] for k in range(ELL)]
    _, s1, comb = first_parts(s, st, mroot, Y)
    face = word(tables, DOM[:len(M)])
    U = [mw[0][k] + comb([face[0][k], face[1][k]], mw[1][k], DOM[k]) for k in range(len(M))]
    J, W = column(s1, U), n.trees[st["root"]][1]
    return dict(mroot=mroot, Y=Y, U=U, cols=[W[0][J], W[1][J], mw[1][J]])


def check_first(s, st, ek, label, p):
    n = s.net
    W, mw = n.opened(label, st["root"]), n.opened(s.masked(ek, st), p["mroot"])
    if W is None or mw is None or [len(W), len(mw), len(p["Y"]), len(p["U"])] != [2, 2, ELL, kappa(CODE)]:
        return False
    psi, s1, comb = first_parts(s, st, p["mroot"], p["Y"])
    J = column(s1, p["U"])
    if s.keeps("sum of Y") and not sum(p["Y"], Lin()) == dot(psi, st["lists"]):
        return False
    return same(p["cols"], [W[0][J], W[1][J], mw[1][J]]) and agrees(p["U"], lambda k, x: comb([W[0][k], W[1][k]], mw[1][k], x), mw[0])


def deal_comb(st, mroot, trees, off, T2):
    """trees lists the own trees, the pair trees of places outside the open set and the successor. Row 0 of each enters the relations, and all rows the test of degree and the pin."""
    s1 = H("deal", st, mroot)
    w, base = numbers(3 * len(trees) + len(st["c"]) + 1, s1), tuple(range(T2))

    def comb(cols, x):
        e, v = lag((1, 2, 3), x), iter(w)
        S = dot(e, off) + sum((c[0] * t["mu"] for t, c in zip(trees, cols) if "mu" in t), Lin())
        pads, out = {t["k"]: c[0] for t, c in zip(trees, cols) if "k" in t}, Lin()
        for t, c in zip(trees, cols):
            a, b, d = next(v), next(v), next(v)
            out += c[0] * a + (c[1] * b if len(c) > 1 else 0) + (quotient(c, t["point"], t["pin"], x) * d if t["pin"] is not None else 0)
        phi = (S - cols[-1][0]) * next(v)
        for k, c in sorted(st["c"].items()):
            lam = lag(base, k)
            phi += (S * lam[0] + sum((pads[b] * lam[b] for b in base[1:] if b in pads), Lin()) - pads.get(k, 0) - dot(e, c)) * next(v)
        return out + phi * inv(zed(x))
    return s1, comb


def prove_deal(n, st, trees, off, T2, ek, M, corrupt):
    """An honest dealer opens the columns of the tables that it has formed. A cheater opens those under the roots."""
    mw = word([M])
    mroot = n.commit(("mask", ek, H64("deal", st)), mw)
    s1, comb = deal_comb(st, mroot, trees, off, T2)
    faces = [word(t["tables"], DOM[:len(M)]) for t in trees]
    U = [mw[0][k] + comb([[r[k] for r in f] for f in faces], DOM[k]) for k in range(len(M))]
    J, true = column(s1, U), [corrupt and n.trees.get(t["root"], (0, None))[1] or word(t["tables"]) for t in trees]
    return dict(mroot=mroot, U=U, cols=[[r[J] for r in w] for w in true])


def check_deal(n, st, trees, off, T2, ek, p):
    ws, mw = [n.opened(t["label"], t["root"]) for t in trees], n.opened(("mask", ek, H64("deal", st)), p["mroot"])
    if mw is None or any(w is None or len(w) != t["rows"] for w, t in zip(ws, trees)) or len(p["U"]) != kappa(CODE) or len(p["cols"]) != len(ws):
        return False
    s1, comb = deal_comb(st, p["mroot"], trees, off, T2)
    J = column(s1, p["U"])
    return all(same(c, [r[J] for r in w]) for c, w in zip(p["cols"], ws)) and agrees(p["U"], lambda k, x: comb([[r[k] for r in w] for w in ws], x), mw[0])
