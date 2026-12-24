"""Values, profiles and programs for resets_seeds_inputs.py (Tables A to D in proofs/resets-seeds.md).

Values lie in one small field. A value is a number with its first derivatives in the entries of streams. Parties send values, replies are numbers,
and the rank of the derivatives in the view decides what the adversary learns (up to finitely many solutions).
In the world Exact a value also carries its polynomial in these entries, and a value counts as learned only if linear algebra on the numbers of the view gives it.
"""
from itertools import combinations

from _inputs_kit import PRIME, H, Lin, Net, Party, Refused, controls, flow, step, xor

inv = lambda x: pow(x % PRIME, -1, PRIME)
number = lambda *a: int.from_bytes(flow(8, "number", *a), "little") % (PRIME - 1) + 1
val = lambda x: x.c.get(0, 0) if isinstance(x, Lin) else x % PRIME
total = lambda xs: sum(xs, Lin(0))
arc = lambda who, n, at=0: tuple(sorted(who[(at + i) % len(who)] for i in range(n)))


def prod(xs):
    out = 1
    for x in xs:
        out = out * x % PRIME
    return out


def lagrange(x, node, nodes): return prod((x - m) * inv(node - m) for m in nodes if m != node)
def phi(Z, j, s): return lagrange(j + 1, -s, [-s] + [u + 1 for u in Z])      # holder j has the point j + 1, and slot s the point -s
def weight(j, who, s): return lagrange(-s, j + 1, [l + 1 for l in who])
def worth(m): return prod(x for _, x in m)      # a monomial is a tuple of pairs (entry, value)


def terms(a):
    """The constant and the monomials of the polynomial that a value carries."""
    d = {k: v for k, v in a.c.items() if isinstance(k, tuple)} if isinstance(a, Lin) else {}
    return (val(a) - sum(v * worth(k) for k, v in d.items())) % PRIME, d


def times(A, B):
    out = {}
    for k, v in A.items():
        for l, w in B.items():
            m = tuple(sorted(k + l))
            out[m] = (out.get(m, 0) + v * w) % PRIME
    return out


def mul(a, b):
    out, (a0, A), (b0, B) = a * val(b) + b * val(a) - val(a) * val(b), terms(a), terms(b)
    if not A and not B:
        return out
    poly = times(A | {(): a0}, B | {(): b0})
    return Lin({k: v for k, v in out.c.items() if not isinstance(k, tuple)} | {k: v for k, v in poly.items() if k})


def xors(xs, size=32):
    out = bytes(size)
    for x in xs:
        out = xor(out, x)
    return out


class World(Net):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.names, n.procs, n.count = {}, {}, 0

    def on(n, rule):
        """A rule on labels or a premise of the game."""
        n.met.add(rule)
        return rule not in n.drop

    def draw(n, key, *label):
        return Lin({0: number(key, label), n.var.setdefault((key, repr(label), 0), len(n.var) + 1): 1})

    def hash(n, parents, *label, size=32):
        """A key that the adversary knows once it knows these strings."""
        out = flow(size, "hash", parents, label)
        n.rule(parents, out)
        return out

    def learns(n, *forms):
        """The number of independent sums of these forms that the view fixes."""
        known, piv = n.close(), {}
        hidden = {v for (k, _, _), v in n.var.items() if k not in known}
        def reduce(x, keep):
            r, left = {k: v for k, v in x.c.items() if k in hidden}, {}
            while r:
                lead = max(r)
                t, p = r[lead], piv.get(lead)
                if p is None:
                    if keep:
                        piv[lead] = {k: v * inv(t) % PRIME for k, v in r.items()}
                        return True
                    left[lead] = r.pop(lead)
                    continue
                r = {k: v for k in r.keys() | p.keys() for v in [(r.get(k, 0) - t * p.get(k, 0)) % PRIME] if v}
            return False
        for x in n.forms:
            reduce(x, True)
        return sum(not reduce(x, True) for x in forms)

    def hold(n, name, j, proc): n.procs.setdefault(name, {}).setdefault(j, set()).add(proc)

    def covered(n, C):
        """The budgets of Table 2, on each name that all honest preparers have joined."""
        for name, (p, prog, guards, who) in n.names.items():
            at = n.procs[name]
            if all(j in at for j in who if j not in C):
                b = sum(j in C or len(at[j]) > 1 for j in guards)
                rule = "lean budget in key generation" if prog == "key" else "lean budget in batches"
                if b >= len(guards) or p.lean and b > p.N - p.k and n.on(rule):
                    n.refused.append(("game", "copy", rule if b < len(guards) else "budget"))
                    return False
        return True


class Exact(World):
    """Each monomial in hidden entries is an unknown, and all factors are public. A sum of entries that the view fixes is put into the products, and the elimination starts again."""

    def draw(n, key, *label):
        x = super().draw(key, *label)
        return x if key in n.known else x + Lin({((max(x.c), val(x)),): 1})

    def learns(n, *forms):
        known = n.close()
        hidden = {v for (k, _, _), v in n.var.items() if k not in known}
        def put(r, sub):
            out = {}
            for m, c in r.items():
                p = {(): c}
                for u in m:
                    p = times(p, sub(u))
                for k, v in p.items():
                    out[k] = (out.get(k, 0) + v) % PRIME
            return {k: v for k, v in out.items() if k and v}
        rows, goals = ([put(terms(x)[1], lambda u: {(u,): 1} if u[0] in hidden else {(): u[1]}) for x in xs] for xs in (n.forms, forms))
        while True:
            factor, piv = {u for r in rows + goals for m in r if len(m) > 1 for u in m}, {}
            def new(r):
                while r:
                    lead = max(r, key=lambda m: (len(m) == 1 and m[0] not in factor, len(m), m))
                    t, p = r[lead], piv.get(lead)
                    if p is None:
                        piv[lead] = {k: v * inv(t) % PRIME for k, v in r.items()}
                        return True
                    r = {k: v for k in r.keys() | p.keys() for v in [(r.get(k, 0) - t * p.get(k, 0)) % PRIME] if v}
                return False
            for r in rows:
                new(r)
            fixed = sorted((m for m in piv if len(m) == 1 and m[0] in factor), reverse=True)
            if not fixed:
                return sum(not new(r) for r in goals)
            rows = list(piv.values())
            for m in fixed:      # the entry m is the value of its row less the other entries
                by = {k: -v % PRIME for k, v in piv[m].items() if k != m} | {(): sum(v * worth(k) for k, v in piv[m].items()) % PRIME}
                rows, goals = ([put(r, lambda u: by if u == m[0] else {(u,): 1}) if any(m[0] in k for k in r) else r for r in xs] for xs in (rows, goals))


BASE = dict(N=5, f=1, k=1, T=3, form="cores", fold=False, gates={}, late=False, round=None, noters=None, parts={}, lean=False, second=False, approve=False, dealt=False, whole=False, tag=32, change=(), cap=1 << 20)


class Prof:
    """A profile. 'gates' gives the gate of a place by its name: wide, seal, fresh or none. 'change' names changes of the programs."""

    def __init__(p, **d):
        p.fields = BASE | d
        p.__dict__.update(p.fields)
        p.hash, p.all = H("profile", p.fields), tuple(range(p.N))
        p.covers = list(combinations(p.all, p.k + 1)) if p.k > 1 else []

    def gate(p, name): return p.gates.get(name, p.gates.get("all", "seal"))


def test_profile(s, p):
    """Table A. Tests of the plain forms raise with no name of a rule."""
    s.base(2 * p.f + 1 <= p.N and 1 <= p.k <= min(p.N - 2 * p.f, p.f + 1) and p.f < p.T <= p.N and (p.fold or p.N > 3 * p.f) and all(len(Z) <= p.f for ps in p.parts.values() for _, Z in ps), "sizes")
    s.need(late_bytes_not_in_the_plain_form=not p.late or p.form != "plain", lean_for_Yedoma_only=not p.lean or p.form == "yedoma", lean_among_all_holders=not p.lean or p.T == p.N,
           tags_of_24_bytes_or_more=p.tag >= 24, no_fresh_place_on_dealt_values=not p.dealt or "fresh" not in p.gates.values())
    s.base(not p.late or p.form != "yedoma", "no seed")


def program(s, r):
    """It draws the sources and lists the places. A form gives, for each slot, its products and its linear part."""
    p, prog, pl, w, pub = r["p"], r["prog"], [], r["w"], r["pub"]
    who, f, slots, S = r["who"], p.f, range(p.k), r["S"]
    src = lambda name, t=0, owner=None, also=(): s.source(r, name, [t, *also], owner)
    rest = tuple(j for j in who if j not in S) + tuple(S)      # panels take the parties outside S first
    def place(rd, kind, name, t, form, by=None, grp=None, to=None, senders=None, lifted=False, at=None, seed=False):
        grp = grp if p.k > 1 and len(who) == p.N else None
        wide = kind == "loose" or kind in ("kept", "open") and name in ("x", "y", "v", "l", "eu", "w", "b", "fetch")
        pl.append(dict(r=rd, kind=kind, id=(name, t), t=t, form=form, by=by, to=to, grp=grp, lifted=lifted, at=at or name, seed=seed,
                       who=(by,) if by is not None else senders or (who if grp else arc(rest, (2 * f if wide else f) + 1))))
    one = lambda t, prods=(), lin=Lin(0): {t: (list(prods), lin)}
    if prog == "key":
        for t in slots:
            src(("s", t), t), src(("e", t), t), src(("a", t), t)
            place(1, "kept", "x", t, lambda t=t: one(t, [(w["a", t][t], w["a", t][t])]), grp="x")
            place(3, "open", "t", t, lambda t=t: one(t, lin=w["s", t][t] * number(pub["rho", 0], t) + w["e", t][t]), grp="t")
        src("rho")
        [src(("K", v), 0, v) for v in who]
        place(2, "open", "rho", 0, lambda: one(0, lin=w["rho"][0]), grp="rho" if "packed rho" in p.change else None)
        r["outs"] = [(n, t) for t in slots for n in "se"] + [("K", v) for v in who]
    elif prog == "run":
        c = lambda: number("challenge", r["msg"], [pub["top", t] for t in slots])
        for t in slots:
            place(1, "open", "top", t, lambda t=t: one(t, lin=w["w", t][t]), **dict(senders=r["A"]) if "Top on a panel" in p.change else dict(grp="top"))
            if t and "short Fetch" in p.change:
                continue
            place(2, "kept", "fetch", t, lambda t=t: one(t, [(w["b", t][t] * c(), w["e", t][t])]), grp="fetch", senders=who)
            place(3, "open", "shift", t, lambda t=t: one(t, lin=w["zeta", t][t] + w["fetch", t][t]), senders=who)
        r["c"], r["outs"] = c, []
    elif p.form == "yedoma":
        src("h"), src("y"), src("xi")
        place(1, "open", "h", 0, lambda: one(0, lin=w["h"][0]))
        for t in slots:
            src(("a", t), t), src(("u", t), t), src(("zeta", t), t)
            place(1, "kept", "w", t, lambda t=t: one(t, [(w["a", t][t], w["u", t][t])]), grp="w")
            place(2, "kept", "b", t, lambda t=t: one(t, [(w["w", t][t], w["u", t][t])]), grp="b")
        place(2, "open", "D", 0, lambda: one(0, lin=w["xi"][0] + w["y"][0] * pub["h", 0]), grp="D")
        r["outs"] = ["y"] + [(n, t) for t in slots for n in ("w", "b", "zeta")]
    elif p.form == "frazil":
        last = p.k - 1
        src("mu"), src("r"), src("square"), src("lift"), src("o"), src("u", last)
        place(1, "open", "square", 0, lambda: one(0, lin=w["square"][0]))
        for t in slots:
            src(("a", t), t), src(("b", t), t), src(("c", t), t)
            place(1, "kept", "x", t, lambda t=t: one(t, [(w["a", t][t], w["b", t][t])]), grp="x")
            place(2, "kept", "y", t, lambda t=t: one(t, [(w["x", t][t], w["c", t][t])]), grp="y")
        place(2, "kept", "l", 0, lambda: one(0, [(w["x", 0][0], w["b", 0][0])]), grp="l", lifted=True)
        place(3, "open", "eu", 0, lambda: one(0, [(w["s", 0][0], w["y", 0][0])], -w["r"][0]), grp="eu")
        place(3, "kept", "v", last, lambda: one(last, [(w["y", last][last], w["u"][last])]), grp="eu" if "one bundle" in p.change else "v")
        place(3, "open", "eo", 0, lambda: one(0, lin=w["o"][0] + w["l", 0][0] * pub["square", 0]))
        r["outs"] = ["mu", ("y", 0), ("v", last)]
    else:
        d = r["dealer"]
        src("coin"), src("xi"), src("b"), src("n", 0, d), src("n2", 0, d)
        if "slice" in r:
            s.dealt(r)
        place(1, "open", "coin", 0, lambda: one(0, lin=w["coin"][0]))
        place(1, "input", "a", 0, lambda: r["known"]["n"], by=d)
        place(2, "input", "q", 0, lambda: r["known"]["n2"] * pub["coin", 0], by=d)
        place(2, "input", "q2", 0, lambda: r["known"]["n"] * pub["coin", 0], by=d, at="q" if not s.keeps("a position for each fresh place") else None)
        place(2, "kept", "x", 0, lambda: one(0, [(w["a", 0][0], w["b"][0])], w["set"][0] if p.dealt else Lin(0)))
        place(3, "kept", "y", 0, lambda: one(0, [(w["x", 0][0], w["b"][0])], w["q", 0][0]))
        for j in S:
            if p.form == "plain":
                place(1, "input", ("v", j), 0, lambda: s.noise(r, "v"), by=j, seed=True)
            if "late input" in p.change:
                place(2, "input", ("vv", j), 0, lambda: s.noise(r, "v"), by=j, seed=True)
            place(3, "loose", ("tag", j), 0, lambda j=j: one(0, [(w["K", j][0], w["x", 0][0])]), to=j, at=("tag", j))
        place(1 if "early sum" in p.change else 2, "sum", "J", 0, lambda: s.noise(r, "y") + w["xi"][0] * weight(s.j, S, 0), senders=tuple(S), seed=True)
        r["outs"] = [("y", 0), "xi"]
    r["r0"] = max(x["r"] for x in pl)
    if p.late and prog == "batch":
        r["late"] = p.round or (r["r0"] if p.form == "frazil" else 1)
        r["noters"] = p.noters or (who if p.form == "frazil" else tuple(S))
        for j in r["noters"]:
            place(r["late"], "note", ("late", j), 0, lambda: r["string"], by=j)
    r["pl"] = pl
