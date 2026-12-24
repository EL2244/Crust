"""The world of robust_paper_inputs.py: a small prime field, streams as forms, wires as plain data, and the steps that need no state.

A value that a key gives is a variable with a number behind it. Messages carry forms in these variables, and a party reads only their numbers.
The adversary sees each form that is sent. learns() says whether the numbers that it has seen fix the number of another form.
"""
from functools import lru_cache
from itertools import combinations

from _inputs_kit import PRIME as P, H, Lin, Net, Party, Refused, controls, flow, plain, rising, step, wire

inv = lambda a: pow(a % P, -1, P)
slot = lambda s: (1 - s) % P
num = lambda *a: int.from_bytes(flow(8, "num", a), "little") % P
coins = lambda n, *a: [num(i, *a) for i in range(n)]
unit = lambda *a: 1 + num(*a) % (P - 1)
root = lambda e: (lambda r: r if r * r % P == e % P and r else None)(pow(e, (P + 1) // 4, P))


def prod(xs):
    o = 1
    for x in xs: o = o * x % P
    return o


@lru_cache(None)
def lag(x, node, nodes): return prod(x - m for m in nodes if m != node) * inv(prod(node - m for m in nodes if m != node)) % P
def phi(Z, s, l): return lag(l, slot(s), (slot(s),) + tuple(Z))
def L(j, s, panel): return lag(slot(s), j, tuple(panel))
def at(x, pts): return sum(lag(x % P, n, tuple(pts)) * v for n, v in pts.items()) % P


def fit(f, values, need):
    """The polynomial of degree f through 'need' or more of the numbers, and the holders that are off."""
    for base in combinations(sorted(values), f + 1):
        pts = {j: values[j] for j in base}
        off = {j for j in values if at(j, pts) != values[j]}
        if len(values) - len(off) >= need: return pts, off


def lsum(xs, start=0):
    """A sum of forms."""
    out = dict((Lin(0) + start).c)
    for x in xs:
        for k, v in (x.c if isinstance(x, Lin) else {0: x}).items(): out[k] = out.get(k, 0) + v
    return Lin(out)


class Stop(Exception):
    """A batch or run ends at a public test."""


class World(Net):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.seed, n.value, n.base, n.owner, n.ids, n.sums, n.truth = seed, {0: 1}, {0: ()}, {}, {}, {}, {}

    def x(n, key, label, i=0):
        k = (key, repr(label), i)
        if k not in n.ids:
            v = n.ids[k] = len(n.value); n.value[v], n.base[v], n.owner[v] = num(*k), (v,), key
        return Lin({n.ids[k]: 1})

    def mul(n, a, b):
        a, b, out = Lin(0) + a, Lin(0) + b, {}
        for u, c in a.c.items():
            for v, d in b.c.items():
                m = tuple(sorted(n.base[u] + n.base[v]))
                if len(m) > 1 and m not in n.ids:
                    w = n.ids[m] = len(n.value); n.value[w], n.base[w] = prod(n.value[t] for t in m), m
                w = n.ids[m] if len(m) > 1 else m[0] if m else 0
                out[w] = (out.get(w, 0) + c * d) % P
        return Lin(out)

    def val(n, a): return sum(c * n.value[v] for v, c in a.c.items()) % P if isinstance(a, Lin) else a % P
    def ring(n, a): return isinstance(a, Lin) or type(a) is int and 0 <= a < P

    def key(n, form):
        """The bytes of a key that is an element of the field. The adversary has them once it learns the element."""
        k = H("element", n.val(form)); n.sums.setdefault(k, form)
        return k

    def cut(n, form, known):
        r = {}
        for v, c in form.c.items():
            m = tuple(t for t in n.base[v] if n.owner[t] not in known)
            if m: r[m] = (r.get(m, 0) + c * prod(n.value[t] for t in n.base[v] if n.owner[t] in known)) % P
        return {m: c for m, c in r.items() if c}

    def learns(n, *forms, some=False):
        """True if the view fixes each of these forms, or with some=True one sum of them. Products of hidden values count as unknowns of their own."""
        def rest(r, piv, add):
            while r:
                lead = max(r, key=lambda m: (len(m), m))
                if lead not in piv:
                    if add: t = inv(r[lead]); piv[lead] = {m: c * t % P for m, c in r.items()}
                    return r
                t, p = r[lead], piv[lead]
                r = {m: c for m in r.keys() | p.keys() for c in [(r.get(m, 0) - t * p.get(m, 0)) % P] if c}
            return r
        while True:
            known, piv = n.close(), {}
            for x in n.forms: rest(n.cut(x, known), piv, True)
            new = [k for k, x in n.sums.items() if k not in known and not rest(n.cut(x, known), piv, False)]
            if not new: return (any if some else all)([not rest(n.cut(Lin(0) + x, known), piv, some) for x in forms])
            n.known.update(new)


# ---- Wires are plain data: (constant, ((atom, factor), ...)). Sources and stored wires name their slot last.
def W(atom=None, const=0): return (const % P, ((atom, 1),) if atom else ())
def times(w, c): return (w[0] * c % P, tuple((a, x * c % P) for a, x in w[1] if x * c % P))
def to(w, s): return (w[0], tuple((a[:-1] + (s,), c) for a, c in w[1]))


def add(*ws):
    t = {}
    for w in ws:
        for a, c in w[1] if isinstance(w, tuple) else (): t[a] = (t.get(a, 0) + c) % P
    return (sum(w[0] if isinstance(w, tuple) else w for w in ws) % P, tuple((a, c) for a, c in t.items() if c))


def sub(a, b): return add(a, times(b, -1) if isinstance(b, tuple) else -b)
def src(fam, label, i=0, s=1): return W(("src", fam, label, i, s))
def word(fam, label, i, Q, sigma, j): return W(("word", fam, label, i, Q, sigma, j))


class Seeds:
    """What a holder, or the judge of a play with j = 0, computes from one set-up. A family is ("all",), ("derived", kid, list), ("low", E) or ("batch", rid)."""

    def __init__(s, n, j, N, f, su, seeds, keeps): s.n, s.j, s.N, s.f, s.su, s.k, s.keeps, s.memo = n, j, N, f, su, seeds, keeps, {}
    def degree(s, fam): return s.f - len(fam[1]) if fam[0] == "low" else s.f
    def bkey(s, U, rid): return s.n.x(s.k[U], (s.su, "batch", rid))

    def family(s, fam):
        """Triples of key, set and zeros of the factor."""
        if fam not in s.memo:
            if fam[0] == "all": out = [(k, U, U) for U, k in s.k.items()]
            elif fam[0] == "low": out = [(k, U, tuple(u for u in U if u not in fam[1])) for U, k in s.k.items() if set(fam[1]) <= set(U)]
            elif fam[0] == "batch": out = [(s.n.key(s.bkey(U, fam[1])), U, U) for U in s.k]
            else:
                _, kid, Q = fam
                if s.j not in (0, *Q): raise Refused("not held")
                first = lambda U: next(V for V in combinations(Q, s.f) if set(U) & set(Q) <= set(V))
                label = lambda V: (s.su, "derive", kid, Q if s.keeps("list in a derived seed") else (), V)
                out = [(s.n.key(sum(s.n.x(k, label(V)) for U, k in s.k.items() if set(U) & set(Q) <= set(V) and (s.keeps("all sets under a derived seed") or first(U) == V))), V, V) for V in combinations(Q, s.f) if s.j not in V and (s.j in Q or s.j == 0)]
            s.memo[fam] = out
        return s.memo[fam]

    def share(s, atom, U, key, x):
        """The part of the set U in a word, at the place x of its sender."""
        _, fam, label, i, Q, sigma, _ = atom
        zero = [slot(t) for t in sigma] + [u for u in Q if u in U]
        return prod(x - z for z in zero) * lsum((s.n.x(key, (s.su, label, i), t) * pow(x, t, P) for t in range(len(Q) - len(zero))), Lin(0))

    def atom(s, a, l):
        """The point at l, which is the own number, or any place for the judge of a play."""
        if (a, l) not in s.memo: s.memo[a, l] = s.form(a, l)
        return s.memo[a, l]

    def form(s, a, l):
        if a[0] == "src": return lsum((s.n.x(k, (s.su, a[2]), a[3]) * phi(Z, a[4], l) for k, U, Z in s.family(a[1]) if l not in Z), Lin(0))
        if a[0] == "word": return lsum((s.share(a, U, k, a[6]) * (phi(Z, 1, l) * inv(phi(Z, 1, a[6]))) for k, U, Z in s.family(a[1]) if l not in Z and a[6] not in U), Lin(0))
        if a[0] == "set": return lsum((s.n.x(k, (s.su, a[2]), a[3]) * phi(Z, 1, l) for k, U, Z in s.family(a[1]) if U == a[4] and l not in Z), Lin(0))
        if a[0] == "bkey": return s.bkey(a[2], a[1]) * phi(a[2], 1, l) if l not in a[2] else Lin(0)
        if a[0] == "kB": return lsum((s.n.x(k, (s.su, "key", a[2], a[3])) * phi(U, 1, l) for k, U, _ in s.family(a[1]) if l not in U and not set(U) & set(a[3])), Lin(0))
        raise Refused("wire")

    def kB(s, fam, name, B): return s.n.key(lsum((s.n.x(k, (s.su, "key", name, B)) for k, U, _ in s.family(fam) if not set(U) & set(B)), Lin(0)))

    def veil(s, fam, j, sm):
        out = lsum((s.n.x(k, (s.su, "veil", j, sm)) * phi(U, 1, s.j) for k, U, _ in s.family(fam if fam[0] == "derived" and s.keeps("veil on derived seeds") else ("all",)) if j in U), Lin(0))
        for k, U, Z in s.family(fam) if fam[0] == "low" and fam[1] and s.keeps("wider veil") else ():
            zero = set(Z) | {j}
            out += prod(s.j - z for z in zero) * lsum((s.n.x(k, (s.su, "veil", j, sm), 1 + t) * pow(s.j, t, P) for t in range(s.f + 1 - len(zero))), Lin(0))
        return out


# ---- One fold on all products at once, for checks and for accounts. A row is (products, linear part).
def joined(rows, w, x0):
    X = [times(a, o) for o, (ps, _) in zip(w, rows) for a, _ in ps] + [x0]
    Y = [b for ps, _ in rows for _, b in ps] + [W()]
    return X, Y, times(add(W(), *[times(lin, o) for o, (_, lin) in zip(w, rows)]), -1)


def mix(V, x): return add(W(), *[times(v, lag(x % P, m, tuple(range(len(V))))) for m, v in enumerate(V)])


def folded(X, Y, Z, G, z):
    """G holds the kept wires at the nodes 1 to 2b - 2."""
    b = len(X); G = [sub(Z, add(W(), *G[:b - 1]))] + G
    return mix(X, z), mix(Y, z), mix(G, z)


def fill(rows, fam, j, st, ins):
    """Puts a mask plus its public value in the place of each input."""
    one = lambda w: add(W(const=w[0]), *[times(add(src(fam, ("input", j, st), a[1]), ins[a[1]]) if a[0] == "input" else W(a), c) for a, c in w[1]])
    return [([(one(a), one(b)) for a, b in ps], one(lin)) for ps, lin in rows]


def account(fam, j, st, rows, ins, parts=None, read=None):
    """The wire of an account, from its summary. parts holds the kept values less masks, and x. The prover gives read and gets parts."""
    mask = lambda i: src(fam, ("acct", j, st), i)
    X, Y, Z = joined(fill(rows, fam, j, st, ins), coins(len(rows), "weights", st, ins), mask(0))
    if len(X) == 1: return () if read else times(Z, -1)
    e = tuple(read([(mix(X, m), mix(Y, m))], times(mask(m), -1)) for m in range(1, 2 * len(X) - 1)) if read else parts[0]
    h = H(st, ins, e)
    X, Y, Z = folded(X, Y, Z, [add(mask(1 + i), v) for i, v in enumerate(e)], 99 + num(h) % (P - 99))
    if read: return e, read([], X)
    return add(times(Y, parts[1]), times(Z, -1), times(sub(X, parts[1]), num(h, parts[1])))


def atoms(rows): return {a for ps, lin in rows for w in [lin, *[x for p in ps for x in p]] for a, _ in w[1]}
