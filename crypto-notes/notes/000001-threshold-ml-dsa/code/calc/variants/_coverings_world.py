"""Values, families and profiles for coverings_inputs.py (Tables A to D in proofs/seed-engine-coverings.md).

Values lie in one small field. A value is a form in the entries of streams, of degree two at most, and each entry also has a number. Parties send forms, replies are numbers,
and the rank of the view decides what the adversary learns.
"""
from itertools import combinations

from _inputs_kit import PRIME, H, Lin, Net, Party, Refused, controls, flow, rising, step, xor

BIG = 1 << 48
inv = lambda x: pow(x % PRIME, -1, PRIME)
number = lambda *a: int.from_bytes(flow(8, "number", *a), "little") % (PRIME - 1) + 1


def prod(xs):
    out = 1
    for x in xs:
        out = out * x % PRIME
    return out


def phi(Z, j, a=0): return prod((j - u) * inv(a - u - 1) for u in Z)      # holder j has the point j + 1
def weight(j, who, a=0): return prod((a - l - 1) * inv(j - l) for l in who if l != j)
def node(m, n, z): return prod((z - i) * inv(m - i) for i in range(n) if i != m)


def times(x, y):
    out = {}
    for a, s in x.c.items():
        for b, t in y.c.items():
            k = a + b if not a or not b else BIG + (min(a, b) << 24) + max(a, b)
            assert a < BIG and b < BIG or not a or not b
            out[k] = out.get(k, 0) + s * t
    return Lin(out)


def held(d, k):
    if k not in d:
        raise Refused("not held")
    return d[k]


class World(Net):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.val, n.locks, n.piv = {0: 1}, [], {}

    def on(n, rule):
        """A rule on labels or programs, which all parties read alike."""
        n.met.add(rule)
        return rule not in n.drop

    def draw(n, key, *label, pad=0):
        v = number(key, label)
        if key in n.known:
            return Lin(v)
        at = n.var.setdefault((key, repr(label), 0), len(n.var) + 1 + (pad << 23))
        n.val[at] = v
        return Lin({at: 1})

    def value(n, x): return sum(t * (n.val[k] if k < BIG else n.val[k - BIG >> 24] * n.val[k & (1 << 24) - 1]) for k, t in x.c.items()) % PRIME if isinstance(x, Lin) else x % PRIME

    def lock(n, keys, *label):
        """A value under keys that are themselves values. It opens once the adversary learns them all."""
        k = H("lock", [n.value(x) for x in keys], label)
        n.locks.append((keys, k))
        return n.draw(k, "lock")

    def strip(n, x, open_, sub):
        """Drops what is known, and writes each factor of a product as the view so far gives it."""
        out = {}
        for k, t in x.c.items():
            if k >= BIG:
                a, b = ({0: n.val[y]} if y in open_ else sub.get(y) or {y: 1} for y in (k - BIG >> 24, k & (1 << 24) - 1))
                for m, u in times(Lin(a), Lin(b)).c.items():
                    out[m] = (out.get(m, 0) + t * u) % PRIME
            elif k not in open_:
                out[k] = (out.get(k, 0) + t) % PRIME
        return {k: t for k, t in out.items() if t and k}

    def reduce(n, r):
        left = {}
        while r:
            lead = max(r)
            p, t = n.piv.get(lead), r[lead]
            if p is None:
                left[lead] = r.pop(lead)
                if not n.asking:
                    left.update(r)
                    n.piv[lead] = {k: v * inv(t) % PRIME for k, v in left.items()}
                    return left
                continue
            r = {k: v for k in r.keys() | p.keys() for v in [(r.get(k, 0) - t * p.get(k, 0)) % PRIME] if v}
        return left

    def learns(n, *forms, related=False, every=False):
        """True if the view fixes one of these forms, with 'every' all of them, or with 'related' a sum of multiples of two."""
        sub, seen, kept = {}, None, []
        factors = {y for x in [*n.forms, *forms] for k in x.c if k >= BIG for y in (k - BIG >> 24, k & (1 << 24) - 1)}
        while True:
            known = n.close()
            open_, n.piv, n.asking = {v for (k, _, _), v in n.var.items() if k in known}, {}, False
            for x in kept + n.forms:
                n.reduce(n.strip(x, open_, sub))
            n.asking = True
            fixed = lambda x: not n.reduce(n.strip(x, open_, sub))
            n.tell(*[k for keys, k in n.locks if all(map(fixed, keys))])
            sub = {y: r | {0: n.val[y] - n.value(Lin(r))} for y in factors - open_ for r in [n.reduce({y: 1})]}
            kept = [Lin(r) for k, r in n.piv.items() if k < 1 << 23]
            if (len(n.known), len(kept)) == seen:
                left = [n.reduce(n.strip(x, open_, sub)) for x in forms]
                unit = [{k: t * inv(r[max(r)]) % PRIME for k, t in r.items()} for r in left if r]
                return not unit if every else len(unit) < len(left) or related and unit[0] == unit[1]
            seen = len(n.known), len(kept)


LINES = sorted({tuple(sorted(3 * ((x + t * u) % 3) + (y + t * v) % 3 for t in range(3))) for x in range(3) for y in range(3) for u, v in ((0, 1), (1, 0), (1, 1), (1, 2))})
MORE = sorted({tuple(sorted(g[j] for j in U)) for U in LINES for g in (range(9), (0, 1, 3, 2, 4, 6, 5, 8, 7), (0, 3, 5, 1, 2, 7, 8, 4, 6))})
covers = lambda fam, n, f: all(any(set(C) <= set(U) for U in fam) for C in combinations(range(n), f))
separates = lambda fam, n, f: all(set.intersection(set(range(n)), *[set(U) for U in fam if set(C) <= set(U)]) == set(C) for C in combinations(range(n), f))
arc = lambda who, n, at=0: tuple(sorted(who[(at + i) % len(who)] for i in range(min(n, len(who)))))
BASE = dict(N=9, M=9, f=2, d=3, T=7, form="second", U=LINES, plus=None, sets=None, rule="true", code=[(0, 1, 3), (1, 2, 4)], free=False, leaders=None, named=None, groups="true", fold=True, fixed=False,
            parts=None, short={}, program=(), dealers={}, reading=None, columns=None, more=0, blocks=None, origin="run", keys=tuple("key %d" % j for j in range(9)))
FORMS = ("second", "low", "first", "points", "packed", "run")


class Prof:
    """A profile, and what follows from it. 'short' cuts a count of the rule for roles, 'program' names changes of the programs, 'reading' picks another reading of one step, 'columns' gives the factors of the dealers in a code with one row, and 'more' counts further places of the low part in step 8 by points, which lie in T blocks with runs of openers in a cycle. 'blocks' gives the block of each place, if they do not take turns."""

    def __init__(p, **d):
        p.fields = BASE | d
        p.__dict__.update(p.fields)
        p.hash, p.wide, p.low, p.tags = H("profile", p.fields), min(p.M - 1 - p.d, 2 * p.d), p.form == "low", p.form in ("first", "packed")
        p.all, p.points = tuple(range(p.N)), p.form == "points" or "points" in p.program

    def admits(p, S): return len(set(S)) == len(S) == p.T and set(S) <= set(p.all) and (p.sets is None or tuple(S) in p.sets)
    def count(p, role, n): return n - p.short.get(role, 0)
    def block(p, i): return p.blocks[i] if p.blocks else i % p.T
    def column(p, i): return p.columns[i] % PRIME if p.columns else 1

    def second(p, S):
        """The family for S, as pairs of a member and its set of f signers."""
        S, rest = sorted(S), [j for j in p.all if j not in S]
        fill = lambda V: tuple(sorted(([j for j in V if j in S] + [j for j in S if j not in V])[:p.f]))
        room = p.wide - p.f + (p.rule == "large")
        fam = {tuple(sorted(A + arc(rest, room, (i + 2 * (p.rule == "turned")) // 3))) for i, A in enumerate(combinations(S, p.f))}
        for C in combinations(p.all, p.f):
            if not any(set(C) <= set(V) for V in fam):
                more = [j for j in rest if j not in C]      # such a member holds all helpers: five parties at most if S has five, and more if S is short and the rule has no cap
                fam.add(tuple(sorted(C + tuple(more if len(S) < p.T and p.rule != "capped" else more[:p.wide - p.f]))))
        fam = sorted(fam)
        if p.rule == "twice":
            fam = fam[:1] + fam
        if p.rule == "misses":
            fam = [V for V in fam if not set(S[:p.f]) <= set(V)]
        if p.rule == "signers":      # one member holds all signers but one
            fam = sorted(set(V for V in fam if not set(S[:p.f]) <= set(V)) | {tuple(S[:-1])})
            return [(V, tuple(j for j in V if j in S) if len(set(V) & set(S)) > p.f else fill(V)) for V in fam]
        if p.rule == "sets":      # the set of a member omits one of its signers
            return [(V, tuple([j for j in S if j not in V][:p.f]) if set(S[:p.f]) <= set(V) else fill(V)) for V in fam]
        return [(V, fill(V)) for V in fam]

    def family(p, role, S=None):
        if role == "V":
            return p.second(S)
        return [(U, U) for U in {"U": p.U, "plus": p.plus or [], "both": sorted(set(p.U) | set(p.plus or []))}[role]]

    def group(p, who, i):
        """The members that give a piece to the summand of leader i."""
        lacks = lambda U: [l for l in who if l not in U]
        fam = [U for U in p.U if lacks(U) and lacks(U)[sum(U) % len(lacks(U))] == who[i]]
        return [U for U in fam if p.groups == "true" or not {0, 1} <= set(U)]

    def good(p, U, column):
        if p.form == "run" or p.leaders is None:      # a code with one row, or a run: a column is left that is not zero
            return p.free or all(any(column(i) for i, j in enumerate(who) if j not in U) for who in p.code)
        return bool(set(p.leaders) - set(U)) or U == p.named


def test_profile(s, p):
    """Table A, and the rows on a profile in Table D."""
    sets = lambda fam, d: all(len(set(U)) == len(U) == d for U in fam)
    second = [(S, p.second(S)) for S in (p.sets or combinations(p.all, p.T))] if p.low else []
    who = p.leaders or (p.code[0] if p.form == "run" else None)
    column = p.column if s.keeps("exact ranks") or not p.columns else lambda i: p.columns[i]      # without the rule, ranks over the integers
    if len(p.code[0]) > p.M or p.columns and (who or len(p.columns) != len(p.code[0])) or p.more and p.form != "points":
        raise Refused("base")
    if p.more and any(2 * sum((k - p.block(i)) % p.T <= p.T // 2 for i in range(p.more + 1)) < p.more + 1 or k not in map(p.block, range(p.more + 1)) for k in range(p.T)):
        raise Refused("base")      # no block is empty, and each signer opens half of the places or more
    s.need(form=p.form in FORMS and not (p.low and "points" in p.program), sizes=1 <= p.f <= p.d and 2 * p.d + 1 <= p.M <= p.N, fold=p.fold or p.M > 3 * p.d,
           T_above_d=p.T > p.d, T_above_2d=p.form not in ("second", "points", "run") or p.T > 2 * p.d, T_for_packed=p.form != "packed" or p.T >= p.d + 2,
           rising=rising(p.U) and rising(p.plus or []), member_size=sets(p.U, p.d) and sets(p.plus or [], p.d), covering=covers(p.U, p.N, p.f),
           good=lambda: covers([U for U in p.U if p.good(U, column)], p.N, p.f) or not covers(p.U, p.N, p.f), free_code=not p.free or sum(column(i) != 0 for i in range(len(p.code[0]))) > p.d,
           named=p.leaders is None or p.named in p.U and set(p.leaders) <= set(p.named),
           groups=lambda: who is None or all(any(U in p.group(who, i) for i in range(len(who))) for U in p.U if set(who) - set(U)),
           T_for_V=not p.low or 2 * p.f < p.T <= 2 * p.d, V_size=all(len(V) <= p.wide for _, fam in second for V, _ in fam),
           V_signers=all(len(set(V) & set(S)) <= p.f for S, fam in second for V, _ in fam), V_covers=all(covers([V for V, _ in fam], p.N, p.f) for _, fam in second),
           V_sets=all(set(V) & set(S) <= set(A) <= set(S) and len(set(A)) == len(A) == p.f for S, fam in second for V, A in fam), V_rising=all(rising([V for V, _ in fam]) for _, fam in second),
           separates=p.plus is None or separates(p.plus, p.N, p.f), Z_size=all(len(Z) <= p.d for Zs in (p.parts or {}).values() for Z in Zs),
           L1="low factor" not in p.program, L3="mixed output" not in p.program, plus_named=not p.tags or p.plus is not None or p.origin == "deal", owned_tags="plain tags" not in p.program,
           owned_masks="plain masks" not in p.program, one_kind="two kinds" not in p.program, O3="plain link" not in p.program, U2="scaled" not in p.program or not p.parts,
           lasting_tags="fresh tags" not in p.program)
