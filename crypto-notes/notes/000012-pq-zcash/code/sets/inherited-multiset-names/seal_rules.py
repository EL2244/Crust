#!/usr/bin/env python3
"""A model of the seal of Section C.2, and one forgery for each of six rules. Run: python3 seal_rules.py

The field, the packing of polynomials and the challenge sets are those of Section C.1, with n = 16. Commitments are
ideal: a column is its polynomial, its name is a hash of it, and an opening is the true combination of the columns.
That is the most that binding could give, so a forgery here is a fault of the rules alone. Each forger is run against
the verifier without the rule, and against the full verifier."""

import hashlib, random
from collections import Counter
from functools import cache

p, B, n, DELTA, CAP = 332**32 + 1, 332, 16, 2**60, 2**16
RULES = ('values before rho', 'table before c', 'distinct exponents', 'degree counter', 'list root checked', 'levels')


def H(*x):
    return hashlib.sha256(repr(x).encode()).hexdigest()


def below(a, bound):
    return type(a) is int and 0 <= a < bound


def inv(a):
    return pow(a, -1, p)


def iota(x):
    return sum((b + 1) * B**j for j, b in enumerate(x.to_bytes(32, 'little')))


# ---- S = F_p[X]/(X^2 - 332), as pairs; a column is a list of n/2 pairs
def smul(a, b):
    return (a[0] * b[0] + B * a[1] * b[1]) % p, (a[0] * b[1] + a[1] * b[0]) % p


def sinv(a):
    k = inv(a[0] * a[0] - B * a[1] * a[1])
    return a[0] * k % p, -a[1] * k % p


def dot(cs, ys):
    terms = [smul(c, y) for c, y in zip(cs, ys)]
    return sum(t[0] for t in terms) % p, sum(t[1] for t in terms) % p


def pack(h):
    h = list(h) + [0] * (n - len(h))
    assert len(h) == n
    return [(h[2 * i] % p, h[2 * i + 1] % p) for i in range(n // 2)]


def at(column, w):
    return dot(column, [(pow(w, i, p), 0) for i in range(n // 2)])


def join(plus, minus, zeta):
    """The packed value at zeta^2 of a function with these values at zeta and -zeta."""
    return (plus + minus) * inv(2) % p, (plus - minus) * inv(2 * zeta) % p


def rd(c):
    return tuple(sum(v * B**j for j, v in enumerate(c[i::2])) % p for i in (0, 1))


def out_challenges(state, k):
    r, out = random.Random(state), []
    for _ in range(k):
        c = [1] * 30 + [2] * 13 + [0] * 21
        r.shuffle(c)
        out.append(rd([v * r.choice((-1, 1)) for v in c]))
    return out


def in_challenges(state, k):
    r = random.Random(state)
    return [rd([round(r.gauss(0, 9.46)) for _ in range(64)]) for _ in range(k)]


# ---- polynomials over F_p, lowest coefficient first
def g(S):
    f = [1]
    for x in S:
        f = [(a - iota(x) * b) % p for a, b in zip(f + [0], [0] + f)]
    return f


def ev(f, z):
    return sum(a * pow(z, i, p) for i, a in enumerate(f)) % p


def divide(f, z):
    """The quotient of f by Y - z, without the remainder."""
    out, carry = [], 0
    for a in reversed(f[1:]):
        carry = (a + carry * z) % p
        out.append(carry)
    return out[::-1]


def column(S):
    return pack(g(S)[1:])


def name(col):
    return H('name', col)


# ---- histories: a node is a hash, and NODES holds its preimage. LISTS holds the lists under hash-tree roots.
NODES, LISTS = {}, {}


def node(*x):
    NODES[H('node', x)] = x
    return H('node', x)


def anc(S, d=None):
    LISTS[H('list', S)] = S
    return node('anc', H('list', S), d or name(column(S)))


def value(e, memo={}):
    """The true value of a node, as a signed multiset."""
    if e not in memo:
        kind, *a = NODES[e]
        if kind in ('anc', 'sing'):
            memo[e] = Counter(LISTS[a[0]] if kind == 'anc' else [a[0]])
        else:
            memo[e] = Counter(value(a[0]))
            (memo[e].update if kind == 'un' else memo[e].subtract)(value(a[1]))
    return memo[e]


def true(record):
    kind, e, *a = record
    r = {x: k for x, k in value(e).items() if k}
    if kind == 'Eq':
        return r == {x: k for x, k in value(a[0]).items() if k}
    if min(r.values(), default=0) < 0:
        return False
    if kind == 'Qu':
        return True
    v = 1
    for x, k in r.items():
        v = v * pow(1 - iota(x) * a[0], k, p) % p
    return v == a[1]


class Seal:
    """records: run Ev, Qu and Eq records with their exponents. imports: node -> (name, level, in-column).
    exports: (node, name), one out-column each. cuts_run and cuts_logged: (node, name, level)."""

    def __init__(self, rules, records, imports, exports, ins, cuts_run=(), cuts_logged=()):
        self.__dict__.update(locals())
        self.level = 1 + max((lv for _, lv, _ in imports.values()), default=0)

    def table(self):
        return H(self.records, sorted(self.imports.items()), self.exports, self.cuts_run, self.cuts_logged, self.level)

    def gamma(self):
        return int(H('gamma', self.table() if 'table before c' in self.rules else 0), 16)

    def round1(self, outs):
        self.outs = outs
        self.s1 = H(self.gamma(), self.ins, outs)
        return out_challenges(self.s1, len(outs))

    def round2(self):
        c = out_challenges(self.s1, len(self.outs))
        self.zo = [dot(c, cells) for cells in zip(*self.outs)]
        self.s2 = H(self.s1, self.zo, self.table())
        self.zeta = int(self.s2, 16)
        return self.zeta

    def rho(self, ys):
        return in_challenges(H(self.s2, ys if 'values before rho' in self.rules else 0), len(self.ins))

    def true_values(self):
        return [at(col, self.zeta**2 % p) for col in self.ins]

    def shape(self, ys):
        """Counts, indices and ranges. The model has one out-column for each export, and no pads."""
        levels = [lv for _, lv, _ in self.imports.values()] + [c[2] for c in (*self.cuts_run, *self.cuts_logged)]
        arity = {'Ev': 4, 'Qu': 2, 'Eq': 3}
        return {
            'out-columns': len(self.outs) == len(self.exports) + 1,
            'column length': all(len(col) == n // 2 for col in self.ins + self.outs),
            'citations': len(ys) == len(self.ins) and all(below(j, len(self.ins)) for *_, j in self.imports.values()),
            'exponents': all(below(i, CAP + 1) for i, r in self.records if r[0] != 'Eq'),
            'level range': all(below(lv, DELTA + 1) for lv in levels + [self.level]),
            'records': all(
                arity.get(r[0]) == len(r) and (r[0] != 'Ev' or (below(r[2], p) and below(r[3], p)))
                for _, r in self.records
            ),
        }

    def verify(self, ys, skip=()):
        zeta, memo = self.zeta, {}

        def run(e):
            """Values at zeta and -zeta, and the degree counter."""
            if e not in memo:
                kind, *a = NODES[e]
                if e in self.imports:
                    y = ys[self.imports[e][2]]
                    memo[e] = [(1 + z * (y[0] + z * y[1])) % p for z in (zeta, -zeta)] + [n]
                elif kind == 'sing':
                    memo[e] = [(1 - iota(a[0]) * z) % p for z in (zeta, -zeta)] + [1]
                else:
                    u, v = run(a[0]), run(a[1])
                    memo[e] = [u[i] * (v[i] if kind == 'un' else inv(v[i])) % p for i in (0, 1)] + [u[2] + v[2]]
            return memo[e]

        @cache
        def cited(e):
            """The node exists, and every ancestor under it is imported."""
            kind, *a = NODES.get(e, ('anc',))
            return kind == 'sing' or e in self.imports or (kind != 'anc' and cited(a[0]) and cited(a[1]))

        if any(not ok and test not in skip for test, ok in self.shape(ys).items()):
            return False
        named = [e for _, r in self.records for e in r[1 : 3 if r[0] == 'Eq' else 2]] + [e for e, _ in self.exports]
        if not all(map(cited, named)):
            return False
        for e, (d, lv, j) in self.imports.items():
            from_list = NODES[e][0] == 'anc' and NODES[e][2] == d and lv == 0
            if name(self.ins[j]) != d or not (from_list or (e, d, lv) in self.cuts_logged):
                return False
        for e, d, lv in self.cuts_run:
            if (e, d) not in self.exports or ('levels' in self.rules and lv != self.level):
                return False
        exponents = [i for i, r in self.records if r[0] != 'Eq']
        if 'distinct exponents' in self.rules and len(set(exponents)) < len(exponents):
            return False
        Y, last = [], [0, 0]
        for (e, d), col in zip(self.exports, self.outs):
            if name(col) != d:
                return False
            Y.append(join(*[(run(e)[i] - 1) * inv(z) for i, z in enumerate((zeta, -zeta))], zeta))
        for i, (kind, e, *a) in self.records:
            if kind == 'Eq':
                if run(e)[:2] != run(a[0])[:2]:
                    return False
            elif kind == 'Ev' or e not in dict(self.exports):
                z, v = a if kind == 'Ev' else (0, 1)
                for s, point in enumerate((zeta, -zeta)):
                    last[s] += pow(self.gamma(), i, p) * (run(e)[s] - v) * inv(point - z)
        Y.append(join(*last, zeta))
        if 'degree counter' in self.rules and max(v[2] for v in memo.values()) > DELTA:
            return False
        rho, w = self.rho(ys), zeta**2 % p
        zi = [dot(rho, cells) for cells in zip(*self.ins)]
        return at(self.zo, w) == dot(out_challenges(self.s1, len(self.outs)), Y) and at(zi, w) == dot(rho, ys)


def root(seal, ys, lists, skip=()):
    """The final verifier, for one seal. lists maps each anc node to the list that the prover supplies for it."""
    for e in seal.imports:
        if e not in NODES:
            return False
        kind, *a = NODES[e]
        if kind == 'anc':
            if name(column(lists[e])) != a[1] or ('list root checked' in seal.rules and H('list', lists[e]) != a[0]):
                return False
    return set(seal.cuts_logged) <= set(seal.cuts_run) and seal.verify(ys, skip)


def last_column(seal, polynomial):
    """The polynomial part of the last column, where polynomial maps each node with a record to its coefficients."""
    total = [0] * n
    for i, (kind, e, *a) in seal.records:
        if kind == 'Ev':
            for k, c in enumerate(divide(polynomial[e], a[0])):
                total[k] += pow(seal.gamma(), i, p) * c
    return pack(total)


S1, S2, x, z = (3, 5, 8, 13), (21, 34), 55, 987654321
e1, e2 = anc(S1), anc(S2)
LIST_OF, BOTH = {e1: S1, e2: S2}, {e1: (name(column(S1)), 0, 0), e2: (name(column(S2)), 0, 1)}
ONE = {e1: BOTH[e1]}


def honest(rules):
    """A union is named, a difference is checked, and one evaluation of each is true."""
    u, q = node('un', e1, e2), node('quot', e1, node('sing', 5))
    poly = {u: g(S1 + S2), q: g((3, 8, 13))}
    s = Seal(
        rules,
        [(1, ('Ev', u, z, ev(poly[u], z))), (2, ('Ev', q, z, ev(poly[q], z))), (3, ('Qu', q))],
        BOTH,
        [(u, name(column(S1 + S2)))],
        [column(S1), column(S2)],
    )
    last = last_column(s, poly)
    extra = pack([pow(s.gamma(), 3, p) * c for c in poly[q][1:]])
    s.round1([column(S1 + S2), [((a + c) % p, (b + d) % p) for (a, b), (c, d) in zip(last, extra)]])
    s.round2()
    return s, s.true_values(), LIST_OF


def late_values(rules):
    """A false Ev on the first list. Its value at zeta is chosen to fit the last column, and the second list's to cancel it."""
    v = ev(g(S1), z) + 1
    s = Seal(rules, [(1, ('Ev', e1, z, v))], BOTH, [], [column(S1), column(S2)])
    s.round1([last_column(s, {e1: g(S1)})])
    zeta = s.round2()
    y1, y2 = s.true_values()
    rho = s.rho([y1, y2])
    shift = join(inv(zeta), inv(-zeta), zeta)
    back = smul(smul(rho[0], shift), sinv(rho[1]))
    return (
        s,
        [((y1[0] + shift[0]) % p, (y1[1] + shift[1]) % p), ((y2[0] - back[0]) % p, (y2[1] - back[1]) % p)],
        LIST_OF,
    )


def late_table(rules):
    """A false difference is exported. Two false Ev records, whose values are chosen after c, cancel its pole."""
    pole, q = inv(iota(x)), node('quot', e1, node('sing', x))
    f = g(S1)
    # g/(1 - iota Y) = -pole * (f div (Y - pole)) - pole f(pole)/(Y - pole). Subtracting 1 and dividing by Y keeps this
    # pole, with residue -f(pole), and the value at 0 is 1.
    part = [(-pole * c) % p for c in divide(f, pole)]
    out, residue = pack(part[1:]), -ev(f, pole) % p
    records = lambda v1, v2: [(0, ('Qu', q)), (1, ('Ev', e1, pole, v1)), (2, ('Ev', e1, p - pole, v2))]
    s = Seal(rules, records(0, 0), ONE, [(q, name(out))], [column(S1)])
    c = s.round1([out, last_column(s, {e1: f})])
    # A pole a/(Y - u) packs to a (u + X)/(W - u^2). Solve c1 residue (pole + X) + c2 (a (pole + X) + b (X - pole)) = 0.
    want = smul(smul(c[0], (-residue * pole % p, -residue % p)), sinv(c[1]))
    a, b = (want[1] + want[0] * inv(pole)) * inv(2) % p, (want[1] - want[0] * inv(pole)) * inv(2) % p
    gam = s.gamma()
    s.records = records((ev(f, pole) - a * inv(gam)) % p, (ev(f, -pole) - b * inv(gam * gam)) % p)
    s.round2()
    return s, s.true_values(), LIST_OF


def shared_exponent(rules):
    """Two false Ev records whose errors cancel."""
    v = ev(g(S1), z)
    s = Seal(rules, [(1, ('Ev', e1, z, v + 1)), (1, ('Ev', e1, z, v - 1))], ONE, [], [column(S1)])
    s.round1([last_column(s, {e1: g(S1)})])
    s.round2()
    return s, s.true_values(), LIST_OF


def huge_degree(rules):
    """356 unions raise one element to the multiplicity p - 1, and such a node has value 1 at every point but its root."""
    power = single = node('sing', x)
    for bit in bin(p - 1)[3:]:
        power = node('un', power, power)
        if bit == '1':
            power = node('un', power, single)
    s = Seal(rules, [(1, ('Eq', node('un', power, e1), e1))], ONE, [], [column(S1)])
    s.round1([pack([])])
    s.round2()
    return s, s.true_values(), LIST_OF


def other_list(rules):
    """A node carries the root of one list and the name of another."""
    e = anc(S1, name(column(S2)))
    s = Seal(rules, [(1, ('Ev', e, z, ev(g(S2), z)))], {e: (name(column(S2)), 0, 0)}, [], [column(S2)])
    s.round1([last_column(s, {e: g(S2)})])
    s.round2()
    return s, s.true_values(), {e: S2}


def circular_cut(rules, lv=1):
    """A seal imports a node under a Cut, and runs that Cut itself by exporting the same name."""
    u, fake = node('un', e1, e2), (1, 2, 4)
    cut = (u, name(column(fake)), lv)
    s = Seal(
        rules, [(1, ('Ev', u, z, ev(g(fake), z)))], {u: (cut[1], lv, 0)}, [cut[:2]], [column(fake)], (cut,), (cut,)
    )
    s.round1([column(fake), last_column(s, {u: g(fake)})])
    s.round2()
    return s, s.true_values(), {}


def malformed(test):
    """A false record or export under all the rules, in a seal that fails one test of its shape."""
    if test == 'level range':  # a level so large that adding 1 to it changes nothing
        return circular_cut(RULES, 1e17)
    if test == 'column length':  # a short last column cuts off the wrong tail of an export
        col = column(S1 + S2)[:4] + [(1, 0)] * 4
        s = Seal(RULES, [], BOTH, [(node('un', e1, e2), name(col))], [column(S1), column(S2)])
        s.round1([col, [(0, 0)] * 4])
        s.round2()
        return s, s.true_values(), LIST_OF
    v, cited = ev(g(S1), z), {e1: (name(column(S1)), 0, -1 if test == 'citations' else 0)}
    records = {
        'exponents': [(1, ('Ev', e1, z, v + 1)), (p, ('Ev', e1, z, v - 1))],
        'out-columns': [(1, ('Ev', e1, z, v + 1))],
        'citations': [(1, ('Ev', e1, z, ev(g(S2), z)))],
        'records': [(1, ('Ev', e1, z, v + p))],
    }[test]
    s = Seal(RULES, records, cited, [], [column(S1)])
    s.round1([] if test == 'out-columns' else [last_column(s, {e1: g(S2 if test == 'citations' else S1)})])
    w = s.round2() ** 2 % p
    return s, s.true_values() + [at(column(S2), w)] * (test == 'citations'), LIST_OF


if __name__ == '__main__':
    s, ys, lists = honest(RULES)
    print('honest seal: records true %s, accepted %s' % (all(true(r) for _, r in s.records), root(s, ys, lists)))
    for rule, forger in zip(RULES, (late_values, late_table, shared_exponent, huge_degree, other_list, circular_cut)):
        verdicts = []
        for rules in [r for r in RULES if r != rule], RULES:
            s, ys, lists = forger(rules)
            assert not all(true(r) for _, r in s.records)
            verdicts.append('accepted' if root(s, ys, lists) else 'refused')
        print('%-20s a false record is %s without the rule, and %s with it' % (rule + ':', *verdicts))
    for test in s.shape(ys):
        verdicts = ['accepted' if root(*malformed(test), skip) else 'refused' for skip in ((test,), ())]
        print('%-20s a malformed seal is %s without the test, and %s with it' % (test + ':', *verdicts))
    s = Seal(RULES, [(1, ('Qu', e1))], {}, [], [])  # a record on an ancestor that the seal does not import
    s.round1([column(S1)])
    s.round2()
    assert not root(s, [], {})
    s.imports['unknown'] = (0, 0, 0)  # an import of a node that does not exist
    assert not root(s, [], {})
