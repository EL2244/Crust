"""Parts of the toy on the inputs of circulant codes (circulant_inputs.py): codes, forms modulo q with values, seeds, and the ideal part for gates.

A residue is a linear form modulo q, with one variable for each value of a stream. Each variable also has a value, so a party can cut a residue that it holds
into bits. The rank of the view decides whether a residue or the key shows. Gates, own claims and the sums of the link run on values in an ideal box.
"""
from itertools import combinations

import numpy as np

import _inputs_kit as kit
from _circulant import CODES, adders, expand, ranges, shape
from _inputs_kit import H, Lin, Net, Party, flow, rising

Q = kit.PRIME = 8380417      # forms of this toy live modulo q
NAMED = {c["name"]: c for c in CODES}
gamma = lambda B: B - (B >> 10)
larger = lambda R: min(R + R // 1023, (1 << 23) - 1)
inv = lambda a: pow(a % Q, -1, Q)
number = lambda size, *a: int.from_bytes(flow(size, *a), "little")


def code(M, k, t, outs, steps): return dict(M=M, k=k, t=t, outs=outs, steps=steps)


def whole(c):
    """The matrix E. Row a M + l is line l of output a, and column b M + j is the number at position j of vector b."""
    M = c["M"]
    return np.array([[p[(l - j) % M] for p in r for j in range(M)] for r in expand(c)[0] for l in range(M)], dtype=np.int64)


def rank(A, m):
    A, r = np.array(A, dtype=np.int64) % m, 0
    for col in range(A.shape[1] if len(A) else 0):
        at = np.flatnonzero(A[r:, col])
        if len(at):
            A[[r, r + at[0]]] = A[[r + at[0], r]]
            A[r + 1:] = (A[r + 1:] * A[r, col] - np.outer(A[r + 1:, col], A[r])) % m
            r += 1
            if r == len(A):
                break
    return r


def has_form(c):
    """Section 1: steps on earlier vectors, h in {0, 1}, and outputs that add a vector which no earlier step reads and that no step reads."""
    t, st = c["t"], c["steps"]
    if not all(max(i, j) < t + n and 0 <= e < c["M"] and s in (1, -1) and h in (0, 1) for n, (i, j, e, s, h) in enumerate(st)):
        return False
    return len(c["outs"]) == c["k"] <= t and rising(c["outs"]) and all(st[o - t][0] == a != st[o - t][1] and not any(a in x[:2] for x in st[:o - t]) and not any(o in x[:2] for x in st) for a, o in enumerate(c["outs"]))


def forward(c, y):
    """E_1^-1 y by substitution, which takes E_1 as triangular with ones on the diagonal."""
    M, E, y = c["M"], whole(c).astype(object), np.array(y, dtype=object)
    for a in range(1, c["k"]):
        y[a * M:(a + 1) * M] -= E[a * M:(a + 1) * M, :a * M] @ y[:a * M]
    return y


def bears(c, f, m, memo={}):
    """The rank of section 1, on the whole matrix and all sets of f positions. It does not read the form. For a chain in form Lemma 1 gives the same answer."""
    key = repr((c["M"], c["k"], c["t"], c["outs"], c["steps"], f, m))
    if key not in memo:
        E, M = whole(c), c["M"]
        memo[key] = all(rank(E[:, [j for j in range(E.shape[1]) if j % M not in F]], m) == len(E) for F in combinations(range(M), f))
    return memo[key]


def chain(c, words, n):
    """The adders of rule 3 on words of n bits: words[b M + j]. A minus complements its operand and then shifts it."""
    M = c["M"]
    v = {b: words[b * M:(b + 1) * M] for b in range(c["t"])}
    for name, ops in adders(c).items():
        v[name] = [sum(s * (v[j][(l - e) % M] << h) - ((s < 0) << h) for j, e, s, h in ops) % (1 << n) for l in range(M)]
    return [x for o in c["outs"] for x in v[o]]


def nc_on_steps(c):
    z = [0] * c["t"]
    for i, j, e, s, h in c["steps"]:
        z.append(z[i] + s * (z[j] << h) - ((s < 0) << h))
    return [-z[o] for o in c["outs"]]


def weight(j, among, at=0):
    out = 1
    for l in among:
        out = out * (at - l) * inv(j - l) % Q if l != j else out
    return out


def phi(U, j):
    out = 1
    for u in U:
        out = out * (u - j) * inv(u) % Q
    return out


def challenge(ct, n, tau=3):
    """A matrix for c on n places: tau entries of size one, turned with a change of sign."""
    g, C = np.random.default_rng(list(ct[:8])), np.zeros((n, n), dtype=np.int64)
    for at, s in zip(g.choice(n, tau, replace=False), g.choice([-1, 1], tau)):
        for i in range(n):
            C[(i + at) % n, i] = s if i + at < n else -s
    return C


class World(Net):
    """The net, with values for the variables, an ideal set-up and an ideal dealer of the key. seen collects what the plays look for."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.num, n.seen, n.basis, n.coins = {0: 1}, set(), (0, 0, {}), n.rng.bytes(32)

    def one(n, key, *label):
        at = (key, repr(label), 0)
        if at not in n.var:
            v = n.var[at] = len(n.var) + len(n.keyvars) + 1
            n.num[v] = number(8, "value", key, at[1]) % Q
        return Lin({n.var[at]: 1})

    def val(n, x): return sum(n.num[k] * v for k, v in x.c.items()) % Q

    def spans(n, x):
        """True if the view and the known keys fix the value of this form."""
        known = n.close()
        shown = {v for (k, _, _), v in n.var.items() if k in known} | {0}
        done, size, pivots = n.basis if n.basis[1] == len(known) else (0, len(known), {})

        def cut(form):
            r = {k: v for k, v in form.c.items() if k not in shown}
            while r and (lead := max(r)) in pivots:
                t, p = r[lead], pivots[lead]
                r = {k: v for k in r.keys() | p.keys() for v in [(r.get(k, 0) - t * p.get(k, 0)) % Q] if v}
            return r
        for form in n.forms[done:]:
            if r := cut(form):
                lead = max(r)
                pivots[lead] = {k: v * inv(r[lead]) % Q for k, v in r.items()}
        n.basis = (len(n.forms), size, pivots)
        return not cut(x)

    def set_up(n, N, f, places):
        """Seeds, pair keys and points of s2. Gives what each holder stores."""
        n.N, n.f, ids, coins = N, f, range(1, N + 1), n.rng.bytes(32)
        n.seeds = {U: n.rng.bytes(32) for U in combinations(ids, f)}
        pairs = {p: n.rng.bytes(32) for p in combinations(ids, 2)}
        n.s2 = n.secret(places)
        for x in n.s2:
            n.num[next(iter(x.c))] = int(n.rng.integers(-4, 5)) % Q
        point = lambda j: [x + sum(n.one(coins, i, d) * pow(j, d, Q) for d in range(1, f + 1)) for i, x in enumerate(n.s2)]
        return {j: dict(seeds={U: k for U, k in n.seeds.items() if j not in U}, pairs={l: k for p, k in pairs.items() if j in p for l in p if l != j}, s2=point(j)) for j in ids}


class Holder(Party):
    """A holder with seeds and pair keys. A corrupt one gives all that it stores to the adversary."""

    def __init__(s, net, j, store, corrupt=False):
        super().__init__(net, j, corrupt)
        s.j, s.seeds, s.pairs, s.s2 = j, store["seeds"], store["pairs"], store["s2"]
        if corrupt:
            net.tell(*s.seeds.values(), *s.pairs.values())
            net.show(s.s2)

    def known(s, label, family=None):
        """A residue known to this party: the sum over the sets without it, or over a family of them."""
        return sum((s.net.one(k, *label) for U, k in s.seeds.items() if family is None or U in family), Lin())

    def point(s, label, owner=None, family=None):
        """Its point of a drawn residue, or of one that is known to owner."""
        return sum((s.net.one(k, *label) * phi(U, s.j) for U, k in s.seeds.items() if owner not in U and (family is None or U in family)), Lin())

    def pad(s, among, *label): return sum((s.net.one(s.pairs[l], "pad", *label) * (1 if s.j < l else -1) for l in among if l != s.j), Lin())
    def word(s, bits, label, family=None): return word(s.seeds, s.j, bits, label, family)


def word(seeds, owner, bits, label, family=None):
    """Bits known to owner, from those of these seeds whose set lacks it."""
    out = 0
    for U, k in seeds.items():
        out ^= number(8, "bits", k, repr(label)) % (1 << bits) if owner not in U and (family is None or U in family) else 0
    return out


class Box:
    """The ideal part for gates. It runs a program on values, on the one view of all honest preparers. A subclass gives run(), which is None if a claim or the link fails."""

    def __init__(b, net): b.net, b.joined, b.views, b.out, b.owned, b.dead = net, {}, {}, {}, {}, set()
    def join(b, p, rid, program): b.joined.setdefault(rid, {})[p.j] = program
    def own(b, p, rid, at, x): b.owned[rid, p.j, at] = x      # bits or a value that p deals, on dealt values
    def close(b, p, rid, view): b.views.setdefault(rid, {})[p.j] = view

    def agreed(b, rid, honest):
        """The program and view, if all honest preparers hold the same ones."""
        got = [(b.joined.get(rid, {}).get(j), b.views.get(rid, {}).get(j)) for j in honest]
        return got[0] if None not in got[0] and all(None not in g and H(g) == H(got[0]) for g in got) else None

    def passes(b, rid, honest):
        if rid not in b.out and rid not in b.dead and (g := b.agreed(rid, honest)):
            b.out[rid] = b.run(rid, *g)
        return b.out.get(rid) is not None and rid not in b.dead

    def coin(b, rid, count):
        """The weights of the link: three sums. A play reads them only after an honest part of the coin has left."""
        return [[number(8, "coin", b.net.coins, rid, t, i) % Q for i in range(count)] for t in range(3)]
