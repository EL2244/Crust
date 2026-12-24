"""Parts for the toys on seeds from replicated keys: families, tokens, pins, the view of the adversary and a chain.

Tokens, masks and checks are linear forms over one prime field, which stands for K, V and F. A form is hashed as it is written, so equal forms stand for equal values.
A family lists sets of holders. With N parties and the degree D, a set A gives a polynomial of degree D - (N - |A|) in each view, times the polynomial that vanishes outside A.
"""
import functools
import itertools
import random

from _inputs_kit import *

P = PRIME
inv = lambda a: pow(a % P, -1, P)
num = lambda *a: int.from_bytes(H(*a), "little") % (P - 1) + 1


def van(A, pts, a):
    """The polynomial that vanishes outside A and takes 1 at 0, at the point a. Party i has the point pts[i]."""
    return functools.reduce(lambda r, j: r * (1 - a * inv(pts[j])) % P, (j for j in range(len(pts)) if j not in A), 1)


def rank(rows):
    piv = {}
    for row in rows:
        row = [x % P for x in row]
        for c in range(len(row)):
            if row[c] and c in piv:
                row = [(x - row[c] * y) % P for x, y in zip(row, piv[c])]
            elif row[c]:
                piv[c] = [x * inv(row[c]) % P for x in row]
                break
    return len(piv)


def vectors(A, pts, D): return [[pow(a, e, P) * van(A, pts, a) for a in pts] for e in range(max(D - len(pts) + len(A), 0) + 1)]
def missing(fam, C): return [A for A in fam if not set(A) & set(C)]
def good_at(fam, pts, D, C): return rank([v for A in missing(fam, C) for v in vectors(A, pts, D)]) == D + 1 - len(C)
@functools.cache
def good(fam, pts, D, f): return all(good_at(fam, pts, D, C) for C in itertools.combinations(range(len(pts)), f))


@functools.cache
def family(pts, D, f, size, seed=0):
    """A good family of sets of this size, by a greedy search."""
    sets, Cs = list(itertools.combinations(range(len(pts)), size)), list(itertools.combinations(range(len(pts)), f))
    random.Random(seed).shuffle(sets)
    fam, rows, have = [], {C: [] for C in Cs}, dict.fromkeys(Cs, 0)
    for A in sets:
        gain = {C: rank(rows[C] + vectors(A, pts, D)) for C in Cs if have[C] < D + 1 - f and not set(A) & set(C)}
        if any(r > have[C] for C, r in gain.items()):
            fam.append(A)
            for C, r in gain.items():
                rows[C], have[C] = rows[C] + vectors(A, pts, D), r
    return tuple(sorted(fam))


def weights(xs, at=0):
    return [functools.reduce(lambda r, y: r * (at - y) * inv(x - y) % P, (y for y in xs if y != x), 1) for x in xs]
def through(points, at=0):
    """The value at a point of the polynomial of least degree through pairs (point, form) with distinct points."""
    return sum((v * w for (_, v), w in zip(points, weights([x for x, _ in points], at))), Lin())
def fits(points, D):
    """All pairs lie on one polynomial of degree D or less."""
    base = list(dict(points).items())[:D + 1]
    return all(through(base, x) == v for x, v in points)


class SeedNet(Net):
    """Adds sums of keys, keys from seeds, digests that a guess opens, and an ideal proof system."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.digests, n.proofs, n.tapes, n.firsts, n.finals, n.fail = [], {}, {}, {}, set(), set()

    def x(n, a, b):
        """A sum of two strings, of which any two give the third."""
        c = xor(a, b)
        n.rule((a, b), c); n.rule((a, c), b); n.rule((b, c), a)
        return c

    def keys(n, kind, sk):
        n.sks[flow(32, kind, sk)] = sk
        return sk, flow(32, kind, sk)

    def encaps(n, ek, coins):
        """Whoever opens a ciphertext of ML-KEM reads its coins."""
        ct, ss = super().encaps(ek, coins)
        if ek in n.sks:
            n.rule((n.sks[ek], ct), coins)
        return ct, ss

    def decaps(n, dk, ct): return n.F(dk, "reject", ct) if ct in n.fail else super().decaps(dk, ct)

    def digest(n, rid, x, t, b, salt):
        """A token is short, so a digest shows it once its salt is known."""
        s = H("digest", rid, x, t, b, salt)
        n.digests.append((s, salt, t))
        return s

    def learns(n, form, given=()):
        """The form follows from the view of the adversary and the given forms."""
        known = n.close()
        hidden, piv = {v for (k, _, _), v in n.var.items() if k not in known}, {}
        def cut(f):
            r = {k: v for k, v in f.c.items() if k in hidden}
            while r and max(r) in piv:
                t, p = r[max(r)], piv[max(r)]
                r = {k: v for k in r.keys() | p.keys() for v in [(r.get(k, 0) - t * p.get(k, 0)) % P] if v}
            return r
        for f in [*n.forms, *given, *(t for s, salt, t in n.digests if s in known and salt in known)]:
            if r := cut(f):
                piv[max(r)] = {k: v * inv(r[max(r)]) % P for k, v in r.items()}
        return not cut(form)

    def first(n, tape, witness, keys=()):
        """The first message of a proof, which binds its witness."""
        m = flow(32, "first", tape, witness)
        n.firsts[m] = (tape, wire(witness), tuple(keys))
        return m

    def prove(n, first, statement, holds):
        """A proof exists only if the bound witness meets the statement. Two statements on one tape show the keys of both witnesses."""
        tape, witness, keys = n.firsts[first]
        proof = flow(32, "proof", first, statement)
        if holds(n, statement, witness):
            n.proofs[proof] = H(first, statement)
        seen = n.tapes.setdefault(tape, {})
        seen[proof] = keys
        for a, b in itertools.combinations(seen, 2):
            for k in seen[a] + seen[b]:
                n.rule((a, b), k)
        return proof

    def verify(n, proof, first, statement): return n.proofs.get(proof) == H(first, statement)


class Chain:
    """Finalizes a block if an honest voter finds it valid after the blocks before it. A mark of finality stands for the finalization."""

    def __init__(c, n, voter): c.n, c.voter, c.blocks = n, voter, []
    def offer(c, block, **more):
        if not c.voter.judge(block=block, before=c.blocks, **more):
            return None
        c.blocks.append(wire(block))
        c.n.finals.add(H(c.blocks))
        return dict(blocks=c.n.show(wire(c.blocks)))


class Keyed(Party):
    """A party with the name, and for each of its sets the two subkeys. desc holds pts, fam, D and L."""

    def rule(s, name):
        """False if a rule that forms a value is dropped. Corrupt parties form it as the others do."""
        s.net.met.add(name)
        return name not in s.net.drop

    def base(s, holds):
        """A test that is read as the base. It is never dropped."""
        if not s.corrupt and not holds:
            raise Refused("base")

    def subkeys(s, name, A, k, dealers=()): return s.net.F(k, "sub1", name, A, dealers), s.net.F(k, "sub2", name, A, dealers)
    def part(s, A, label, i=None): return part(s.net, s.desc, s.sub[A][0], A, s.i if i is None else i, label)
    def token(s, label): return sum((s.part(A, label) for A in s.sub), Lin())
    def mask(s, A, i, rid, x): return s.net.stream(s.sub[A][1], 1, "mask", i, rid, x)[0]
    def nu(s): return functools.reduce(s.net.x, (s.net.F(s.sub[A][1], "seed", s.i) for A in sorted(s.sub)))
    def fold(s, A, i, rid, views, rho, gamma):
        """D_A for the rows of party i."""
        return sum(((s.mask(A, i, rid, x) + s.part(A, x, i) * rho) * pow(gamma, p + 1, P) for p, x in enumerate(views)), Lin())


def part(n, desc, sub1, A, i, label):
    a, j = desc["pts"][i], max(desc["D"] - len(desc["pts"]) + len(A), 0)
    return sum((h * pow(a, e, P) for e, h in enumerate(n.stream(sub1, j + 1, "token", label))), Lin()) * van(A, desc["pts"], a)


def views(desc, w): return list(range(w * desc["L"], (w + 1) * desc["L"]))
def coins(rid, digests, checks): return num("rho", rid, digests), num("gamma", rid, digests, checks)
def batch(checks, gamma): return sum((c * pow(gamma, p + 1, P) for p, c in enumerate(checks)), Lin())
def opens(rows, p, x, t, salt):
    """The test of a vote at place p of a row set with rid, digests and checks."""
    return rows["digests"][p] == H("digest", rows["rid"], x, t, rows["checks"][p] - t * num("rho", rows["rid"], rows["digests"]), salt)


def limits(check, rows, make=SeedNet):
    """rows hold (text, play, control). Both run under all rules. The play leaves the model in the way that its text names and must work, and the control is the same move one step short, as the text names it, and must fail."""
    for text, play, control in rows:
        works, inside = bool(play(make(0, ()))), bool(control(make(0, ())))
        check("limit, under all rules: %s: %s, and in the control: %s" % (text, works, inside), works and not inside)


def report():
    """A check that prints, and the list of checks that failed."""
    bad = []
    def check(name, holds):
        print(("ok    " if holds else "FAIL  ") + name, flush=True)
        bad.extend([] if holds else [name])
    return check, bad
