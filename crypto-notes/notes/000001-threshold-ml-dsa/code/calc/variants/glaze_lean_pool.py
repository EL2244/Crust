#!/usr/bin/env python3
"""The pool of proofs/glaze-lean.md, section 4: one link for four attempts and the comb of 64 points, each alone and both (Lemma J5 (a)
and the rows on the link and on the program).
Run: python3 glaze_lean_pool.py   (from code/calc/variants; needs numpy; about three minutes)

1. Layouts and counts for each attempt. The program takes its products from the pairs of the layout alone.
2. The program of a quartet, or of one attempt under Glaze's link, on totals of fresh values, with the rules of
   glaze_layout.py: places as in Table B, the order of specs/glaze.md, section 7, for 128 points, and of specs/glaze-joined.md,
   section 6, for 64. The engine is ideal. The chains run from 12 to 23, and the constant far is drawn at random. The comb of 64
   is read from the proof.
3. The link over F_11 with two coordinates in place of F_P with four: a cheater binds false shares before the toss.
"""
import ast
import functools
import itertools
import random
import re
from pathlib import Path

import numpy as np


def definitions(name):
    """The imports, functions, classes and plain assignments of a script, with none of its runs."""
    path = Path(__file__).with_name(name)
    text, env = path.read_text(), {"__name__": name, "__file__": str(path)}
    for node in ast.parse(text[:text.index("# ---------------------------------------------------------------- small terms")]).body:
        if isinstance(node, (ast.Import, ast.ImportFrom, ast.FunctionDef, ast.ClassDef, ast.Assign)):
            exec(compile(ast.Module([node], []), name, "exec"), env)
    return env


G = definitions("glaze_layout.py")
P, UNIT, SLOTS, CAPS, HALF, Form, Fault, inv = (G[x] for x in ("P", "UNIT", "SLOTS", "CAPS", "HALF", "Form", "Fault", "inv"))
KINDS = {**G["KINDS"], "three": (4, [(0, 0), (0, 1), (0, 2), (0, 3)]), "stack": (5, [(l, 3 + m) for m in range(2) for l in range(3)]), "rows": G["STACK"]}
# A form is the number of points and the number of attempts under one link. For each link: the masks at each place of a MAC row.
MASKS = {4: [["e%d" % p, "m%d" % (p + 1)] for p in range(4)], 1: [["e0", "m1", "m2"], ["m3", "m4", "spare"]]}
PROOF = (Path(__file__).resolve().parents[3] / "proofs" / "glaze-lean.md").read_text()
COMBS = {128: G["COMB"], 64: [int(x) for x in re.search(r"\x60{3}text\n(.*?)\x60{3}", PROOF, re.S).group(1).split()]}
CHAINS = range(12, 24)
COEFF = {k: [sum((-1) ** bin(~j & s & k - 1).count("1") * c[j] for j in range(k)) * inv(k) % P for s in range(k)] for k, c in COMBS.items()}
ELEMENT = 6  # bytes of a value of a link on the wire (specs/glaze.md, Pool 3 and Pool 4)


def groups(p, n, form):
    """The groups that attempt p takes a slot of: the kind, and the names of its values in the order of the kind."""
    (points, wide), twins = form, lambda s, k: [s] + ["%s.t%d" % (s, j) for j in range(k)]
    out = [("stack" if wide == 4 else "rows", ["key%d.%d" % (x, l) for l in range(3)] + MASKS[wide][x]) for x in ([p] if wide == 4 else [0, 1])]
    out += [("one", twins(s, 1)) for s in ["%dc%d" % (p, i) for i in range(n - 2)] + ["%dj3" % p]]
    out += [("pair", ["%dc%d" % (p, n - 2), "%dc%d" % (p, n - 1)]), ("base", ["%dj0" % p, "%dj1" % p] + twins("%dj2" % p, 1))]
    return out + ([("three", twins("%dj%d" % (p, i), 3)) for i in (4, 5)] if points == 64 else [("five", twins("%dj%d" % (p, i), 5)) for i in (4, 5, 6)])


def layout(attempts, n, form):
    """Ciphertexts and pairs for the fewest whole quartets that hold the attempts."""
    coins, at, pairs = -(-attempts // form[1]) * form[1], 0, []
    for kind, mine in itertools.groupby(groups(0, n, form), lambda g: g[0]):
        size, ps = KINDS[kind]
        for _ in range(-(-len(list(mine)) * coins // SLOTS)):
            pairs += [(at + a, at + b) for a, b in ps]
            at += size
    return at, pairs


def fresh(n, form, rng):
    return {x: rng.randrange(1, P) for p in range(form[1]) for _, names in groups(p, n, form) for x in names}


class Quartet(G["Run"]):
    """The attempts under one key. The mask e_p carries E_p, and m_1 to m_4 are mu."""

    def __init__(self, n, far, values, form, targets=None, plant=None):
        self.n, self.far, self.v, (self.points, self.wide), self.targets, self.plant = n, far, values, form, targets, plant
        held = [(names[a], names[b]) for p in range(self.wide) for kind, names in groups(p, n, form) for a, b in KINDS[kind][1]]
        self.sources, self.pairs = [x for x, y in held if x == y], {frozenset(x) for x in held if x[0] != x[1]}
        self.opened, self.used, self.round = [], {}, 0
        self.root = {s: min(values[s], P - values[s]) for s in self.sources}

    def form(self, p, t):
        c, j = COEFF[self.points], lambda i: "%dj%d" % (p, i)
        f = Form(const=c[t] + (self.plant == "coeff" and t == 0))
        for i in range(3):
            f = f.plus(self.sign(j(i), c[t | 1 << i]))
        for a, b in ((0, 1), (0, 2), (1, 2)):
            f = f.plus(self.both(j(a), j(b), c[t | 1 << a | 1 << b]))
        return f.plus(self.triple[p], 1, c[t | 7])

    def table(self, p, s, level):
        """Round s of the comb's table for attempt p."""
        j, wide, again = lambda i: "%dj%d" % (p, i), self.points == 128, self.plant in ("twice", "loose")
        if s == 1:
            out = []
            for b, x, z in itertools.product(range(2), range(2), range(1 + wide)):
                given = b << 3 | x << 4 + b | z << 6
                out.append(self.merge(self.form(p, given), j(5 - b), (1 + wide) * x + z, self.form(p, given | 1 << 5 - b)))
            return out
        if s == 2 and wide:
            return [self.merge(level[2 * u], j(6), u, level[2 * u + 1]) for u in range(4)]
        if s == 2 + wide:
            last = 2 + 2 * wide
            return [self.merge(level[0], j(4), last - again, level[1]), self.merge(level[2], j(5), last, level[3])]
        return [self.merge(level[0], j(3), 0, level[1])] if s == 3 + wide else level

    def play(self):
        n, chain, level, self.triple = self.n, {}, {}, {}
        self.links = {p: [self.tie(self.var("key0.%d" % l), "key%d.%d" % (p, l)) for l in range(3)] for p in range(1, len(MASKS[self.wide]))}
        q = (1 + self.far * inv(UNIT) - n) * HALF * HALF % P
        last = max(n - 2, 4 + (self.points == 128)) - (self.plant == "early")
        for s in range(last + 1):
            self.round = s
            for p in range(self.wide):
                if s == 0:
                    a, b = "%dc%d" % (p, n - 2), "%dc%d" % (p, n - 1)
                    chain[p] = Form(const=HALF + q).plus(self.sign(a, HALF + q)).plus(self.sign(b, q)).plus(self.both(a, b, q))
                    self.triple[p] = self.by_sign("%dj2" % p, 0, self.both("%dj0" % p, "%dj1" % p))
                if n - 3 - s >= 0:
                    y = chain[p].plus(Form(const=1))
                    chain[p] = y.plus(self.by_sign("%dc%d" % (p, n - 3 - s), 0, y), HALF, HALF)
                level[p] = self.table(p, s, level[p]) if s else None
        self.e = [chain[p].plus(level[p][0], UNIT, 1) for p in range(self.wide)]
        self.tied = [self.tie(self.e[p], "m1" if self.plant == "bare" and p == 0 else "e%d" % p) for p in range(self.wide)]
        for _, rnd, reads, _ in self.opened:
            for x in reads:
                if self.used.get(x, -1) >= rnd and self.plant != "loose":
                    raise Fault("L5: a value reads the mask %s of its own or a later round" % x)
        return self

    def macs(self):
        """The MACs of each E and of mu under the key at the first place."""
        out = []
        for mask in ["e%d" % p for p in range(self.wide)] + ["m%d" % i for i in range(1, 5)]:
            p = next(x for x, names in enumerate(MASKS[self.wide]) if mask in names)
            moved = lambda l: self.links[p][l] * self.v[mask] if p and self.plant != "unlinked" else 0
            tied = lambda l: self.tied[p] * self.v["key0.%d" % l] if mask[0] == "e" else 0
            out.append([(self.value(self.prod("key%d.%d" % (p, l), mask)) + moved(l) + tied(l)) % P for l in range(3)])
        return out


@functools.cache
def counts(n, form):
    """For each attempt, read off one run of the program."""
    run = Quartet(n, 1, fresh(n, form, random.Random(0)), form).play()
    found = (len(run.v), len(run.sources) + len(run.pairs), len(run.sources), len(run.opened), 4 * ELEMENT, sum("j" in x for x in run.v))
    return dict(zip(("fresh", "products", "squares", "openings", "link", "comb"), (x / form[1] for x in found)))


def gives(n, far, form, rng, plant=None):
    """In how many runs all E and all MACs are right, when the runs go through all pairs (K, J)."""
    (points, wide), seen = form, [0, 0, 0]
    cases = list(itertools.product(range(n + 1), range(0, points, wide)))
    for k, j0 in cases:
        v, due = fresh(n, form, rng), []
        for p in range(wide):
            kp, j = (k + p) % (n + 1), j0 + p
            bits = {"%dc%d" % (p, i): 1 if i < kp else 0 if i == kp else rng.randrange(2) for i in range(n)}
            G["with_bits"](v, {**bits, **{"%dj%d" % (p, i): j >> i & 1 for i in range(points.bit_length() - 1)}})
            due.append(((kp * UNIT if kp < n else far) + COMBS[points][j]) % P)
        run = Quartet(n, far, v, form, plant=plant).play()
        e = [run.value(x) for x in run.e]
        a, b = e == due, run.macs() == [[v["key0.%d" % l] * x % P for l in range(3)] for x in e + [v["m%d" % i] for i in range(1, 5)]]
        seen = [seen[0] + a, seen[1] + b, seen[2] + (a and b)]
    return seen, len(cases), run


def redraws(n, far, form, rng, plant=None, tries=60):
    """How many redraws (new roots, new free values, masks solved in order) keep every opened value."""
    kept = 0
    for _ in range(tries):
        first, again = Quartet(n, far, fresh(n, form, rng), form, plant=plant).play(), fresh(n, form, rng)
        for s in first.sources:
            again[s] = first.v[s] if rng.randrange(2) else P - first.v[s]
        for mask in first.used:
            again[mask] = None
        second = Quartet(n, far, again, form, targets=first.opened, plant=plant).play()
        kept += [o[0] for o in Quartet(n, far, dict(second.v), form, plant=plant).play().opened] == [o[0] for o in first.opened]
    return kept


def outputs(run):
    """The values that take a pad: the first key, the values under a MAC, and their MACs."""
    macs = run.macs()
    return sum(x.startswith("key0.") for x in run.v) + len(macs) + sum(map(len, macs))


def most(n, form):
    lo, hi = 1, 10 * SLOTS
    while lo < hi:
        mid = (lo + hi + 1) // 2
        c, p = layout(mid, n, form)
        lo, hi = (mid, hi) if c <= CAPS[0] and len(p) <= CAPS[1] else (lo, mid - 1)
    return lo


def played(rng, offsets, extra, shared, q=11, tosses=400000, parties=3):
    """Tosses at which the link shares in the proofs sum to the opened link, when party 0 has bound shares that are off."""
    e, mu = rng.integers(0, q, (tosses, parties, 4)), rng.integers(0, q, (tosses, parties, 2))
    columns = rng.integers(0, q, (tosses, 2, 1 if shared else 4)).repeat(4 if shared else 1, 2)
    shares = lambda e, mu: (mu + np.einsum("tjp,tip->tij", columns, e)).sum(1) % q
    link = shares(e, mu)
    e[:, 0] += offsets
    mu[:, 0] += extra
    return int((shares(e, mu) == link).all(1).sum()), tosses


if __name__ == "__main__":
    ok = True
    sums = {k: G["row_sums"](*KINDS[k]) for k in ("stack", "three", "five", "base")}
    print("1. rows of B^2: %s; control, a source with seven twins: %d against the cap %d"
          % (", ".join("%s %s" % x for x in sums.items()), max(G["row_sums"](8, [(0, j) for j in range(8)])), CAPS[2]))
    print("   form | ciphertexts and pairs of a full layout, less 2n | for each attempt: fresh values and products less 2n, squares and openings less n, bytes of links, fresh values of the comb")
    forms = {"Glaze": (128, 1), "the link for four": (128, 4), "the comb of 64": (64, 1), "both": (64, 4)}
    for name, form in forms.items():
        full = lambda n: layout(SLOTS, n, form)
        found = {(full(n)[0] - 2 * n, len(full(n)[1]) - 2 * n, *(x - k * n for x, k in zip(counts(n, form).values(), (2, 2, 1, 1, 0, 0)))) for n in range(9, 26)}
        ok = ok and len(found) == 1 and all(x[:2] == x[2:4] for x in found)
        print("   %s | %d, %d | %g, %g, %g, %g, %g, %g" % (name, *found.pop()))
    one, mine = G["Run"](12, 1, G["fresh"](12, random.Random(0))).play(), counts(12, (128, 1))
    same = (len(one.v), len(one.opened)) == (mine["fresh"], mine["openings"]) and all(G["layout"](a, 12) == layout(a, 12, (128, 1)) for a in (1, 9000, SLOTS))
    ok = ok and same
    print("   control, the first form has the layout and counts of glaze_layout.py: %s; its program leaves %d values for one attempt" % (same, outputs(one)))
    saved = [mine["fresh"] - counts(12, forms[x])["fresh"] for x in ("the link for four", "both")]
    print("   at these chains the engine handles %d or %d fewer of %d to %d ciphertexts" % (*saved, *(counts(n, (128, 1))["fresh"] for n in (CHAINS[0], CHAINS[-1]))))
    print("2. points, attempts under a link, chain | two full layouts | largest row | most attempts in one session | rounds | values under pads | all (K, J) give E and the MACs, in runs | redraws that keep every opening")
    rng = random.Random(1)
    for form, n in itertools.product(list(forms.values())[1:], CHAINS):
        far, (c, p) = rng.randrange(P), layout(2 * SLOTS, n, form)
        seen, cases, run = gives(n, far, form, rng)
        kept = redraws(n, far, form, rng)
        ok = ok and seen[2] == cases and kept == 60 and c <= CAPS[0] and len(p) <= CAPS[1] and max(G["row_sums"](c, p)) <= CAPS[2]
        print("   %d, %d, %d | %d, %d | %d | %d | %d | %d | %d of %d | %d of 60" % (*form, n, c, len(p), max(G["row_sums"](c, p)), most(n, form), run.round + 1, outputs(run), seen[2], cases, kept))
    far = rng.randrange(P)
    for name, form in list(forms.items())[1:]:
        for plant, what in (("twice", "sign 4 takes a twin a second time"), ("early", "E opens one round early"), ("bare", "E opens under mu")):
            try:
                Quartet(19, far, fresh(19, form, rng), form, plant=plant).play()
                ok = print("   control, %s, %s: passes" % (name, what))
            except Fault as f:
                print("   control, %s, %s: refused, %s" % (name, what, f))
        loose = redraws(19, far, form, rng, "loose")
        print("   control, %s, a twin used twice with this test switched off: redraws that keep every opening %d of 60" % (name, loose))
        wrong = [gives(13, far, form, rng, plant) for plant in ("coeff", "unlinked")]
        print("   control, %s, of %d runs: with one coefficient off by one, E is right in %d; with no link of the later keys, the MACs in %d"
              % (name, wrong[0][1], wrong[0][0][0], wrong[1][0][1]))
        ok = ok and loose < 30 and wrong[0][0][0] == wrong[1][0][1] == 0
    q = 11
    every = np.array(list(itertools.product(range(q), repeat=4)), np.int16)
    hits = np.array([np.bincount(every @ d % q, minlength=q) for d in every[1:]])
    one = np.array([np.bincount(np.arange(q) * d.sum() % q, minlength=q) for d in every[1:]])
    print("3. One coordinate, all %d nonzero offsets on the four E, all offsets on mu, all columns: a false share passes on %d to %d of %d columns, so two pass at 11^-2 = %.5f"
          % (len(hits), hits.min(), hits.max(), len(every), (hits.max() / len(every)) ** 2))
    print("   control, one column for all four places: the best offsets pass on %d of %d columns" % (one.max(), q))
    rng = np.random.default_rng(1)
    plays = [played(rng, (1, 0, 0, 0), (0, 0), False), played(rng, (1, -1, 0, 0), (3, 5), False), played(rng, (0, 0, 0, 0), (1, 0), False), played(rng, (1, -1, 0, 0), (0, 0), True)]
    show = lambda x: "%d of %d (%.5f +- %.5f)" % (*x, x[0] / x[1], (x[0] * (1 - x[0] / x[1])) ** 0.5 / x[1])
    print("   on shares of three parties, both coordinates: one E off %s; two E and mu off %s; mu alone off %s" % tuple(show(x) for x in plays[:3]))
    print("   control, two E off by 1 and -1 under one column: %s" % show(plays[3]))
    ok = ok and hits.min() == hits.max() == q ** 3 and one.max() == q and all(abs(x[0] - x[1] / q ** 2) < 4 * (x[1] / q ** 2) ** 0.5 for x in plays[:2])
    print("all checks and controls hold" if ok and plays[2][0] == 0 and plays[3][0] == plays[3][1] else "A CHECK OR A CONTROL FAILS")
