#!/usr/bin/env python3
"""The check of the links among several honest signers (proofs/glaze.md: steps 1, 3 and 4, Lemmas 4 (a) and 6, Table 7a).
Run: python3 glaze_several_honest.py   (standard library, about five minutes)

Real: signers on messages, with the toss, the links, the check seed, pads from pair keys, salted commitments and openings, in the form of section 7 of specs/glaze.md.
Ideal: the engine, which deals coins, keys and MACs and lets the adversary name all shares but those of the first honest signer, as Lemma 6 (c) allows. Roots are random bytes.
A set holds h honest signers and one cheater. The coordinator shows each honest signer its own links, in one of three patterns. Then it moves in one of four ways:
  one guess     all get the honest commitments and one from the cheater, on the value that fits if no pad of an honest pair stays in the sum;
  h guesses     the same, with another value for each further signer;
  in turn       each signer gets commitments of the coordinator at all other places, after the signers before it have opened;
  late opening  the cheater opens on the value that it forms from the honest openings.
The first table has the sizes of the specification, where a pass by chance is out of reach. The second has one link over a field of 11 elements, where Lemma 4 (a) gives the bound (h + 1)/11.
"""
import hashlib
import random
import sys
from itertools import product


def H(*a, n=32): return hashlib.shake_256(repr(a).encode()).digest(n)


class Field:
    """Values modulo p, and keys in the extension of this degree, with Y^degree = 7. A coin is E, the masks, the key and the MACs."""

    def __init__(f, p, degree, links, attempts):
        f.p, f.d, f.links, f.k = p, degree, links, attempts
        f.size = 1 + links + degree + (1 + links) * degree

    def draw(f, n, *label):
        x = H(*label, n=16 * n)
        return [int.from_bytes(x[16 * i:16 * i + 16], "little") % f.p for i in range(n)]

    def add(f, *vs): return [sum(x) % f.p for x in zip(*vs, strict=True)]
    def times(f, t, v): return [t * x % f.p for x in v]

    def mul(f, a, b):
        out = [0] * f.d
        for i, j in product(range(f.d), repeat=2):
            out[(i + j) % f.d] += a[i] * b[j] * (7 if i + j >= f.d else 1)
        return [x % f.p for x in out]

    def parts(f, coin):
        at = 1 + f.links + f.d
        return coin[0], coin[1:1 + f.links], coin[1 + f.links:at], [coin[at + f.d * j:at + f.d * j + f.d] for j in range(1 + f.links)]

    def pad(f, n, keys, i, *label): return f.add([0] * n, *(f.times(1 if i < j else -1, f.draw(n, key, min(i, j), max(i, j), *label)) for j, key in keys.items()))

    def check(f, coins, lam, links, rho):
        """The sum of rho (M(mu) + lambda' M(E) - l Delta) on these shares."""
        terms = [f.mul(rho[k][j], f.add(macs[1 + j], f.times(lam[j], macs[0]), f.times(-links[k][j], key))) for k, (_, _, key, macs) in enumerate(map(f.parts, coins)) for j in range(f.links)]
        return f.add(*terms)


class Refused(Exception):
    pass


def need(x):
    if not x:
        raise Refused


class Signer:
    def __init__(s, f, i, keys, pool, coins, drop, rng):
        s.f, s.i, s.keys, s.pool, s.drop, s.rng = f, i, keys, pool, drop, rng
        s.coins = coins if "coin pads" in drop else [f.add(c, f.pad(f.size, keys, i, "pads", pool, k)) for k, c in enumerate(coins)]

    def entry(s):
        s.first, s.second = s.rng.randbytes(32), s.rng.randbytes(32)
        s.own = s.rng.randbytes(32), H("toss-commit", s.pool, s.i, s.first), H("check-toss-commit", s.pool, s.i, s.second)
        return s.own

    def toss(s, entries):
        need(entries[s.i] == s.own)
        s.entries = entries
        return s.first

    def link(s, firsts):
        need(len(firsts) == len(s.entries) and all(e[1] == H("toss-commit", s.pool, j, firsts[j]) for j, e in enumerate(s.entries)))
        s.seed = H("toss", s.pool, [e[:2] for e in s.entries], firsts)
        s.lam = s.f.draw(s.f.links, "link", s.seed)
        return [s.f.add(mu, s.f.times(e, s.lam)) for e, mu, _, _ in map(s.f.parts, s.coins)]

    def sums(s, links):
        s.links = links
        return s.second

    def weights(s, seconds):
        need(len(seconds) == len(s.entries) and all(e[2] == H("check-toss-commit", s.pool, j, seconds[j]) for j, e in enumerate(s.entries)))
        s.check_seed = H("check", s.pool, s.seed, [e[2] for e in s.entries], seconds)
        x = s.f.draw(s.f.k * s.f.links * s.f.d, "check-coefficients", s.check_seed)
        s.rho = [[x[(k * s.f.links + j) * s.f.d:][:s.f.d] for j in range(s.f.links)] for k in range(s.f.k)]

    def label(s, links): return "check-pad", s.pool, None if "view" in s.drop else H("check-view", s.seed, s.check_seed, links)
    def bind(s, j, share, salt): return H("check-commit", s.pool, j, share, salt)

    def commit(s, seconds):
        s.weights(seconds)
        s.share, s.salt = s.f.add(s.f.check(s.coins, s.lam, s.links, s.rho), s.f.pad(s.f.d, s.keys, s.i, *s.label(s.links))), s.rng.randbytes(32)
        return s.bind(s.i, s.share, s.salt)

    def open(s, commits):
        need(commits[s.i] == s.bind(s.i, s.share, s.salt))
        s.commits = commits
        return s.share, s.salt

    def ready(s, openings):
        bound = all(s.commits[j] == s.bind(j, *x) for j, x in enumerate(openings)) if "commitments" not in s.drop else openings[s.i] == (s.share, s.salt)
        return bound and len(openings) == len(s.commits) and not any(s.f.add(*(x for x, _ in openings)))


def engine(f, named, rng):
    """True coins. The first party gets what the named shares leave."""
    true = []
    for _ in range(f.k):
        x, key = ([rng.randrange(f.p) for _ in range(n)] for n in (1 + f.links, f.d))
        true.append(x + key + [y for v in x for y in f.times(v, key)])
    return true, [[f.add(c, *(f.times(-1, n[k]) for n in named)) for k, c in enumerate(true)]] + named


PATTERNS = {"true links": lambda h: [0] * h, "one false link": lambda h: [1] * h, "true at the first only": lambda h: [0] + [1] * (h - 1), "all different": lambda h: list(range(h))}


def play(f, h, pattern, move, drop, rng):
    """Gives for each honest signer whether its pool is ready and whether its links are true."""
    pool, c = rng.randbytes(32), h
    pair = {(i, j): rng.randbytes(32) for i in range(h + 1) for j in range(i + 1, h + 1)}
    keys = lambda i: {j: pair[min(i, j), max(i, j)] for j in range(h + 1) if j != i}
    named = [[[rng.randrange(f.p) for _ in range(f.size)] for _ in range(f.k)] for _ in range(h)]      # for signers 1 to h - 1 and the cheater
    true, shares = engine(f, named, rng)
    ps = [Signer(f, i, keys(i), pool, shares[i], drop, rng) for i in range(h + 1)]
    me = ps[c]      # from here on the adversary reads messages, the named shares and the state of the cheater
    entries = [p.entry() for p in ps]
    firsts = [p.toss(entries) for p in ps]
    total = [f.add(*x) for x in zip(*[p.link(firsts) for p in ps])]
    shown = [[f.add(total[0], [x] + [0] * (f.links - 1))] + total[1:] for x in PATTERNS[pattern](h)]
    seconds = [p.sums(x) for p, x in zip(ps, shown + shown[:1])]
    commits = [p.commit(seconds) for p in ps[:h]]
    me.weights(seconds)
    toward = lambda j, n, *label: f.pad(n, {c: me.keys[j]}, j, *label)      # the pad that signer j adds under its key with the cheater
    known = {j: [x if "coin pads" in drop else f.add(x, toward(j, f.size, "pads", pool, k)) for k, x in enumerate(named[j - 1])] for j in range(1, h)}
    moved = [f.mul(me.rho[0][0], f.times(shown[0][0][0] - shown[j][0][0], f.parts(known[j][0])[2])) for j in known]
    guess = f.add(f.times(-1, f.check(me.coins, me.lam, shown[0], me.rho)), *moved, *(toward(j, f.d, *me.label(shown[j])) for j in range(h)))      # for the sum of the honest shares
    salt, zero, ready = rng.randbytes(32), [0] * f.d, []
    if move == "in turn":
        seen = []
        for i, p in enumerate(ps[:h]):
            mine = [(zero, salt)] * h + [(f.add(f.times(-1, guess), *seen), salt)]
            x = p.open([commits[i] if j == i else me.bind(j, *y) for j, y in enumerate(mine)])
            ready.append(p.ready(mine[:i] + [x] + mine[i + 1:]))
            seen.append(x[0])
    else:
        mine = [f.add(f.times(-1, guess), [i * (move == "h guesses")] + zero[1:]) for i in range(h)]
        opened = [p.open(commits + [me.bind(c, x, salt)]) for p, x in zip(ps, mine)]
        if move == "late opening":
            mine = [f.times(-1, f.add(*(x for x, _ in opened)))] * h
        ready = [p.ready(opened + [(x, salt)]) for p, x in zip(ps, mine)]
    return [(r, p.links == [f.add(mu, f.times(e, p.lam)) for e, mu, _, _ in map(f.parts, true)]) for r, p in zip(ready, ps)]


full, small, rng, ok = Field(240 * 8380417 * 2 ** 13 + 1, 3, 4, 3), Field(11, 1, 1, 1), random.Random(1), True
lies, pads = list(PATTERNS)[1:], (((), "none"), (("view",), "the view"), (("coin pads",), "pads on coins"), (("coin pads", "view"), "both"))
RUNS, PLAYS = 100, 10000
fine = all(r and t for f in (full, small) for h in (1, 2, 3, 4) for drop, _ in pads for _ in range(10) for r, t in play(f, h, "true links", "one guess", drop, rng))
ok = ok and fine and full.size == 23
print("on true links all signers are ready, and a coin has %d values: %s" % (full.size, "ok" if fine else "FAIL"))
print("patterns: " + "; ".join(lies))
print("P of 44 bits, keys of degree 3, four links, three attempts. Runs of %d in which a signer is ready; in which one with a false link is; in which all are" % RUNS)
print("h | dropped | move | the counts on each pattern")
for h, (drop, text, move) in product((2, 3, 4), [(d, t, m) for d, t in pads for m in ("one guess", "in turn")] + [((), "none", "late opening"), (("commitments",), "the test of openings", "late opening")]):
    runs = [[play(full, h, x, move, drop, rng) for _ in range(RUNS)] for x in lies]
    got = [(sum(any(r for r, _ in y) for y in x), sum(any(r and not t for r, t in y) for y in x), sum(all(r for r, _ in y) for y in x)) for x in runs]
    each, last, none = (RUNS, RUNS, RUNS), (RUNS, RUNS, 0), (0, 0, 0)
    fine = got == ([each] * 3 if drop == ("commitments",) else [none] + [each if move == "one guess" else last] * 2 if text == "both" else [none] * 3)
    ok = ok and fine
    print("%d | %s | %s | %s%s" % (h, text, move, ", ".join("%d; %d; %d" % x for x in got), "" if fine else " FAIL"))
print("Field of 11 elements. Share of %d plays in which a signer is ready" % PLAYS)
print("h | dropped | move | the share on each pattern | bound")
for h, (drop, text, move) in product((2, 3, 4), [(d, t, "h guesses") for d, t in pads] + [((), "none", "in turn")]):
    rates = [sum(any(r for r, _ in play(small, h, x, move, drop, rng)) for _ in range(PLAYS)) / PLAYS for x in lies]
    fine = max(rates) <= (h + 1) / 11 if text != "both" else rates[0] <= (h + 1) / 11 and min(rates[1:]) == 1
    ok = ok and fine
    print("%d | %s | %s | %s | %.3f%s" % (h, text, move, ", ".join("%.3f" % x for x in rates), (h + 1) / 11, "" if fine else " FAIL"))
print("the bound and the controls hold" if ok else "FAILED")
sys.exit(not ok)
