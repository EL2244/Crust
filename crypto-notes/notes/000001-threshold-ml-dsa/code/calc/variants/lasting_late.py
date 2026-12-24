#!/usr/bin/env python3
"""The late check of proofs/glaze-lasting-pool.md in the clear: program, weights, the gap of a lane, and the draw after a view.
Run: python3 lasting_late.py   (from code/calc/variants; about five minutes)

All values are totals of slots modulo P, with no shares and no messages. Part 3 states the rule for the weights again on small fields.
Controls: some draws of 34 uniform nonzero values hold more non-residues than the 17 places that a lane of that size has for them, a lane on a small field errs with more than 1/p, and false openings leave a gap.
"""
import random
import sys
from fractions import Fraction
from itertools import product

from _lasting_late import *
from _lasting_program import *
from _small_pool import rounds

failed, rng = [], random.Random(1)


def check(name, ok, *found):
    print("ok  " if ok else "FAIL", name, *found, flush=True)
    failed.extend([] if ok else [name])


class Clear:
    """One coin and one group on the totals of the slots. lie maps a number, ("square", i) or ("spare", l) to an error."""

    def __init__(c, n, points, tree, pair, lie=(), slots=None, view=None):
        c.n, c.points, c.tree, c.lie, c.v = n, points, tree, dict(lie), dict(slots or {})
        c.s, c.q = squares(n, points, tree)
        if pair:
            bits = [1 if i < pair[0] else 0 if i == pair[0] else rng.randrange(2) for i in range(n)] + [pair[1] >> i & 1 for i in range(c.s - n)]
            c.v.update({("s", 0, i): (lambda a: a if b else P - a)(rng.randrange(1, P // 2)) for i, b in enumerate(bits)})
        c.opened = [pow(c.v["s", 0, i] * c.lie.get(("square", i), 1), 2, P) for i in range(c.s)]
        c.known, c.true = {}, {}

        def now(j, f):
            if view:  # the draw: a true value sets its mask
                mask = ("m", 0, j) if j < c.q else ("u", 0)
                c.v[mask] = 0
                c.v[mask] = (c.at(f) - view[j]) % P
            c.true[j] = c.at(f)
            c.known[j] = (c.true[j] + c.lie.get(j, 0)) % P
        coin(0, n, points, tree, c.opened, c.known, now)

    def rounds(c):
        known, count = {}, 0
        while len(known) <= c.q:
            known.update({j: c.known[j] for j in coin(0, c.n, c.points, c.tree, c.opened, known)})
            count += 1
        return count

    get = lambda c, x: c.v.setdefault(x, rng.randrange(P))
    at = lambda c, f: sum(w * (1 if x is None else c.get(x[1]) ** 2 if x[0] == "sq" else c.get(x)) for x, w in f.items()) % P
    total = lambda c: (c.get(("u", 0)) + c.known[c.q]) % P

    def gaps(c, count):
        made = lanes(0, 0, c.n, c.points, c.tree, c.opened, c.known, rng.randbytes(32), count)
        spares = [(c.at(spare(0, l, c.s, c.q)) + c.lie.get(("spare", l), 0)) % P for l in range(count)]
        eps = [[c.at(f) for f in x["eps"]] for x in made]
        found = [(c.at(f) - t) % P for f, t in claims(0, 0, 0, c.n, c.points, c.tree, made, eps, spares, None, None, ("eps", "link"))]
        w = spare_weights(c.s, c.q)
        fit = all(sorted(x["place"]) == list(range(c.s + c.q)) and all((w[i] * h * h - g) % P == 0 for i, h, g in zip(x["place"], x["h"], x["g"])) for x in made)
        errors = [(c.known[j] - c.true[j]) % P for j in range(c.q + 1)], [(c.opened[i] - c.v["s", 0, i] ** 2) % P for i in range(c.s)]
        want = [(sum(a * e for a, e in zip(x["psi"], errors[0])) + sum(a * e for a, e in zip(x["on_squares"], errors[1])) - c.lie.get(("spare", l), 0)) % P for l, x in enumerate(made)]
        return found, want, fit


check("7 is no residue modulo P, and sources outnumber half of the masks for each chain from 6 to 23", not residue(NU) and all(served(n, m, t) for n in range(6, 24) for m in COMB for t in (False, True)))
check("control: a chain of 5 on the comb of 128 is not served", not served(5, 128))
print("1. Chain, comb, tree | squares, rounds with the last opening | pairs (K, J) with u + Ehat = E | of every sixteenth pair, those whose lane has places, fits its weights and has no gap")
for n, points, tree in [(n, 128, t) for n in (8, 9, 10, 11, 12, 13, 14, 15) for t in (False, True)] + [(n, 64, t) for n in (16, 18, 22) for t in (False, True)]:
    true = good = tried = 0
    for i, pair in enumerate(product(range(n + 1), range(points))):
        c = Clear(n, points, tree, pair)
        true += c.total() == value(n, points, *pair)
        if i % 16 == 0:
            found, want, fit = c.gaps(1)
            good, tried = good + (fit and found == want == [0]), tried + 1
    check("%d, %d, %s |" % (n, points, tree), true == (n + 1) * points and good == tried and c.rounds() == rounds(n, (0, 0, 0), tree) + 1 and len(c.known) == c.q + 1, c.s + c.q, c.rounds(), "|", true, "of", (n + 1) * points, "|", good, "of", tried)

print("2. The gap of a lane is the weighted sum of the errors less the error of the spare sum: 40 coins each, five lanes, chain 13; lanes where this holds; lanes with no gap")
fair = lambda n: (next((i for i in range(n) if rng.randrange(2)), n), rng.randrange(128))
for name, lie, clean in (("no lie", lambda q: {}, 200), ("a false opening", lambda q: {rng.randrange(q): rng.randrange(1, P)}, 0), ("a false last opening", lambda q: {q: rng.randrange(1, P)}, 0),
                         ("a false square of a source", lambda q: {("square", rng.randrange(20)): rng.randrange(2, P - 1)}, 0), ("false spare sums", lambda q: {("spare", l): rng.randrange(1, P) for l in range(5)}, 0),
                         ("three lies", lambda q: {rng.randrange(q): 5, ("square", 3): 2, ("spare", 1): 9}, 0)):
    same = none = 0
    for i in range(40):
        c = Clear(13, 128, i % 2 == 1, fair(13), lie(squares(13, 128, i % 2 == 1)[1]))
        found, want, fit = c.gaps(5)
        same, none = same + fit * sum(a == b for a, b in zip(found, want)), none + sum(a == 0 for a in found)
    check(name, same == 200 and none == clean, same, none)
short = 0
for _ in range(200):
    g = [rng.randrange(1, P) for _ in range(34)]
    short += sum(not residue(x) for x in g) > 17
check("control: with no scaling, of 200 draws some have more non-residues than places", short > 40, short)

print("3. A lane on small fields, all weights listed: p | the largest chance that the weighted errors meet a value, against 2/(p - 1) and 1/p")
for p, nu in ((5, 2), (7, 3), (11, 2)):
    res = {x * x % p for x in range(p)}
    worst = Fraction(0)
    for _ in range(3):
        s, q = 2, 3
        table = [[rng.randrange(p) for _ in range(q)] for _ in range(q)]
        draws = []
        for psi in product(range(p), repeat=q):
            g = [sum(a * r[i] for a, r in zip(psi, table)) % p for i in range(q)]
            scale = nu if sum(x not in res for x in g) > q // 2 else 1
            fill = q // 2 - sum(x * scale % p not in res for x in g)
            draws += [tuple(a * scale % p for a in psi) + tuple(w * w * (nu if i < fill else 1) % p for i, w in enumerate(om)) for om in product(range(1, p), repeat=s)]
        for e in [tuple(int(i == j) for i in range(s + q)) for j in range(s + q)] + [tuple(rng.randrange(p) for _ in range(s + q)) for _ in range(6)]:
            if any(e):
                seen = [0] * p
                for d in draws:
                    seen[sum(a * b for a, b in zip(d, e)) % p] += 1
                worst = max(worst, Fraction(max(seen), len(draws)))
    check("%d |" % p, Fraction(1, p) < worst <= Fraction(2, p - 1), "%.4f, %.4f, %.4f" % (worst, 2 / (p - 1), 1 / p))

print("4. The draw after a view, chain 8: fresh signs, masks solved from the true values; of 300 draws, those that keep the view; shares of K = 0, 1, 2; cells of the comb")
back = {value(8, 128, c, j): (c, j) for c in range(9) for j in range(128)}
at = lambda v, f: sum(c * (1 if x is None else v[x[1]] ** 2 if x[0] == "sq" else v[x]) for x, c in f.items()) % P
for name, lie in (("a true coin", {}), ("a false coin", {2: 77, ("square", 9): 3})):
    first, kept, seen = Clear(8, 128, True, fair(8), lie), 0, []
    for _ in range(300):
        slots = {x: a if rng.randrange(2) else P - a for x, a in first.v.items() if x[0] == "s"}
        again = Clear(8, 128, True, None, lie, slots, first.true)
        kept += again.known == first.known and again.opened == first.opened and {j: at(again.v, f) for j, f in coin(0, 8, 128, True, first.opened, first.known).items()} == first.true
        seen.append(back.get(again.total()))
    if lie:
        check(name + "; draws whose total is no value of E", kept == 300 and seen.count(None) > 100, kept, seen.count(None))
    else:
        rate = [sum(c == i for c, _ in seen) / 300 for i in range(3)]
        check(name, kept == 300 and all(abs(x - 2.0 ** -(i + 1)) < 0.08 for i, x in enumerate(rate)) and len({j for _, j in seen}) > 100, kept, *["%.2f" % x for x in rate], len({j for _, j in seen}))
print("5. The order of Lemma Q3, chain 8 with the tree: one tape and one v_H, twelve draws of the signs | distinct views; views in which all claims are true")
S5, Q5 = squares(8, 128, True)
draw = lambda *shape: [draw(*shape[1:]) for _ in range(shape[0])] if shape else rng.randrange(P)
tape = dict(size=[rng.randrange(1, P // 2) for _ in range(S5)], t=draw(Q5), o=draw(), link=draw(LINK), weights=draw(LINK), df=draw(LANES, S5 + Q5), ss=draw(LANES))


def solved(signs, theta, lie=(), moved=None):
    """Sources, masks, u from the score, mu from the link, spare slots from the differences and the last slot from the spare sum. The cheaters' shares are 0."""
    v = {("s", 0, i): a if b else P - a for i, (a, b) in enumerate(zip(tape["size"], signs))}
    opened, known, w = [a * a % P for a in tape["size"]], {}, spare_weights(S5, Q5)
    v["u", 0] = (tape["o"] - theta) % P

    def now(j, f):
        if j < Q5:
            v["m", 0, j] = 0
            v["m", 0, j] = (at(v, f) - tape["t"][j]) % P
        known[j] = (at(v, f) + dict(lie).get(j, 0)) % P
    coin(0, 8, 128, True, opened, known, now)
    v.update({("mu", 0, j): (tape["link"][j] - tape["weights"][j] * v["u", 0]) % P for j in range(LINK)})
    made = lanes(0, 0, 8, 128, True, opened, known, repr((opened, known, tape["o"])).encode())
    names = [("s", 0, i) for i in range(S5)] + [("m", 0, i) for i in range(Q5)]
    for l, y in enumerate(made):
        v.update({("r", 0, l, p): (h * v[z] - e) % P for z, h, p, e in zip(names, y["h"], y["place"], tape["df"][l])})
        v["v", 0, l] = (sum(w[p] * v["r", 0, l, p] ** 2 for p in range(S5 + Q5)) - tape["ss"][l]) % P
    df = [[(e + ((l, i) == moved)) % P for i, e in enumerate(es)] for l, es in enumerate(tape["df"])]
    found = claims(0, 0, 0, 8, 128, True, made, df, tape["ss"], tape["link"], tape["weights"])
    return tuple(sorted(known.items())), tuple(at(v, f) for f, _ in found), all(at(v, f) == t for f, t in found)


coin_of = lambda b: value(8, 128, next((i for i in range(8) if not b[i]), 8), sum(x << i for i, x in enumerate(b[8:])))
signs = [[rng.randrange(2) for _ in range(S5)] for _ in range(12)]
for name, more, one, true in (("a true coin", {}, True, 12), ("a false last opening", dict(lie={Q5: 5}), True, 0), ("control: a false difference", dict(moved=(0, 3)), False, 0), ("control: a false inner opening", dict(lie={2: 5}), False, 0)):
    views = [solved(b, (123456789 - coin_of(b)) % P, **more) for b in signs]
    check(name + " |", (len(set(views)) == 1) == one and sum(x[2] for x in views) == true, len(set(views)), sum(x[2] for x in views))
print("all checks hold" if not failed else "FAILED: %s" % failed)
sys.exit(1 if failed else 0)
