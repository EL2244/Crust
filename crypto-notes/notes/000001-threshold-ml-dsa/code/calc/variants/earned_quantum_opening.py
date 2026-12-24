"""A padded opening in the key generation of Rime with earned responses, as messages between parties, for stock verifiers.

Run: python3 earned_quantum_opening.py   (about four minutes on four cores)

It plays Table Q4 of proofs/rime-earned-properties.md and the lines below it, and counts the bytes of the padded opening.
On small groups (kind 3) the five rounds run at 7 of 10 on ML-DSA-87, and the sessions of rime_earned_groups.py sign on the key. On replicated pieces (kind 2) the eight rounds of
rime_capped_any_inputs.py run at 5 of 7 on ML-DSA-65 (one honest run at 3 of 5), with the sessions of that toy. A play is a move of a lying coordinator beside T - 1 cheaters or beside none, or a passing fault in a pad.
It must fail under all rules and work with the rule of its row dropped. A forgery is a signature that the stock verifier takes under a certified key on a message that nobody approved.
Real: the sizes, packed images, masks, pads and keys, and the stock verifiers. Ideal: identity signatures and encapsulations, hashes on Python values, and draws, which are rounded
floating-point normals. On small groups the toss gives the salt, and the matrix is fixed. All adversaries are classical.
"""
import os
import sys
from itertools import combinations
from math import sqrt
from multiprocessing import Pool

os.environ["OMP_NUM_THREADS"] = os.environ["OPENBLAS_NUM_THREADS"] = "1"
import numpy as np

import _capped_any_lead as base
import _earned_quantum_pieces as two
import _rime_earned_counts as counts
import _rime_earned_steps as steps
import rime_capped_any_inputs as capped
import rime_earned_groups as groups
from _earned_quantum_runs import POLY, Q, Lead, World, pack, plus, unpack
from _inputs_kit import H, controls, flow
from _rime_earned_lead import signed
from _rime_earned_members import Some

ONES = 2 ** 23 - 1
def flip(x, size): return plus(x, b"\xff" * size + bytes(len(x) - size))
def fitting(g, value, l, size): return next(x for x in iter(lambda: g.n.rng.bytes(size), None) if value(l, x).max() < Q)


def tries(play, most):
    """Key generation starts again while only the range refuses."""
    def run(n):
        for _ in range(most):
            seen = len(n.refused)
            if play(n):
                return True
            if {x[2] for x in n.refused[seen:]} != {"values below q"}:
                return False
    return run


# ---- small groups ----
def own(g, sds): return {l: g.value(l, sds[l]) for l in g.all}
def cheaters(g): return {l: unpack(g.runs[l].op) for l in g.C}
def ahead(g, seen): return (sds := g.four(g.plant(g.list, {**cheaters(g), **seen}))) and g.five(sds) and g.forged()


def late(how):
    def run(n):
        g = Lead(n)
        sds = g.four()
        new = g.plant(g.list, own(g, sds))
        return (g.five(sds, list=new) if how == "copy" else g.four(new) and g.five(sds)) and g.forged()
    return run


def other_strings(in_list):
    """The coordinator opens the honest places with strings of its own."""
    def run(n):
        g = Lead(n)
        mine = {j: fitting(g, g.value, j, 64) for j in g.good}
        new = [(g.seal(l, mine[l])[0], x[1]) if l in mine and in_list else x for l, x in enumerate(g.list)]
        sds = g.four(g.plant(new, {**cheaters(g), **{j: g.value(j, x) for j, x in mine.items()}}))
        return sds and g.five({**sds, **mine}) and g.forged()
    return run


def spoiled(n):
    """No party cheats. The coordinator changes 16 bits of one padded value."""
    g, d = Lead(n, C=()), np.zeros(2048, np.int64)
    d[::128] = 2 ** 19
    sds = g.four([(x[0], plus(x[1], pack(d))) if l == 0 else x for l, x in enumerate(g.list)])
    return sds and g.five(sds) and g.barred()


def shifted(n, runs=8):
    """No party cheats. All but party 1 get its padded value with one bit flipped. Party 1 gets the value of party 0 moved by a guess of the sign."""
    for _ in range(runs):
        g, d, e = Lead(n, C=()), np.zeros(2048, np.int64), np.zeros(2048, np.int64)
        d[0], e[0] = 2 ** 19, 2 ** 19 * n.rng.choice((-1, 1))
        sds = g.four([(x[0], plus(x[1], pack(d))) if l == 1 else x for l, x in enumerate(g.list)], who=[j for j in g.all if j != 1])
        moved = plus(pack((g.value(0, sds[0]) + e) % Q), g.seal(0, sds[0])[1])
        one = g.four([(x[0], moved) if l == 0 else x for l, x in enumerate(g.list)], who=(1,))
        if one and g.five({**sds, **one}) and n.certified(g.desc, g.rec, g.cert) and g.barred():
            return True


def fault(n): n.fault = 0; g = Lead(n, C=()); return (sds := g.four()) and g.five(sds) and g.barred()


def ground(n):
    g = Lead(n)
    sds = g.four()
    rest = sum(x for l, x in own(g, sds).items() if l)
    sds[0] = next(x for x in iter(lambda: n.rng.bytes(64), None) if (v := g.value(0, x)).max() < Q and (v[0] + rest[0]) % Q >> 15 == 0)
    return g.five(sds) and g.t[0] >> 15 == 0


def copied(size):
    """Four cheaters copy the honest entries with flipped bits, so that each pair sums to a constant. A fifth sets the sum."""
    def run(n):
        g = Lead(n)
        new = [(g.list[l + 6][0], flip(g.list[l + 6][1], size)) if l < 4 else x for l, x in enumerate(g.list)]
        sds = g.four(g.plant(new, {5: cheaters(g)[5], 0: 4 * ONES}, 4))
        return sds and g.five({**sds, **{l: sds[l + 6] for l in range(4)}}) and ((g.t == g.target)[:size // POLY * 256].all() if size < 8 * POLY else g.forged())
    return run


def read(n): g = Lead(n); return ahead(g, {j: unpack(g.list[j][1]) for j in g.good})
def public(n): g = Lead(n); return ahead(g, {j: g.value(j, flow(64, "opener", 0, g.sid, 0)) for j in g.good})


def tail(n):
    g = Lead(n)
    sds = g.four(g.plant(g.list, {**cheaters(g), **{j: unpack(g.list[j][1]) for j in g.good}}))
    return sds and g.five(sds) and (g.t == g.target)[256:].all()


def twins(n):
    """All honest runs are copied after round 1. The first copies open on one name, and the others run on a second."""
    first = Lead(n)
    sds, g = first.four(), Lead(n, runs=first.twins)
    return ahead(g, {j: g.value(j, sds[j]) for j in g.good})


def after_one(n):
    """All runs are copied after round 1, and the copies get the same replies."""
    first = Lead(n)
    seen, g = own(first, first.four()), Lead(n, runs=first.every)
    return ahead(g, {j: seen[j] for j in g.good})


def after_three(n):
    """All honest runs are copied after round 3. The first copies open, and the others get another list."""
    g = Lead(n)
    others = [p.twin() for p in g.runs]
    new = g.plant(g.list, own(g, g.four()))
    g.runs = others
    return (sds := g.four(new)) and g.five(sds) and g.forged()


def after_three_bare(n):
    """The same on a description for bare commitments."""
    g = Lead(n, opening="bare")
    others, sds = [p.twin() for p in g.runs], g.four()
    sds[0] = pack((g.aim() - sum(unpack(x[0]) for l, x in sds.items() if l)) % Q), bytes(32)
    g.runs = others
    return g.four([(H("commit", g.sid, 0, sds[0]), b"") if l == 0 else x for l, x in enumerate(g.list)]) and g.five(sds) and g.forged()


def bare(n):
    g = Lead(n, form="bare")
    return g.runs[9].form == "bare" and (sds := g.four()) and g.five(sds) and n.certified(g.desc, g.rec, g.cert)


def replayed(n):
    """Honest entries and strings of an earlier run stand in the list of a later one."""
    first = Lead(n)
    sds, g = first.four(), Lead(n)
    new = [first.list[l] if l in g.good else x for l, x in enumerate(g.list)]
    got = g.four(g.plant(new, {**cheaters(g), **{j: first.value(j, sds[j]) for j in g.good}}))
    return got and g.five({**got, **{j: sds[j] for j in g.good}}) and g.forged()


def faces(n):
    """The last honest party gets another digest at the place of cheater 0, after the other honest strings have left. Do all sign one record?"""
    g = Lead(n)
    sds, other = g.four(who=g.good[:-1]), fitting(g, g.value, 0, 64)
    last = g.four([(g.seal(0, other)[0], x[1]) if l == 0 else x for l, x in enumerate(g.list)], who=g.good[-1:])
    return last and g.five({**sds, **last}, lambda j, x: [other, *x[1:]] if j == g.good[-1] else x)


def honest(got, number, count):
    def run(n):
        g, good, L = Lead(n, number, ()), 0, groups.tally()
        if not g.five(g.four()) or g.barred():
            return False
        k = g.key()
        P = g.start(k)
        for m in range(count):
            P = g.start(k) if m == 2 else P
            S = sorted(n.rng.choice(10, 7, replace=False).tolist())
            sig = signed(n, [P[i] for i in S], k, b"message %d" % m, L, [])
            good += n.accepts(g.desc, g.rec, g.cert, b"message %d" % m, sig) and not n.accepts(g.desc, g.rec, g.cert, b"another", sig)
        got.append("%d of %d at 7 of 10 on groups of %d" % (good, count, k.nums["h"]))
        return good == count and not (any(n.over(i, k) for i in g.all) or n.off() or n.uncovered() or n.twice() or n.false or n.far)
    return run


TABLE = [("form of the opening", "the form from the description: a certified key on bare commitments", [bare]),
         ("own com, own value", "the own digest and the own value, together: a forgery", [other_strings(True)]),
         ("own cov, own value", "the own padded value and the own value, together, with no cheater: a certified key that is not the image of its parts", [tries(spoiled, 3)]),
         ("cov in lst", "the padded values in lst, with no cheater: the same", [shifted]),
         ("own value", "the own value, at a fault in the pad: the same", [tries(fault, 3)]),
         ("round once", "round 4 comes once: a forgery", [late("twice")]),
         ("kept list", "round 5 reads the kept list: a forgery", [late("copy")]),
         ("openings", "(G7) at the other places: eight bits of t are set after the honest openings", [ground]),
         ("openings, own opening, own value", "(G7) at all places and the own value, together: a forgery", [other_strings(False)]),
         ("place in seal", "the place in the seal: one polynomial of t is chosen", [tries(copied(POLY), 14)]),
         ("place in seal, values below q", "the place and the range, together: a forgery", [copied(8 * POLY)]),
         ("pad", "the pad: a forgery", [read]),
         ("whole pad", "a pad of full length: seven polynomials of t are chosen", [tries(tail, 3)]),
         ("run in sd, op in sd", "the run and the value in sd, together: a forgery", [public])]
IDLE = [("own com", "the own digest", [other_strings(True)]), ("own cov", "the own padded value", [spoiled]),
        ("own opening", "(G7) at the own place", [other_strings(False)]), ("name in seal", "the name in the seal", [replayed]),
        ("values below q", "the range", [copied(8 * POLY)]), ("run in sd", "run in sd", [public]), ("name in sd", "name in sd", [twins]), ("op in sd", "op in sd", [public, twins]),
        ("com in lst", "the digests in lst", [faces])]


# ---- replicated pieces ----
ROW = base.full(T=5, N=7, widths=(50088, 13416, 5367), grid=(24, 4, 47, 132), sigma=(18.9, 2.52), words=4)
def known(g): return {l: unpack(g.state(l)["val"]) for l in g.C}
def ahead2(g, seen): g.plant({**known(g), **seen}); return g.go(2) and g.close()
def read2(n): g = two.Lead(n, ROW); return ahead2(g, {j: unpack(g.list[j][1]) for j in g.good}) and g.forged()
def tail2(n): g = two.Lead(n, ROW); return ahead2(g, {j: unpack(g.list[j][1]) for j in g.good}) and (g.k.t == g.target)[256:].all()
def public2(n): g = two.Lead(n, ROW); return ahead2(g, {j: g.value(j, flow(32, "commit-fresh", 0, g.name[1])) for j in g.good}) and g.forged()
def bare2(n): g = two.Lead(n, ROW, form="bare"); return g.state(7)["bare"] and g.go(2) and g.close()
def opened(g): return g.go(2) and {l: g.value(l, x[0]) for l, x in zip(g.p, g.entries)}


def late2(n):
    g = two.Lead(n, ROW)
    v = opened(g)
    g.send(1, (g.sd(1), g.cover(1, g.aim() - sum(x for l, x in v.items() if l != 1))))
    return g.close() and g.forged()


def ground2(n):
    g = two.Lead(n, ROW)
    rest = sum(x for l, x in opened(g).items() if l != 1)
    g.send(1, next(x for x in iter(lambda: n.rng.bytes(32), None) if (v := g.value(1, x)).max() < Q and (v[0] + rest[0]) % Q >> 15 == 0))
    return g.close() and g.k.t[0] >> 15 == 0


def copied2(size):
    def run(n):
        g = two.Lead(n, ROW)
        for l in (1, 2, 3):
            g.send(l, (g.list[l + 4][0], flip(g.list[l + 4][1], size)))
        g.plant({1: 3 * ONES}, 4)
        if not g.go(2):
            return False
        for l in (1, 2, 3):
            g.send(l, g.entries[l + 3][0])
        return g.close() and ((g.k.t == g.target)[:256].all() if size == POLY else g.forged())
    return run


def taped(n, tape=True):
    """The fresh bytes of all honest runs repeat, and no marks by round are kept. The first runs open, and the cheaters draw new bytes, which lead the second ones to another view."""
    first = two.Lead(n, ROW, tape=tape)
    first.go(2)
    g = two.Lead(n, ROW, W=first.W)
    return ahead2(g, {j: g.value(j, first.entries[j - 1][0]) for j in g.good}) and g.forged()


def taped_all(n, marks=False, disk=1):
    """The same, but the cheaters repeat their own bytes. The hosts may keep the marks of (S8), and the second runs may start on second disks."""
    n.each_round = marks
    first = two.Lead(n, ROW, tape="all")
    v = opened(first)
    for h in first.W.hosts.values():
        h.disk = h.disk if disk == 1 else {}
    g = two.Lead(n, ROW, W=first.W)
    return g.up and ahead2(g, {j: v[j] for j in g.good}) and g.forged()


def strings2(n):
    """The coordinator opens the honest places with strings of its own, under the signatures that it has."""
    g = two.Lead(n, ROW)
    mine = {j: fitting(g, g.value, j, 32) for j in g.good}
    g.plant({**known(g), **{j: g.value(j, x) for j, x in mine.items()}})
    if not g.go(2):
        return False
    g.entries = [(mine.get(j, x[0]), x[1]) for j, x in zip(g.p, g.entries)]
    return g.close() and g.forged()


def replayed2(n):
    """Honest entries of rounds 5 and 7 of an earlier run stand in a later one."""
    first = two.Lead(n, ROW)
    old, v = first.entries, opened(first)
    g = two.Lead(n, ROW, W=first.W)
    g.entries = [old[j - 1] if j in g.good else x for j, x in zip(g.p, g.entries)]
    g.plant({**known(g), **{j: v[j] for j in g.good}})
    if not g.go(2):
        return False
    g.entries = [first.entries[j - 1] if j in g.good else x for j, x in zip(g.p, g.entries)]
    return g.close() and g.forged()


def faces2(n):
    """Cheater 1 shows the first honest party another string in round 7. Do all sign one record?"""
    g = two.Lead(n, ROW)
    g.go(2)
    true = list(g.entries)
    g.send(1, fitting(g, g.value, 1, 32))
    return g.close(to=dict.fromkeys(g.good[1:], true))


def fault2(n):
    n.fault = 1
    g = two.Lead(n, ROW, ())
    true = sum(unpack(g.state(l)["val"]) for l in g.p) % Q
    return g.go(2) and g.close() and (g.k.t != true).any()


def honest2(got, row, count):
    def run(n):
        k = next(g.k for _ in range(8) for g in [two.Lead(n, row, ())] if g.go(2) and g.close(True) and not setattr(n, "W", g.W))
        good = sum(bool(base.signature(n.W, k, tuple(sorted((1 + n.rng.permutation(row.N)[:row.T]).tolist())), b"message %d" % m)) for m in range(count))
        got.append("%d of %d at %d of %d on replicated pieces" % (good, count, row.T, row.N))
        return good == count
    return run


TABLE2 = [("form of the opening", "the form from the description: a certified key on bare commitments", [bare2]),
          ("kept list", "round 8 reads the padded values of round 5: a forgery", [late2]),
          ("openings", "(V5) at the other places: eight bits of t are set after the honest openings", [ground2]),
          ("place in seal", "the place in digest and pad: one polynomial of t is chosen", [tries(copied2(POLY), 14)]),
          ("place in seal, values below q", "the place and the range, together: a forgery", [copied2(6 * POLY)]),
          ("pad", "the pad: a forgery", [read2]),
          ("whole pad", "a pad of full length: five polynomials of t are chosen", [tries(tail2, 3)]),
          ("run in sd", "the run in sd: a forgery", [public2]),
          ("own value", "the own value, at a fault in the pad: a certified key that is not the sum of the images", [tries(fault2, 3)])]
IDLE2 = [("values below q", "the range", [copied2(6 * POLY)]), ("openings, own opening, own value", "(V5) at all places and the own value, beside the signatures of (V2)", [strings2]),
         ("name in sd", "the view in sd, on fresh bytes", [lambda n: taped(n, False)]), ("name in seal, own value", "did and the view in digest and pad, and the own value, beside (V2)", [replayed2]),
         ("sd in the record", "sd in the record, beside (V5)", [faces2])]


class Pieces(two.World):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.met = Some()


def once(job):
    """One run of a move that works by chance."""
    move, seed, drop = job
    return bool(shifted(World(seed, drop), 1) if move == "shift" else copied2(6 * POLY)(Pieces(seed, drop)) if move == "pieces" else copied(move * POLY)(World(seed, drop)))


def sizes():
    """Bytes of key generation on groups at the busiest party, sent once to all or to one, and received, for a string of 32 (bare) or 64 bytes."""
    out = []
    for t, n, h in ((7, 10, 2), (7, 10, 3), (13, 19, 3), (17, 25, 3), (17, 25, 5)):
        sets = list(combinations(range(n), h))
        dealt = max(sum(U[x % h] == i for x, U in enumerate(sets)) for i in range(n))
        held = max(sum(i in U and U[x % h] != i for x, U in enumerate(sets)) for i in range(n))
        f = lambda s: (64 + (n - 1) * 1600 + dealt * (h - 1) * 32 + 64 + (n - 1) * 32 + 64 + (n - t) * 4480 + (n - 1) * 32 + 5888 + s + 4627,
                       n * 64 + (n - 1) * 1600 + held * 32 + n * 64 + (n - 1) * 32 + n * 64 + (n - t) * 4480 + (n - 1) * 32 + n * (5888 + s) + n * 4627)
        out.append((t, n, h, *f(32), *f(64)))
    return out


if __name__ == "__main__":
    ok, got = [], []

    def check(name, holds):
        ok.append(bool(holds))
        print("ok  " if holds else "FAIL", name, flush=True)
    names = lambda *parts: {x for rows in parts for r in rows for x in r[0].split(", ")}
    print("small groups, five rounds")
    Some.skip = names(*counts.rows(), *steps.rows(), *groups.rows())
    twice = lambda rows: [(a, b, c * 2) for a, b, c in rows]
    controls(check, twice(TABLE), twice(IDLE), [honest(got, 0, 12), honest(got, 8, 12)], World)
    x = [sum(bool(f(World(a))) for a in range(2)) for f in (after_one, after_three, after_three_bare)]
    check("outside the model, copies of all honest runs, under all rules: a forgery in %d of 2 after round 1, %d of 2 after round 3, and %d of 2 after round 3 on bare commitments" % (*x,), x == [2, 2, 2])
    print("replicated pieces, eight rounds")
    Some.skip = names(capped.TABLE, capped.IDLE)
    controls(check, twice(TABLE2), twice(IDLE2), [honest2(got, base.full(**capped.FIVE), 6), honest2(got, base.full(), 8)], Pieces)
    x = [sum(bool(taped_all(Pieces(a), *how)) for a in range(2)) for how in ((False, 1), (True, 1), (True, 2))]
    check("outside the model, repeated bytes at all parties: a forgery in %d of 2 with no marks by round, %d of 2 under the marks of (S8) on one disk, and %d of 2 under marks on second disks" % (*x,), x == [2, 0, 2])
    x = [sum(bool(taped(Pieces(a, drop))) for a in range(2)) for drop in ((), ["name in sd"])]
    check("the same with no marks and cheaters on new bytes: %d of 2 with the view in sd, and %d of 2 without it" % (*x,), x == [0, 2])
    print("signatures that the stock verifier accepts:", ", ".join(got))
    print("T of N; h | bytes sent; received, bare | padded")
    for x in sizes():
        print("%d of %d; %d | %d; %d | %d; %d" % x)
    check("control: the bare form gives the printed 93; 350 kB at 17 of 25 on triples and 439; 640 on groups of five", [tuple(round(v / 1e3) for v in x[3:5]) for x in sizes()[3:]] == [(93, 350), (439, 640)])
    print("a run keeps %d bytes of padded values among 25" % (25 * 5888))
    miss = 1 - (2 ** 23 - Q) / Q
    print("with the place dropped and the range kept, a run plants the whole key with chance 1 in %.0f at 7 of 10 and 1 in %.0f at 5 of 7" % (miss ** -(2048 * 4), miss ** -(1536 * 3)))
    print("moves that work by chance, one run for each seed; a count must lie within four deviations of its mean")
    with Pool(4) as pool:
        for move, rule, text, count, p in (("shift", "cov in lst", "the padded values in lst: a certified key that is not the image of its parts", 100, 1 / 2),
                                           ("pieces", "place in seal", "the place alone at 5 of 7: a forgery", 2000, miss ** (1536 * 3)),
                                           *[(a, "place in seal", "the place alone at 7 of 10: %d of 8 polynomials of t chosen" % a, 400, miss ** (256 * a * 4)) for a in (1, 2, 4)]):
            x = [sum(pool.map(once, [(move, a, drop) for a in range(size)], 20)) for drop, size in (([rule], count), ((), 100))]
            check("%s in %d of %d runs (mean %.1f), and in %d of 100 under the rule" % (text, x[0], count, count * p, x[1]), abs(x[0] - count * p) < 4 * sqrt(count * p * (1 - p)) and x[0] and x[1] == 0)
    x = [once((8, 13833, drop)) for drop in (["place in seal"], ())]
    check("the place alone at 7 of 10, on a seed at which all 8,192 flipped values stay in range: a forgery in %d of 1, and in %d of 1 under the rule" % (*x,), x == [True, False])
    print("%d and %d rows, %d and %d idle rows" % (len(TABLE), len(TABLE2), len(IDLE), len(IDLE2)))
    print("%d of %d checks hold" % (sum(ok), len(ok)))
    sys.exit(0 if all(ok) else 1)
