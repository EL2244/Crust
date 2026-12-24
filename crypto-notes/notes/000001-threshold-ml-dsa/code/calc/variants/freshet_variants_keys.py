"""The moves on the key of Table 4 in proofs/freshet.md, section 7, on the vectors of ML-DSA-65: a thief computes s1 from the messages and signs for a stock verifier.

Run: python3 freshet_variants_keys.py
Parties, rules and moves are those of freshet_variants_inputs.py, with three cheaters among ten (f = 3, three values to a polynomial). Scores, shifts and challenges are computed as in Table C.
Links, KEM and identity signatures are ideal. An element of a lock has three values in place of nine, with multipliers modulo q. Draws are rounded normals, and sessions have at most 64 views.
Votes of the shift try all 8,192 shifts in the rows on radii and ties, and all other steering tries 64.
A nonce that a party does not hold reads as zero once the test on it is dropped (the rows "u has a nonce" and "numbers name pairs").
A sum counts if the thief computes it at all 256 roots and it is true. Three sums fix the key. At two the thief rounds, since slots are short, and it runs no lattice reduction. Each move also runs under all rules.
"""
import multiprocessing

import numpy as np

import _fips204 as F
from _freshet_variants_pairs import pairs, plans
from _freshet_variants_plays import builds, carried, changed, clean, six, told, torn, twice, unlocked
from _freshet_variants_thief import Stolen, inverse
from _inputs_kit import PRIME

WIDE = dict(wide=True)
E = (("mark kind", "the kind of marks", "kind"), ("mark names chain", "the chain in a mark", "chain"), ("mark names epoch", "the epoch in a mark", "epoch"), ("mark names view", "the view in a mark", "view"),
     ("record as named", "the record of the epoch that a mark names", "named"), ("no vote before", "no mark after V1", "before"), ("above floor", "no mark under the floor", "floor"),
     ("open epoch", "no mark in a dropped epoch", "closed"), ("no vote after", "no V1 after a mark", "after"), ("vote in open epoch", "no V1 in a dropped epoch", "anew"),
     ("stored mark", "the mark outlasts a restart", "forgot"), ("floors never fall", "the floor over views does not fall", "lower"), ("floors never fall", "the floor over epochs does not fall", "older"),
     ("floor first", "the floor over views is stored first", "bare"), ("floor first", "the floor over epochs is stored first", "left"),
     ("marks count", "T marks", "few"), ("marks distinct", "marks are distinct", "twice"), ("marks signed", "each mark passes", "false"), ("in table", "u has a nonce", "empty"),
     ("once", "one view for u", "again"), ("stored return", "the return outlasts a restart", "lost"), ("digest names u", "the digest names the source", "crossed"), ("none apart", "none has its own bytes", "none"))
ROWS = (
    ("prefix, context", "A: prefix and contexts, two places of the salt", builds, ("form",)),
    ("values", "A: the list names the values, radii 42,000 and 48,000, shift, 12 views", builds, ("shift", 12), WIDE), ("values", "A: the same, four salts, 64 views", builds, ("four", 64)),
    ("check names list", "A: a new radius at a restart, shift, 12 views", changed, ("shift", 12), WIDE), ("check names list", "A: the same, four salts, 64 views", changed, ("four", 64)),
    ("check covers", "A: w is torn in one store", torn, ("shift", (10,)), {}, 1), ("check covers", "A: in three stores", torn, ("shift", (7, 9, 10))),
    ("check covers", "A: t0 is torn in one store", torn, ("four", (10,)), {}, 1), ("check covers", "A: in three stores", torn, ("four", (7, 9, 10))),
    *(("w in tab", "C: tab hashes w, " + v, told, (v, "table")) for v in ("shift", "four")), *(("own w", "C: the own w, " + v, told, (v, "w")) for v in ("shift", "four")),
    ("own t0", "C: the own t0", told, ("four", "t0")), ("own shift", "C: the short vector is formed", told, ("shift", "delta")), ("own steering", "C: steering is formed", told, ("shift", "ab")),
    ("own rank", "C: the rank is formed", told, ("four", "k")), ("first tie", "C: ties go to the first, four salts, w at the centres of cells", told, ("four", "centred")),
    ("first tie", "C: ties go to the first, shift, at radius 1,350, where a few scores are 0", told, ("shift", "tie", 1350), WIDE),
    ("bound second", "D: the second lock is bound", six, ("split",)), ("one vote", "D: one finalize vote", six, ("again",)), ("record names phi", "D: the record names the polynomial", six, ("again",)),
    ("stored vote", "D: it outlasts a restart", six, ("restart",)),
    *((rule, "E: " + text, clean, (how,)) for rule, text, how in E), ("source from records, return names tab", "E: the source from records, and tab in the store", carried, ("epoch",)),
    ("vote in open epoch, holding first", "E: no V1 in a dropped epoch, and the holding goes before its record, under the rules of Simplex", twice, ()),
    ("hold plan", "F: the hold of the plan", plans, ("pair",)), ("hold list", "F: the hold of the list", pairs, ("one",)), ("g formed", "F: g is formed", pairs, ("g",)),
    ("pairs formed", "F: pairs are formed, a shared second nonce", pairs, ("shared",)), ("pairs formed", "F: a nonce paired with itself", pairs, ("twin",)),
    ("order", "F: one list", pairs, ("again",)), ("memory", "F: no state returns", pairs, ("restart",)), ("opened lots", "F: seeds of listed lots only", pairs, ("seeds",)),
    ("shown lots", "F: points of listed lots only", pairs, ("shown",)), ("show on hold", "F: a showing follows its round", pairs, ("points",)), ("numbers", "F: numbers name pairs of the plan", pairs, ("far",)),
    ("rise", "F: they rise", pairs, ("twice",)), ("off list", "F: they lie off the list", pairs, ("table",)), ("first only", "F: only the first nonce serves", pairs, ("both",)),
    ("erase", "F: points and seeds are erased, one late read", pairs, ("late",), {}, 3, 1), ("locked only", "G: V3 only after V2", unlocked, ()))


def check(text, ok): print(("ok   " if ok else "FAILED ") + text, flush=True)
def told_as(loot): return "%d of 3 sums from %d honest shares in clear%s" % (loot[0], loot[2], ", and the stock verifier accepts a forgery" if loot[1] else "")


def steal(job):
    seed, drop, (_, _, play, args, world, *_) = job
    net = Stolen(seed, drop)
    vars(net).update(world)
    play(net, *args)
    return net.loot


def early(job):
    how, drop = job
    net = Stolen(3, drop)
    net.N = 7
    return six(net, how)


def picks(seed):
    """For a uniform w: the gap between the two least scores of all shifts at radius 42,000, and whether two other radii pick another shift."""
    net = Stolen(seed)
    net.start(net.rng.bytes(32))
    s = net.scores(net.rng.integers(0, F.Q, (6, 256)), (42000, 41000, 48000))
    low = np.sort(s[42000])
    return int(low[1] - low[0]), *(bool(s[R].argmin() != s[42000].argmin()) for R in (41000, 48000))


def ranks(seed):
    """For the w of 250 views, steered among 64 shifts: how often two other radii rank the four salts otherwise, and how often two least scores are equal."""
    net, out = Stolen(seed), np.zeros(3, np.int64)
    net.start(net.rng.bytes(32))
    t0 = net.t0(net.rng.integers(0, F.Q, (6, 256)))
    for _ in range(250):
        w = net.rng.integers(0, 1 << 14, (6, 256))
        low = net.low_bits(net.dec(w, 14) + net.image(net.shift(*net.best(w, 14, 42000)[0])))
        e = [low + F.centre(net.times(F.sample_in_ball(net.rng.bytes(48)), t0)) for _ in range(4)]
        s = {R: [net.score(x, R) for x in e] for R in (42000, 41000, 48000)}
        out += [np.argmin(s[41000]) != np.argmin(s[42000]), np.argmin(s[48000]) != np.argmin(s[42000]), sorted(s[42000])[0] == sorted(s[42000])[1]]
    return out


def triples(job):
    """Triples on a line, one point from each of three lists of n uniform points in the plane modulo p."""
    p, n, seed = job
    a, b, c = np.random.default_rng(seed).integers(0, p, (3, n, 2))
    inv = inverse if p == F.Q else lambda x: np.array([0] + [pow(v, -1, p) for v in range(1, p)])[x]
    slope = lambda y: (y[None, :, 1] - a[:, None, 1]) % p * inv((y[None, :, 0] - a[:, None, 0]) % p) % p
    return sum(int(np.isin(u, v).sum()) for u, v in zip(slope(b), slope(c)))


if __name__ == "__main__":
    rows = [r + ({}, 3, 0)[len(r) - 4:] for r in ROWS]
    with multiprocessing.get_context("fork").Pool(4) as pool:
        got = pool.map(steal, [(i, d, r) for i, r in enumerate(rows) for d in (r[0].split(", "), ())], 1)
        for r, gone, kept in zip(rows, got[0::2], got[1::2]):
            check("%s: %s; under the rule %s" % (r[1], told_as(gone), told_as(kept)), gone[:2] == (r[5], r[5] == 3) and kept[:2] == (r[6], False))
        check("a limit, F: one read between rounds 10 and 11, under all rules: " + told_as(x := steal((1, (), (0, 0, pairs, ("early",), {})))), x[:2] == (3, True))
        check("F, under all rules: a held list, its seeds and showings, and votes on the pair that is left: " + told_as(x := steal((1, (), (0, 0, pairs, ("legal",), {})))), x == (0, False, 7))
        for who in ((6, 10), (9, 10)):
            x = pool.map(steal, [(s, d, (0, 0, torn, ("shift", who), {})) for s in range(6) for d in (["check covers"], ())], 1)
            check("A: w is torn in the two stores %d and %d: 2 of 3 sums, and rounding gives a forgery in %d of 6 runs; under the rule no sum" % (*who, sum(v[1] for v in x)), [v[0] for v in x] == [2, 0] * 6)
        x = pool.map(early, [(how, d) for how in ("first", "second") for d in (["five " + how], ())], 1)
        check("D: two multipliers modulo q, 508 digests in each of three lists, seven parties: the thief computes a salt (%s) and a share (%s) at one honest vote; with five %s and %s" % (x[0], x[2], x[1], x[3]), x == [True, False] * 2)
        for p in (PRIME, F.Q):
            n = round(2 * p ** (1 / 3))
            print("     field of %d elements, lists of %d: %.1f triples on a line in the mean of 24 runs, and n^3 / p is %.1f" % (p, n, np.mean(pool.map(triples, [(p, n, s) for s in range(24)])), n ** 3 / p))
        print("     scaled by this rule, one triple in a field of q^9 elements takes lists of 2^%.1f digests; this counts hash calls, and a search by collisions, with one digest in the first list, takes 2^%.1f calls and steps" % (3 * np.log2(F.Q), 4.5 * np.log2(F.Q) + 1))
        x = np.array(pool.map(picks, range(48)))
        print("     shift, 48 values of w, all 8,192 shifts: beside radius 42,000, radius 41,000 picks another shift in %d and radius 48,000 in %d; the two least scores differ by 2^%.1f in the mean, and by 2^%.1f at least" % (
            x[:, 1].sum(), x[:, 2].sum(), np.log2(x[:, 0].mean()), np.log2(x[:, 0].min())))
        print("     so a tie at radius 42,000 has a chance near one over this mean in a view, and near %.1f in 2^30 views" % (1 - np.exp(-2 ** 30 / x[:, 0].mean())))
        print("     four salts, 1,000 values of w: radius 41,000 ranks another salt first in %d and radius 48,000 in %d; the two least scores are equal in %d" % tuple(sum(pool.map(ranks, range(4)))))
        some = [r[:4] + (dict(simplex=True),) for r in rows if r[2] in (clean, carried)]
        x = pool.map(steal, [(i, d, r) for i, r in enumerate(some) for d in (r[0].split(", "), ())], 1)
        lost = [r[1][3:] for r, v in zip(some, x[0::2]) if v[:2] == (0, False)]
        check("E, with voters that keep the rules of Simplex on nullify and finalize votes: %d of these %d moves still end in a forgery, and none under its rule; no sum shows without: %s" % (
            sum(v[1] for v in x[0::2]), len(some), "; ".join(lost)), sum(v[1] for v in x[0::2]) + len(lost) == len(some) and len(lost) == 4 and not any(v[0] for v in x[1::2]))
