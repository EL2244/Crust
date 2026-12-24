"""Prices of proofs/key-moves-by-rows.md: a resharing by rows, a repair, set-ups and loads. Sizes of forests come from seed_forest_sets.out.

Run:  python3 rows_move_costs.py              (a second)
      python3 rows_move_costs.py --controls   deals points in place of rows; the first check must then fail

An entry gives kB sent; kB received, in the mean over the places of a committee, and core-seconds on streams from AES.
"""
import sys
from math import ceil, comb, log2

import seed_moves_costs as MV
from seed_moves_costs import CT, EK, H, KEM, LABEL, MARK, SIG, SIGN, TAG, VERIFY, VK, Family, add, show

ROWS, bad, BIND, CELL = "--controls" not in sys.argv, [], 192, 80      # BIND: a hash of a half or a seed; CELL: a hash of a cell
Q, P = 8380417, 60392640 * 8380417 + 1
RING = {5: 1.04e-9, 6: 1.28e-9, 8: 1.75e-9}      # a piece times a point of w bits, as in _lanes.py


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


class Vector:
    """parts: (elements, bits of an element). rings: (elements in a coin or a blind, bits of each, size of the residue field in bits, elements that it weighs)."""

    def __init__(s, parts, rings):
        s.parts, s.rings = parts, rings
        s.size, s.coin = s.bytes(1), sum(ceil(n * b / 8) for n, b, _, _ in rings)
        s.cell = s.size + s.coin
        s.eps = log2(sum(m * 2.0 ** -k for _, _, k, m in rings))

    def bytes(s, width, times=1, blind=False):
        """Bytes of 'times' values for each dealing, where one dealing serves 'width' elements."""
        extra = [(n, b) for n, b, _, _ in s.rings] if blind else []
        if blind and len(extra) == len(s.parts):
            return sum(ceil(times * ceil((n + m) / width) * b / 8) for (n, b), (m, _) in zip(s.parts, extra))
        return sum(ceil(times * ceil(n / width) * b / 8) for n, b in s.parts + extra)


def seeds(w, n=17):
    ell = ceil(256 / w)
    return Vector([(ceil(1280 / w), n * w), (ceil(1536 / w), (n - 1) * w), (1280, 23), (128, 49)], [(ell, n * w, ell * w, ceil(1280 / w) + ceil(1536 / w)), (11, 23, 11 * log2(Q), 1280), (6, 49, 6 * log2(P), 128)])


def large(w):
    ell = ceil(256 / w)
    return Vector([(11 * ceil(256 / w), 17 * w), (ceil(128 / w), 64 * w), (1280, 23)], [(ell, 17 * w, ell * w, 11 * ceil(256 / w)), (ell, 64 * w, ell * w, ceil(128 / w)), (11, 23, 11 * log2(Q), 1280)])


MOULIN = Vector([(2944, 44), (1280, 23)], [(16, 44, 16 * 43.9, 2944), (32, 23, 32 * log2(Q), 1280)])


def keys(partners, parties, signed=True, trees=None):
    """Rounds 0 and 1 of a key run."""
    path = sum(n * ceil(log2(k)) for n, k in trees or [(partners, partners)]) * H / partners      # a path is as long as its sender's tree
    return [64 + partners * (CT + 2 * BIND + 1) + signed * SIG, 64 * parties + partners * (CT + 2 * BIND + signed * (SIG + path)), 2 * partners * KEM + signed * (SIGN + partners * VERIFY)]


def reshare(v, N, f, signed=True, short=True, upto=10):
    """An old and a new place. short: a list that fits goes as the values that fix it. upto: the last round that runs."""
    wd, t = N - f, f + 1
    coins = sum(ceil(ceil(n / wd) * b / 8) for n, b, _, _ in v.rings)
    row, point = v.bytes(wd, t if ROWS else 1, True), v.bytes(wd, 1, True)
    common = MV.PUBLIC + H + N * BIND + N * (N - 1) * CELL + ((2 * t + t * (t + 1) // 2) if short else (2 * N + N * t)) * v.coin      # PUBLIC + H: the task
    piece = v.bytes(t)
    old = add(keys(2 * N - 1, 2 * N, signed, [(N - 1, 2 * N - 1), (N, N)]), [(N - f - 2) * coins + BIND + N * row + (N - 1) * point + 2 * v.coin + 2 * TAG * (N - 1), (N - 1) * point + (N - f - 2) * coins + common + 2 * TAG * (2 * N - 1), 0])
    new = add(keys(N, 2 * N, signed, [(N, 2 * N - 1)]), [2 * TAG * N + CELL * (N - 1) + t * v.coin, N * row + common, 0])
    if upto > 6:
        old = add(old, [3 * TAG * (N - 1) + v.size + piece + TAG * N, (t if short else N - 1) * piece + (t if short else N) * piece + 3 * TAG * (N - 1), 0])
        new = add(new, [0, v.size + TAG * N, 0])
    work = 0.0024 * N      # the code for rows took 0.02, 0.05 and 0.24 s among 10, 25 and 100, signatures included
    return old[:2] + [work], new[:2] + [work]


sheet = lambda v, N, f, short=True: CELL * N * (N - 1) + v.coin * (1 + ((f + 1) * (f + 2) // 2 if short else (f + 1) ** 2)) + v.size + 4448 + N + 300
stored = lambda v, N, f, short=True, signed=True: (CT + signed * VK) * N + 249 + sheet(v, N, f, short) + (f + 1) * v.cell
repair = lambda v, N, f, peers, short=True: peers * (BIND + CT + 128 + v.cell + TAG + 12) + sheet(v, N, f, short)
claims = lambda N: [N * (CT + 192) + N * 224, N * (CT + 192) + N * 224, 2 * N * KEM]      # one round of requests for claims, asked and answered


class Sets:
    """A family with its forest: bytes of keys sent in the mean, bytes on disk, nodes for each set, seeds at a place, tops, sets."""

    def __init__(s, N, f, d, mean, disk, ratio, held, tops, sets):
        s.N, s.f, s.d, s.mean, s.disk, s.ratio, s.seeds, s.tops, s.sets = N, f, d, mean, disk, ratio, held, tops, sets
        s.slots, s.lanes = min(N - 2 * d, d + 1), d + 1


def of(y, flat=False): return Sets(y.N, y.f, y.d, (y.direct if flat else y.mean) * 1e3, (y.whole if flat else y.stored) * 1e3, 1 if flat else y.nodes / y.sets, y.seeds, y.sets if flat else y.tops, y.sets)
def part(n, f=8): return of(MV.crew[n]) if f == 8 else sys.exit("no forest for this crew")


WHOLE = {n: of(MV.F[n]) for n in (10, 13, 19)}
WHOLE[25] = of(MV.both)
COVER = {9: of(MV.nine), 10: of(MV.ten)}
record = lambda L, entry=2 * H: L * SIG + comb(L, 2) * entry


def setup(y, L=None, fails=False, pairs=0):
    """One run at a member. fails: a member is silent at Accept, the dearest end. pairs: this many places and no family."""
    L = L or pairs or y.N
    entry, sent = (H, 0) if pairs else (2 * H, y.mean - MV.fewer(y.tops, y.N, L))
    roots = 0 if pairs else (L - 1) * y.seeds * (y.N - 1 - y.d) / (y.N - 1) * H * 81 / 80 / MV.HASH + (y.ratio * LABEL + 2 * MARK) * y.seeds
    tags = 0 if pairs else (L - 1) * TAG
    return add(keys(L - 1, L), [sent + tags + (L - 1) * entry + SIG, sent + tags + comb(L, 2) * entry + (not fails) * (L - 1) * SIG, roots + SIGN + (not fails) * (L - 1) * VERIFY])


def replay(y):
    """Seconds at the coordinator: all nodes and marks once, and one tree, on the sets that hold neither end."""
    return (y.ratio * LABEL + MARK) * y.sets + y.seeds * (y.N - 1 - y.d) / (y.N - 1) * (MARK + H * 81 / 80 / MV.HASH)


def points(y, w, first=False):
    """Seconds for the points of the masks: at 0 only, or in all slots and lanes."""
    k, lanes = (1, 1) if first else (y.slots, y.lanes)
    return y.seeds * (8 * 10256 / MV.RATE + 2816 * RING[w] * k + 1280 * MV.RES * lanes + 128 * MV.BIG + 4 * LABEL)


def bare(y, w, standby=False):
    """standby: the key is held, and its points in slots and lanes are formed when it first serves."""
    v, f = seeds(w), y.f
    return [v.size + SIG, (f + 1) * v.size + (2 * f + 1) * SIG, points(y, w, True) + (not standby) * points(y, w) + SIGN + (2 * f + 1) * VERIFY]


def padded(y, w, M=None, fails=False):
    v, M = seeds(w), M or y.N
    blinds = M * y.seeds * (8 * v.coin / MV.RATE + 256 * RING[w] + 11 * MV.RES + 6 * MV.BIG)
    return [64 + (M - 1) * (32 + v.coin) + v.size + (not fails) * SIG, 64 * M + 32 + v.size + v.coin + (not fails) * (y.f + 1) * SIG,
            points(y, w, True) + blinds + (not fails) * (points(y, w) + SIGN + (y.f + 1) * VERIFY)]


GAP, PACE, BLOCK = 100, 10, 0.133      # D in blocks and the pace in seconds
span = lambda f: (f + .5) * GAP * BLOCK + (2 * f + 1) * PACE      # until the last rank has ended, with 2f runs that fail and one that succeeds
lying = lambda f: sum((span(f) - a * GAP * BLOCK) // PACE + 1 for a in range(f))      # runs that the f ranks before it can start until then
listing = lambda N: [CT + VK + SIG + 2 * H, N * (CT + VK + SIG + 2 * H), 0]      # registrations, which blocks carry


standing = lambda N: 4 * claims(N)[0] / ((N + 2) // 3 * GAP)      # bytes a block in one direction: four rounds of requests in each (f + 1) D blocks
shown = lambda N, big: ((N + 2) // 3 + 4 * (N == 25 and not big)) * (record(N, H if big else 2 * H) + (not big) * (10256 + H + (N - (N - 1) // 3) * SIG))      # records, shifts and certificates on one link
relayed = lambda y, N, fail, pairs=0, among=1: sum((N - a - 1) * setup(y, N - a, a < fail, pairs)[1] / (among if a == fail else 1) for a in range(fail + 1))      # what a coordinator sends in its runs, where one last run serves 'among' coordinators


def term(N, d=None, w=None):
    """All that a machine on both committees sends, receives and works for one calm move."""
    f = (N - 1) // 3
    d = d or f
    w = w or (6 if N == 25 else 5)
    return add(*reshare(seeds(w), N, f), claims(N), claims(N), setup(WHOLE[N]), bare(WHOLE[N], w, d > f), *([setup(COVER[d]), padded(COVER[d], w)] if d > f else []))


if __name__ == "__main__":
    print("1. Controls")
    o, n = reshare(MOULIN, 25, 8, False, False)
    check("on the vector of majority Moulin an old place among 25 sends %.2f MB and a new one %.2f, printed 0.42 and 0.05" % (o[0] / 1e6, n[0] / 1e6), (round(o[0] / 1e6, 2), round(n[0] / 1e6, 2)) == (0.42, 0.05))
    if not ROWS:
        sys.exit(len(bad) != 1)
    o, n = reshare(MOULIN, 100, 33, False, False)
    check("among 100 these are %.2f and %.2f, printed 1.50 and 0.22; stored %.2f, a repair %.2f, printed 1.86 and 3.20" % (o[0] / 1e6, n[0] / 1e6, stored(MOULIN, 100, 33, False, False) / 1e6, repair(MOULIN, 100, 33, 99, False) / 1e6),
          [round(x / 1e6, 2) for x in (o[0], n[0], stored(MOULIN, 100, 33, False, False), repair(MOULIN, 100, 33, 99, False))] == [1.5, 0.22, 1.86, 3.2])
    check("the vectors have %d, %d and %d bytes with no fill, and log2 eps_1 is %.1f, %.1f and %.1f" % (seeds(8).size, seeds(8, 18).size, large(8).size, seeds(5).eps, seeds(6).eps, large(8).eps),
          (seeds(8).size, seeds(8, 18).size, large(8).size) == (10256, 10608, 10688) and max(seeds(5).eps, seeds(6).eps, large(5).eps, large(8).eps) < -242)
    SET = [("seeds", N, seeds(6 if N == 25 else 5)) for N in (10, 13, 19, 25)] + [("large", N, large(5 if N == 25 else 8)) for N in (25, 50, 100)]
    print("\n2. Rows: old place | new place | with whole lists, received | a run that fails before the commit point | MB at the coordinator, in and out | kB stored | a repair receives, from f + 1 and from all | a round of claims")
    for name, N, v in SET:
        f = (N - 1) // 3
        (o, n), (o2, n2), (o3, n3) = reshare(v, N, f), reshare(v, N, f, short=False), reshare(v, N, f, upto=6)
        print("   %s %d: %s | %s | %.0f, %.0f | %s | %.1f, %.1f | %.0f | %.0f, %.0f | %.0f" % (name, N, show(o), show(n), o2[1] / 1e3, n2[1] / 1e3, show(add(o3, n3)), (N - 1) * (o[0] + n[0]) / 1e6, (N - 1) * (o[1] + n[1]) / 1e6,
              stored(v, N, f) / 1e3, repair(v, N, f, f + 1) / 1e3, repair(v, N, f, N - 1) / 1e3, claims(N)[0] / 1e3))
    print("\n3. Set-ups: calm | a run that fails | f fail in turn, then one ends, MB sent and received, seconds | replay, seconds | record, keys on disk, seeds in memory, kB | MB that the coordinator sends in a run")
    rows = [("whole %d" % N, WHOLE[N], 0) for N in (10, 13, 19, 25)] + [("whole 25, flat", of(MV.both, True), 0), ("whole 13, flat", of(MV.F[13], True), 0)] + [("covering by %d" % d, COVER[d], 0) for d in (9, 10)]
    rows += [("own %d" % n, part(n), 0) for n in (17, 19, 20, 21)] + [("pairs %d" % N, None, N) for N in (25, 50, 100)]
    for name, y, pairs in rows:
        N, f = pairs or y.N, (pairs - 1) // 3 if pairs else y.f
        turn = add(*(setup(y, N - a, True, pairs) for a in range(f)), setup(y, N - f, False, pairs)) if pairs or "whole" in name else None
        print("   %-16s %s | %s | %s | %.2g | %.0f, %.0f, %.0f | %.1f" % (name, show(setup(y, pairs=pairs)), show(setup(y, fails=True, pairs=pairs)), "%.1f, %.1f, %.2g" % (turn[0] / 1e6, turn[1] / 1e6, turn[2]) if turn else "",
              0 if pairs else replay(y), record(N, H if pairs else 2 * H) / 1e3, 0.032 * N if pairs else y.disk / 1e3, 0 if pairs else y.seeds * 0.032, (N - 1) * setup(y, pairs=pairs)[1] / 1e6))
    print("\n4. Loads: bare, and held in reserve | padded, and one that fails")
    for N in (10, 13, 19, 25):
        print("   whole %d: %s, %s" % (N, show(bare(WHOLE[N], 6 if N == 25 else 5)), show(bare(WHOLE[N], 6 if N == 25 else 5, True))))
    for name, y in [("covering by %d" % d, COVER[d]) for d in (9, 10)] + [("own %d" % n, part(n)) for n in (17, 20, 21)]:
        print("   %s: %s, %s" % (name, show(padded(y, 6)), show(padded(y, 6, fails=True))))
    print("\n5. A calm move at a machine on both committees | MB in both directions | kB a block at 4,000 and 27,000 blocks | registrations that blocks carry, kB | the wide form, MB")
    wide = lambda y: sum(add(y.setup(), *MV.move("Frazil", y, y, y.N - y.d - y.f))[:2]) / 1e6
    for name, x, N, y in [("seeds %d" % N, term(N), N, MV.F[N]) for N in (10, 13, 19, 25)] + [("seeds 25, and the covering by %d" % d, term(25, d), 25, None) for d in (9, 10)]:
        print("   %-34s %s | %.2f | %.2f, %.2f | %.0f | %s" % (name, show(x), (x[0] + x[1]) / 1e6, (x[0] + x[1]) / 4e6, (x[0] + x[1]) / 27e6, listing(N)[1] / 1e3, "%.2f" % wide(y) if y else ""))
    y = of(MV.both, True)
    print("   seeds 25 with a flat set-up: %.1f MB" % (sum(add(*reshare(seeds(6), 25, 8), claims(25), claims(25), setup(y), bare(y, 6))[:2]) / 1e6))
    x, MV.RATE = term(25)[2], MV.RATE / 10
    y, LABEL = term(25)[2], 10 * LABEL
    print("   seeds 25 works %.0f core-seconds, %.0f with streams at a tenth of the rate, and %.0f if calls of F take ten times as long too" % (x, y, term(25)[2]))
    MV.RATE, LABEL = MV.RATE * 10, LABEL / 10
    print("\n6. Beside f cheaters, MB that an honest machine sends in a term, with its turns as coordinator, and core-seconds")
    print("   whole runs at all honest coordinators, f fail at each and all take one record | all runs and loads of f lying coordinators | resharings: 2f fail at the honest rank, and lying ranks run at the pace until then (D = 100 blocks, pace 10 s), and the time with three rounds of requests | disk, MB at most")
    for name, N, v in SET[:4]:
        f = (N - 1) // 3
        y, good = WHOLE[N], N - f
        runs = add(*[setup(y, N - a, True) for a in range(f)] * good, setup(y, N - f, False))
        own = [0, 0, 0] if N < 25 else setup(COVER[9])
        load = add(bare(y, 6 if N == 25 else 5), *([padded(COVER[9], 6)] * 4 if N == 25 else []), [80 * v.size, 0, 0])
        one, fail, away = setup(y), add(*reshare(v, N, f, upto=6)), (good - 1) / good      # away: in its own turn a machine sends nothing to itself
        print("   %s %d: %.0f, %.0f s | %.0f, %.0f s | %.0f and %.0f, %.0f s | %.0f" % (name, N, (away * runs[0] + relayed(y, N, f, 0, good)) / 1e6, runs[2], f * ((f + 1) * one[0] + 4 * own[0] + load[0]) / 1e6, f * ((f + 1) * one[2] + 4 * own[2] + load[2]),
              2 * f * (away * fail[0] + (N - 1) * fail[1] / good) / 1e6, lying(f) * fail[0] / 1e6, span(f) + 3 * GAP * BLOCK, N * ((f + 1) * (y.disk + record(N, 2 * H)) + 4 * (N == 25) * (COVER[9].disk + record(N))) / 1e6))
    print("   kB a block: standing requests, in both directions | sheets and cells for f askers, for one sharing and for f | MB of records, shifts and certificates on f links | Mbit/s at the coordinator for one resharing in the pace")
    for name, N, v in SET:
        f, x = (N - 1) // 3, (sheet(v, N, (N - 1) // 3) + v.cell) / 1e3 / GAP
        print("   %s %d: %.2f | %.1f, %.0f | %.0f | %.0f" % (name, N, 2 * standing(N) / 1e3, x, f * x, f * shown(N, name == "large") / 1e6, 8 * (N - 1) * sum(y[1] for y in reshare(v, N, f)) / 1e6 / PACE))
    print("\n7. log2 of places times ciphertexts for a key over a century, if only neighbours meet and if any two do: terms of 4,000 blocks; daily terms")
    for N in (25, 100):
        print("   %d:" % N, "; ".join("%.1f, %.1f" % (log2(t * N * 6 * N), log2(2 * (t * N) ** 2)) for t in (36525 * 86400 / 532, 36525)))
    sys.exit(1 if bad else 0)
