"""Prices of moves of keys on seeds. The sizes of forests come from seed_forest_sets.out.

Run:  python3 seed_moves_costs.py      (a second)

An entry gives kB sent; kB received, in the mean over the places of a committee, and core-seconds on streams from AES at the place with most seeds.
"""
import re
import sys
from itertools import combinations
from math import ceil, comb, log2
from pathlib import Path

import _cores as CO

CT, EK, VK, SIG, H, TAG, ENTRY, PUBLIC = 1568, 1568, 2592, 4627, 64, 32, 128, 32 + 4416
LABEL, HASH = 0.36e-6, 4e8      # seconds for a call of F (as in seed_engine_costs.py); bytes hashed in a second, on lanes (an estimate)
MARK = LABEL      # seconds for a mark or a leaf, which are calls of H' (an estimate); it stays when calls of F take longer
RING, RES, BIG = 1.75e-9, 1e-9, 4e-9      # a piece times a point: in a Galois ring, modulo q or p, modulo P (the first two as in moulin_tables_costs.py)
SIGN, VERIFY, KEM = 2.5e-3, 0.57e-3, 0.06e-3      # OpenSSL 4.0 on a shared machine
RATE = CO.AES
# bytes of the forms; of one element in each check ring, and seconds for its piece; check rings
KEY = dict(Frazil=(10256, 544 + 32 + 37, 256 * RING + 11 * RES + 6 * BIG, 3), Serac=(7184, 544 + 32 + 37, 256 * RING + 11 * RES + 6 * BIG, 3), Yedoma=(7200, 32 + 33, 37 * RES, 2))
# for each form: elements, bits of one, seconds for its piece, and where the form lies
FORMS = dict(Frazil=((160, 136, 8 * RING, "slots"), (192, 128, 8 * RING, "slots"), (1280, 23, RES, "lanes"), (128, 49, BIG, "one")),
             Serac=((160, 136, 8 * RING, "slots"), (1280, 23, RES, "one"), (128, 49, BIG, "one")), Yedoma=((1280, 23, RES, "slots"), (1280, 10, RES, "slots"), (1536, 10, RES, "slots")))
bad, FOREST = [], {}
for line in (Path(__file__).resolve().parent / "seed_forest_sets.out").read_text().splitlines():
    if line.count("|") == 6 and line.startswith("ok"):
        name, *cells = line[5:].split(" | ")
        FOREST[name] = [[float(x) for x in re.findall(r"[\d.]+", c)] for c in cells]
fewer = lambda tops, n, L: 64 * tops * (1 / L - 1 / n)      # both makers of a top lie in L, so a member is sent fewer bytes in the mean
packed = lambda key, k: sum(ceil(ceil(c / k) * bits / 8) for c, bits, _, _ in FORMS[key])      # whole bundles of k elements
timed = lambda key, k: sum(ceil(c / k) * (bits / RATE + t) for c, bits, t, _ in FORMS[key])


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def shown(m): return min(m, 80) + shown(ceil(m / 80)) if m > 1 else 0      # digests on a walk down a tree of 80 branches over m leaves, at most


class Family:
    def __init__(s, name, N, f, d, a):
        (s.sets, s.nodes, s.tops, _), (s.mean, s.most, s.got), (s.direct, _), (s.stored, s.whole), _, (s.again, s.worst) = FOREST["%s, a = %d" % (name, a)]
        s.N, s.f, s.d, s.a, s.seeds = N, f, d, a, s.whole * 1e3 / 32
        s.slots = min(N - 2 * d, d + 1)
        s.lanes = d + 1

    def roots(s, live): return (live - 1) * s.seeds * (s.N - 1 - s.d) / (s.N - 1) * H * 81 / 80 / HASH
    def record(s, L): return L * SIG + comb(L, 2) * ENTRY

    def setup(s, out=0, hello=True, lies=False, direct=False):
        """Bytes sent and received by a member, and seconds, with 'out' places absent from the start, or after a passes that fail."""
        n, L = s.N, s.N - out
        lives = range(L, L - 1 - lies * s.a, -1)      # each pass that fails drops one place
        keys = ((s.direct if direct else s.mean) * 1e3 - fewer(s.sets if direct else s.tops, n, L)) * (1 + lies * s.again)
        up = hello * ((n - 1) * CT + SIG) + keys + sum((x - 1) * (TAG + ENTRY) + SIG for x in lives)
        down = hello * (L - 1) * (CT + SIG + ceil(log2(n - 1)) * H) + keys + sum((x - 1) * TAG for x in lives) + s.record(lives[-1]) - SIG
        leaves = s.seeds * (n - 1 - s.d) / (n - 1)      # the trees of a pair hold the members that both ends hold
        largest = lambda i: round(leaves * max(comb(n - 2 - i, s.d - k) for k in range(i + 1)) / comb(n - 2, s.d))      # the largest subtree after i passes (on a covering, scaled as on all sets)
        walk = lambda i: (shown(largest(i)) + 2 ** i) * H      # with the list of subtree digests
        up += sum((10 * walk(i) + 2 * SIG) / x for i, x in enumerate(lives[:-1]))      # a dispute: two walks of digests, eight paths at most and two signed names
        down += sum((SIG + (x - 1) * ENTRY + walk(i)) / x for i, x in enumerate(lives[:-1]))      # one opener gets a signed vector and a path
        secs = ((1 if direct else s.nodes / s.sets) * LABEL + 2 * MARK) * s.seeds * (1 + lies * s.again) + sum(s.roots(x) + SIGN for x in lives) + hello * (SIGN + (n - 1) * KEM + (L - 1) * (VERIFY + KEM)) + lives[-1] * VERIFY
        return [up, down, secs]


def forms(key, fam, pack=1):
    """Seconds for the points of the masks in all sharings and at 0, which lies apart from the lanes, and at those of the 'pack' points of a bundle that no sharing lists."""
    listed = lambda where: dict(lanes=fam.lanes + 1, one=1, slots=fam.slots)[where]
    return fam.seeds * sum(c * (bits / RATE + t * (listed(at) + max(0, pack - listed(at)) / pack)) + LABEL for c, bits, t, at in FORMS[key])


def move(key, old, new, pack=1, out=0, false=0, short=False):
    """Old place and new place: bytes sent, bytes received, seconds. 'out' places are silent on each side, and 'false' old ones send false items. short: the short form, a variant whose item holds one element in each check ring."""
    size, w, tw, rings = KEY[key]
    N, M, need, D = old.N - out, new.N - out, old.d + old.f + 1, new.d + pack - 1
    item, signers = (w if short else packed(key, pack)) + TAG + CT, D + new.f + 1
    o = [M * item * need / N + short * size * (old.d + 1) / N, M * CT * need / N + (new.f + 1) * SIG,
         old.seeds * (new.d * (8 * w / RATE + tw if short else timed(key, pack)) + (rings if short else len(FORMS[key])) * LABEL) + 2 * M * need / N * KEM + (new.f + 1) * VERIFY]
    n = [old.N * CT + (size * (new.d + 1) / M if short else packed(key, pack) * signers / M) + 2 * SIG + w, (need + false) * item + size + signers * (SIG + w),
         forms(key, new, pack) + 2 * SIGN + signers * VERIFY + (old.N + need + false) * KEM]
    return o, n


add = lambda *xs: [sum(c) for c in zip(*xs)]
show = lambda x: "%.0f; %.0f; %.2g" % (x[0] / 1e3, x[1] / 1e3, x[2])
F = {n: Family("all sets of %d among %d" % (f, n), n, f, f, f) for n, f in ((4, 1), (7, 2), (10, 3), (13, 4), (19, 6))}
F[25] = Family("all sets of 8 among 25, under the covering by nine", 25, 8, 8, 8)
both = Family("the same, under the covering by ten", 25, 8, 8, 8)
nine, ten = Family("the covering by nine", 25, 8, 9, 7), Family("the covering by ten", 25, 8, 10, 6)
crew = {n: Family("a crew of %d, all sets of 8" % n, n, 8, 8, a) for n, a in ((17, 0), (19, 2), (20, 3), (21, 4), (23, 6))}


def cases(key, y):
    pack, a = y.N - y.d - y.f, y.a
    return (("calm, width %d" % pack, y.setup(), move(key, y, y, pack)), ("%d silent from the start, width 1" % a, y.setup(a), move(key, y, y, out=a)),
            ("%d lie in turn, width 1" % a, y.setup(lies=True), move(key, y, y, out=a, false=a)), ("one maker for each set, calm", y.setup(direct=True), move(key, y, y, pack)))


if __name__ == "__main__":
    import _seed_forest as SF
    print("1. Controls")
    engine = lambda n: F[n].direct * 1e3 + 64 + 32 * (n - 1)
    x = [engine(n) / 1e3 for n in (10, 13, 19, 25)]
    check("one maker for each set sends %.1f, %.0f, %.0f and %.0f kB, printed 2.3, 13, 500 and 21,000" % tuple(x), [float("%.2g" % y) for y in x] == [2.3, 13, 500, 21000])
    check("the forms have 10,256, 7,184 and 7,200 bytes", ((1280 * 17 + 1536 * 16 + 1280 * 23 + 128 * 49) // 8, (1280 * 40 + 128 * 49) // 8, (1280 * 23 + 28160) // 8) == tuple(KEY[k][0] for k in KEY) == tuple(packed(k, 1) for k in KEY))
    check("whole bundles of 4 take %d bytes, a quarter of Frazil's forms, and those of 7 take %d, more than a seventh" % (packed("Frazil", 4), packed("Frazil", 7)), 4 * packed("Frazil", 4) == 10256 < 7 * packed("Frazil", 7))
    tree = SF.forest([SF.all_sets(10, 3)], 10, 3)
    calm, less = SF.loads(*tree, 10)[1].mean() * 32, sum(SF.loads(*tree, 10, out)[1].sum() / 7 * 32 for out in combinations(range(10), 3)) / comb(10, 3)
    check("on the forest among 10 a member is sent %.0f bytes of keys with three absent, as counted, and not the %.0f of a calm run" % (less, calm), abs(calm - fewer(len(tree[2]), 10, 7) - less) < 1e-6 < calm - less)
    check("a forest never sends under one key for each set, and it sends less than one maker from seven places on", all(y.mean * 1e3 >= y.sets * 32 / y.N - 50 and (y.mean < y.direct or y.N == 4) for y in [*F.values(), nine, ten]))
    SET = [("10", F[10]), ("13", F[13]), ("19", F[19]), ("25", F[25]), ("25, d = 9", nine), ("25, d = 10", ten)]
    told = lambda n: n * (EK + VK)
    print("\n2. A whole committee changes. Set-up | old place | new place with its set-up | a machine in both: both directions, and kB a block over 4,000 blocks with the description")
    for key in KEY:
        print(key)
        for name, y in SET:
            for case, su, (o, n) in cases(key, y):
                if key == "Frazil" or case.startswith("calm") or "lie" in case:
                    tot = add(su, o, n)
                    print("   %-10s %-34s %s | %s | %s | %.2f MB, %.2f" % (name, case, show(su), show(o), show(add(su, n)), (tot[0] + tot[1]) / 1e6, (tot[0] + tot[1] + told(y.N)) / 4e6))
    print("   the description: %s kB; the old keys: %s" % (", ".join("%.0f" % (told(n) / 1e3) for n in (10, 13, 19, 25)), ", ".join("%.0f" % (n * EK / 1e3) for n in (10, 13, 19, 25))))
    print("   keys that go again when a drop out in turn, and MB from the busiest sender:", ", ".join("%.2f, %.2g" % (y.again, y.worst / 1e3) for _, y in SET), "; one more run among 25, MB sent: %.1f" % (F[25].setup(hello=False)[0] / 1e6))
    print("   the set-up in both directions, against the engine's with its pair keys:", ", ".join("%.0f, %.0f" % (sum(F[n].setup()[:2]) / 1e3, 2 * (engine(n) + (n - 1) * (CT + TAG) + 64) / 1e3) for n in (10, 13, 19, 25)))
    su, (o, n) = cases("Frazil", F[25])[0][1:]
    print("   the coordinator among 25, MB: takes in %.0f, sends %.0f, keeps %.0f of parts" % (25 * add(su, o, n)[0] / 1e6, 25 * add(su, o, n)[1] / 1e6, 25 * F[25].mean / 1e3))
    calm_move = lambda: add(cases("Frazil", F[25])[0][1], *cases("Frazil", F[25])[0][2])[2]
    x, RATE = calm_move(), CO.AES / 10
    y, LABEL = calm_move(), 10 * LABEL
    print("   a calm move among 25 works %.0f core-seconds, %.0f with streams at a tenth of the rate, and %.0f if calls of F take ten times as long too" % (x, y, calm_move()))
    RATE, LABEL = CO.AES, LABEL / 10
    print("   signatures after which the bytes sent fall under those of packed Moulin on lines (177 kB, a move 170):", ", ".join("%d" % ceil((add(y.setup(), *move("Frazil", y, y, y.N - y.d - y.f))[0] / 1e3 - 170) / (177 - x)) for y, x in ((F[25], 22), (nine, 27), (ten, 32))))
    print("\n3. An absent place repairs and takes the key after a calm move: with one absent | with a absent | MB received at most, with a absent")
    for name, y in SET:
        n, size, w = y.N, 10256, 613
        got = lambda k: (n - 1) * (CT + SIG + ceil(log2(n - 1)) * H + TAG) + y.record(n - k) + (n - k) * (SIG + w) + size + y.stored * 1e3 + (n - k) * (n - k - 1) * 2 ** (k - 1) * H      # each member sends its digests
        work = lambda k: (y.d + 1) * y.roots(n - k) * (n - 2 - y.d) / (n - 2) + y.setup()[2] - y.roots(n) + forms("Frazil", y) + (n - k) * VERIFY      # it signs no entry, and signs under held
        sent = lambda k: (n - 1) * CT + 2 * SIG + (n - k) * (y.record(n - k) + CT + SIG + ceil(log2(n - 1)) * H)      # a request to each member, with record and hello
        print("   %-10s %s | %s | %.1f" % (name, show([sent(1), got(1), work(1)]), show([sent(y.a), got(y.a), work(y.a)]), (got(y.a) + (y.d + y.f + 1) * 2 * y.stored * 1e3) / 1e6))
    print("\n4. Stored, kB: keys of the forest, against all seeds; record, certificate and shift after a move at width 1 and after a calm move")
    for name, y in SET:
        print("   %-10s %.1f, %.1f; %.0f, %.0f" % (name, y.stored, y.whole, *((y.record(y.N) + k * (SIG + 613) + 10256) / 1e3 for k in (y.d + y.f + 1, y.N))))
    print("\n5. The short form, a variant whose item holds one element in each check ring: an old place among 25 beside eight silent sends %.0f kB in place of %.0f" % tuple(move("Frazil", F[25], F[25], out=8, short=s)[0][0] / 1e3 for s in (True, False)))
    print("   two more slots for the ring forms on the covering by ten: %.2g core-seconds" % (ten.seeds * 2816 * RING * 2))
    sys.exit(1 if bad else 0)
