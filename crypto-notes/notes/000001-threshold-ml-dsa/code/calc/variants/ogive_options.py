"""The options of proofs/ogive.md, section 5, as messages between parties that make the tests of its Table A.

Run: python3 ogive_options.py   (about four minutes)
Idealized: key generation, the set-up, key checks and kits are ideal steps, nonces are rounded normal draws, tests use floating point, and a slot carries a handle for its part.
In most plays values are linear forms over a small field, flags are coins, and a file ranks 64 values by a table of its maker's choice, in place of SteerC.
Plays marked "full size" run on ML-DSA-65 with nonces at two widths. There a file is read by SteerC, and a stock verifier judges a forgery.
In all plays the game logs which keys the view gives, and so which bodies and slots open. A play runs on one seed. It fails under all rules, and works with the rule of its row dropped,
but for the rows that print "no play found". With no pad no message changes, so the parties of ogive_toy.py run this option with its count changed.
"""
from math import log

import ogive_toy as pt
from _ogive_options_plays import *

failed = []


def check(name, holds):
    print(("ok    " if holds else "FAILS ") + name, flush=True)
    failed.extend([name] * (not holds))


class Bare(pt.Pool):
    def count(p, g, j, c):
        v = ml.times(c, p.x[g]) / 3 / pt.SIG
        dither = 16 * np.log2(1 + pt.gen(p.gk[g], "dither", j).random() * (2 ** (1 / 16) - 1))
        return int(np.floor((pt.LEVEL / 3 + (p.draw(g, j)[0] / pt.SIG) @ v + v @ v / 2) / pt.STEP + dither))


def no_pad(count):
    pt.G, pt.LOW, pt.STEP, pt.LEVEL, k = 128, 32, log(2) / 16, 1.259, ct.Key("toy")
    seen, valid = dict(listed=[], seen=0, hits=0), 0
    for S in ((0, 1, 2), (1, 3, 4)):
        ps = pt.three(k, S, "bare", 32, Bare)[1]
        valid += sum(ml.stock_verify(PS, k.pk, b"", b"m%d" % m, pt.sign(ps, b"m%d" % m, 9, 7, seen)[0]) for m in range(count // 2))
    check(f"no pad, 3 of 5: {valid} of {count} verify; {seen['hits']} of {seen['seen']} live places pass (model {exp(-pt.LEVEL):.3f})", valid == count and abs(seen["hits"] / seen["seen"] - exp(-pt.LEVEL)) < 0.09)


def honest(r, S, L, w, ring, count):
    """Lists draw on the attempts of all pools. The first list for a message names the first pool, and the next pool is named only after a list that ends with no signature. All parties restart halfway."""
    def play(n):
        c, out = Lead(n, generate(n, Signer, r, (), ring)), []
        for half in (0, 1):
            files = [c.ring.file() if r["file"] else None for _ in (0, 1)]
            pids = [c.pool(S, 4096, x) for x in files] + [c.pool(S, 4096, files[0], held=True) for _ in range(r["file"])]
            if r["packed"]:
                c.lasting(tuple(t[half] for t in r["teams"]))
            out += [c.sign(pids, b"m%d" % m, L, w, 64 if w else L // 2) for m in range(count // 2)]
            c.stock.clear()
            for p in c.p.values():
                p.restart()
        n.memo = out
        return all(out)
    return play


G, T3, T4, FIVE, FOUR = row("groups"), row("three", N=3), row("three", N=4), dict(N=5, teams=((1, 2), (3, 4, 5))), (1, 2, 3, 4)
K, K3, F = row("pairs", packed=True, slots=True, grid=1), row("pairs", packed=True), row("pairs", file=True)
nine, three, four = lambda *a, **k: lists(G, (4, 7), NINE, *a, **k), lambda *a, **k: lists(T3, (1,), (1, 2, 3), *a, **k), lambda *a, **k: lists(K, (3,), FOUR, *a, **k)
out3, six = lists(T4, (4,), (1, 2, 3), "beyond"), forge(T4, (4,), (1, 2, 3, 9, 10, 11), (9, 10, 11))
two, trio = (ct.importlib.import_module("_table").row("STOCK_65", x, x) for x in (2, 3))
big_nine, big_three, big_file = dict(V=trio.V, hid=trio.hidden, M=trio.M), dict(V=129600000, hid=20000, M=2.02), row("pairs", file=True, V=two.V, hid=two.hidden, M=two.M)
whole = lambda early, count: lists(row("three", N=3, **big_three), (1,), (1, 2, 3), forged, early, count, ring=Values)
TABLE = [("row in the list", "a row whose universe is S: the key", [small_universe]),
         ("own hash of the file", "the digest of the file as told, full size: one nonce shows flags on two challenges", [two_files("digest", big_file)]),
         ("file in pid", "no digest in pid, two pairs, full size: the same", [two_files("bytes", big_file)]),
         ("file in pid", "no digest in pid, three pairs, full size: the same", [two_files("bytes", row("three", N=3, file=True, **big_three), (3,), (1, 2, 3))]),
         ("the pool keeps its file", "one file for a key, which a later Toss replaces, full size: the same", [two_files("later", big_file)]),
         ("file at Toss", "a file after the coin, two pairs, full size: a chosen challenge", [late_file(big_file)]),
         ("file at Toss", "a file after the coin, joint test, full size: the same", [late_file(row("joint", N=3, file=True, **big_three))]),
         ("file at Toss", "a table after the second toss: a stand-in for the known counts leans", [after_toss]),
         ("file of the own pool", "the table of the named pool: the same", [named_pool]),
         ("teams part 1 to N", "teams that share a party: no piece is hidden", [overlap]),
         ("count of teams", "two teams at f = 2: no piece is hidden", [no_piece]),
         ("T above f", "T = 2 at f = 2, full size: a forgery", [forge(row("groups", T=2, **big_nine), (4, 7), NINE, (4, 7), Values)]),
         ("S among 1 to N", "spare numbers in S approve, full size: a forgery", [forge(row("groups", **big_nine), (4, 7), NINE + (10, 11, 12, 13, 14), (10, 11, 12, 13, 14), Values)]),
         ("parties of each team", "two of each team at f = 2: flags on two challenges", [lists(G, (4, 5), (1, 2, 4, 5, 7, 8), "twice")]),
         ("all halves", "two halves of three: the coin, with an honest party unasked", [unasked((4, 7), (1, 2, 4, 5, 6, 7, 8, 9), (1, 2, 4, 5, 7))]),
         ("all across", "across from one party of each group: the same", [unasked((4, 7), (1, 2, 3, 4, 7), (1, 2, 3, 4, 7))]),
         ("all start", "start from one party of each group: a chosen challenge", [chosen(G, (4, 7), NINE, 1, (1, 2, 3, 4, 7))]),
         ("d in go", "go on the place only: flags on two challenges", [nine("twice")]),
         ("place in go", "go on d only: the same", [nine("twice")]),
         ("all keys in a lock", "a lock under one key: the same", [nine("twice")]),
         ("all keys in show", "show on one key of each group: the same", [nine("twice", True)]),
         ("all groups in show", "show on the keys of one group: the same", [nine("twice", True)]),
         ("three parties", "a fourth party in S, who is never asked, approves beside the cheater, full size: a forgery", [forge(row("three", N=4, T=2, **big_three), (3,), FOUR, (3, 4), Values, 4)]),
         ("both own pieces", "(L4) on the led group only: a chosen challenge", [chosen(T3, (3,), (1, 2, 3), 2)]),
         ("keys from the stream of the pair", "keys that all three can form: the key", [three("falls")]),
         ("d in a key", "no d in a key: the key", [three("falls")]),
         ("place in a key", "no place in a key: the key", [three("falls")]),
         ("bit in a key", "no bit in a key: the key", [three("falls")]),
         ("sender in a key", "no sender in a key: flags on two challenges", [three("twice", True, 40)]),
         ("d in a start", "no d in a start: the same", [two_coins(T3, (1,), (1, 2, 3))]),
         ("both starts", "one start: the same", [two_coins(T3, (1,), (1, 2, 3))]),
         ("both keys in a chain", "one key in a chain: the key", [three("falls", count=40)]),
         *[(rule, text + ", full size: a forgery from two responses on one nonce", [whole(False, 40)]) for rule, text in (
             ("keys from the stream of the pair", "keys that all three can form"), ("d in a key", "no d in a key"), ("place in a key", "no place in a key"), ("bit in a key", "no bit in a key"),
             ("both keys in a chain", "one key in a chain"))],
         ("both keys in show", "one key in show: flags on two challenges", [three("twice", True, 40)]),
         *[(rule, text + ", early calls, full size: a forgery from two responses on one nonce", [whole(True, 100)]) for rule, text in (
             ("sender in a key", "no sender in a key"), ("both keys in show", "one key in show"))],
         ("the product of both flags", "the flag of the led group only: half of a rejected response", [lists(T3, (2,), (1, 2, 3), "rejected")]),
         ("both streams in the fill", "fill from one group: the number of passes", [counted]),
         ("the common mask", "no common mask: sums on nonces and key beyond the response", [out3]),
         ("d in the mask", "no d in the mask: the same", [out3]),
         ("one of each team", "the cheater and its team mate open the mask: the key", [one_team]),
         ("all sets in a class", "a class over one set: the key", [lists(K, (4,), FOUR, "falls")]),
         ("pool in a class", "no pool in a class: the key", [four("falls", pools=2, count=40)]),
         ("index in a class", "no index in a class: the key", [four("falls")]),
         ("class of the own pool", "points on the class of the named pool: the key", [four("falls", pools=2, size=1, count=90, turn=0)]),
         ("group in a class", "no group in a class: the difference of two classes", [classes]),
         ("covers on a point", "no covers, with slots: the key", [four("falls")]),
         ("covers on a point", "no covers, in three rounds: sums on nonces and key beyond the response", [lists(K3, (3,), FOUR, "beyond", True)]),
         ("covers from all three", "a cover from the partner only: the key", [four("falls")]),
         ("d in a lock seed", "no d in a lock seed: the key", [four("falls", count=30)]),
         ("place in a lock seed", "no place in a lock seed: the key", [four("falls")]),
         ("order of ends in a lock seed", "one lock seed for both ends: the key", [four("falls")])]
IDLE = [("size of teams", "the size of a team", [lists(row("groups", teams=((1, 2, 3), (4, 5), (6, 7, 8, 9))), (4, 5), (1, 2, 4, 5, 6, 7), "twice")]),
        ("T up to the size of S", "the upper bound on T", [forge(row("groups", N=10, T=10, teams=((1, 2, 3, 10), (4, 5, 6), (7, 8, 9))), (4, 7), NINE, (4, 7))]),
        ("three among 1 to N", "the range of S among three pairs", [spare((1, 4, 9)), spare((0, 1, 4)), six]),
        ("all mate", "mate from all of a group", [two_coins(G, (4, 7), NINE), nine("twice", True)] + [walk(G, (4, 7), NINE)] * 8),
        ("place in the mask", "the place in the common mask", [out3] + [walk(T4, (4,), (1, 2, 3))] * 8),
        ("draw in a class", "the draw in a class", [four("beyond")] + [walk(K, (3,), FOUR)] * 8),
        ("range of numbers", "the range of numbers", [four("beyond", numbers=lambda l, true: {g: [e + 5000 * (l not in g) for e in v] for g, v in true.items()}), carried(5000)]),
        ("own numbers", "the test of the own numbers", [four("beyond", numbers=lambda l, true: {g: [e + 1 for e in v] for g, v in true.items()})]),
        ("numbers in ct", "the numbers in ct", [four("beyond", numbers=lambda l, true: {g: [e + (l not in g) for e in v] for g, v in true.items()})] + [walk(K, (3,), FOUR)] * 8)]
SMALL = [(G, NINE, 0), (row("groups", N=10, teams=((1, 2, 3, 10), (4, 5, 6), (7, 8, 9)), grid=1), NINE, 0), (T3, (1, 2, 3), 3), (row("three", N=5, file=True), (1, 3, 4), 3),
         (K, FOUR, 3), (K3, FOUR, 0), (row("pairs", packed=True, **FIVE), (1, 2, 3, 5), 0), (F, FOUR, 0), (row("pairs", file=True, slots=True), FOUR, 3)]
WALKS = [(G, (4, 7), NINE), (G, (4, 5), NINE), (G, (1, 9), NINE), (SMALL[1][0], (10, 4), NINE), (T3, (1,), (1, 2, 3)), (T3, (2,), (1, 2, 3)), (T3, (3,), (1, 2, 3)), (T4, (4,), (1, 2, 3)),
         (SMALL[3][0], (3,), (1, 3, 4)), (K, (3,), FOUR), (K, (2,), FOUR), (K3, (4,), FOUR), (row("pairs", packed=True, slots=True, **FIVE), (5,), FOUR), (F, (3,), FOUR), (SMALL[8][0], (1,), FOUR)]

if __name__ == "__main__":
    no_pad(60)
    st.FILTER[65] = 2048
    for name, r, S, L, w, count in (("nine parties in three groups", row("groups", **big_nine), NINE, 16, 0, 12),
                                    ("two pairs with SteerC, on files that centre nothing", big_file, FOUR, 8, 0, 12),
                                    ("three pairs, N = 5", row("three", N=5, **big_three), (1, 3, 4), 16, 6, 20),
                                    ("three pairs on a grid, N = 4", row("three", N=4, V=133300000, hid=20000, M=1.92, grid=32), (1, 2, 4), 16, 6, 20),
                                    ("packed, two pairs in three rounds, N = 5", row("pairs", packed=True, V=two.V, hid=two.hidden, M=two.M, p1=61627, p2=19, **FIVE), (1, 2, 3, 5), 8, 0, 20),
                                    ("packed, two pairs with slots on a grid", row("pairs", packed=True, slots=True, grid=22, V=two.V, hid=21109, M=two.M, p1=61627, p2=19), FOUR, 7, 3, 20)):
        n = Game(7)
        check(f"{name}: {sum(map(bool, honest(r, S, L, w, Values, count)(n) and n.signed))} of {count} verify", n.signed == [True] * count)
    controls(check, TABLE, IDLE, [honest(r, S, 8, w, Forms, 6) for r, S, w in SMALL], Game)
    none, some = carried(5000)(n := Game(1, ["range of numbers"])), carried(5000)(Game(1, ["range of numbers", "draw in a class", "covers on a point"]))
    check(f"idle plays can win: {n.memo} slots of party 4 open and fix {none} sums, and {some} with no draw and no covers; a pool on (1, 2, 4); a forgery with range and size dropped",
          n.memo > 0 and some > 0 and spare((1, 2, 4))(Game(0)) and six(Game(2, ["three among 1 to N", "three parties"])))
    runs = [(walk(*x)(n := Game(seed)), n.memo) for x in WALKS for seed in range(8)]
    check(f"{len(runs)} walks on {len(WALKS)} settings, {sum(x[1] for x in runs)} lists with a joint pass: {sum(x[0] for x in runs)} break a claim", not any(x[0] for x in runs))
    for rule, x in (("place in go", WALKS[0]), ("all start", WALKS[0]), ("both starts", WALKS[4]), ("both own pieces", WALKS[6]), ("the common mask", WALKS[7]), ("place in a lock seed", WALKS[9]), ("the pool keeps its file", WALKS[13])):
        check(f"walks with the rule dropped ({rule}): {(broken := sum(walk(*x)(Game(seed, [rule])) for seed in range(8)))} of 8 break a claim", broken > 0)
    raise SystemExit(bool(failed))
