#!/usr/bin/env python3
"""Work of the reduction of Theorem B for majority Moulin under the sealed layer, on indexed tables, and the counts of signatures
that the bounds on the code reach.

Run: python3 resets-moulin-majority-indexed.py
It serves Lemma W of proofs/resets-moulin-majority.md and ideas/test-hidden/moulin-majority.md. The prices of a message and the formula
for the circuit of a query are those of lean/MoulinMajority/Counted (Forgery.lean, ForgeryNumbers.lean), and the prices of
ML-DSA-65 are the stored ones of margins/tables.out. The toy plays rules 1 and 3 to 6 on labels, with copies beside one good party.
"""
import random
from math import log2
from pathlib import Path

CALC = Path(__file__).resolve().parent.parent
row = next(l for l in (CALC / "margins/tables.out").read_text().splitlines() if l.startswith("| ML-DSA-65, MLWE |")).split("|")
CORE, QUANTUM, GATES = float(row[4]), float(row[5]), float(row[7])
verdict = lambda b: "pass" if b else "WRONG"
control = lambda b: "DID NOT FAIL" if b else "fails, as it must"
up = lambda x: "%.1f" % (-(-x * 10 // 1) / 10)

# 1. Lean's price of one message without the layer: places 32 to 41 of ForgeryNumbers.lean, at B = 2^30 bits and the example prices.
B, SIGMA, GAMMA, ZETA = 2 ** 30, 2 ** 20, 2 ** 24, 2 ** 24
PLACES = {"ML-KEM": (17 * 2 ** 48, 21 * 2 ** 18, 31 * 2 ** 33, 21 * 2 ** 18, 13 * 2 ** 30, 2565, 21 * 2 ** 18, 13 * 2 ** 15),
          "lattice": (17 * 2 ** 49, 3 * 2 ** 20, 9 * 2 ** 34, 3 * 2 ** 20, 15 * 2 ** 31, 0, 3 * 2 ** 20, 11 * 2 ** 14)}


def message(name, g):
    a, s, k, c, p, z, b, h = PLACES[name]
    return a + s * SIGMA + k * (g // 2) + c * GAMMA + p * g + z * ZETA + b * B + h * g * (B // 1088 + 1)


def layer(g):
    """The rest of one step: hashes of the reply, 2^14 short calls with their tables, one stream of 2^28 bits drawn, sealed and written,
    255 hashes of tags set as whole streams, twice the upkeep for two moves, 255 counters, 32 draws of streams for dithers, and 2^11 classical calls of H on at most B bits through the solver below."""
    short = 2 ** 14 * (4 * g + 2 ** 13)
    return (2 * (4 * B + g * (B // 576 + 2)) + short + 4 * (2 ** 28 + g * (2 ** 28 // 1088 + 2)) + 255 * 2 ** 13
            + 255 * (4 * 2 ** 28 + g * (2 ** 28 // 1088 + 2)) + 2 * (2 * 11 * 2 ** 40 + 2 ** 37)
            + 32 * (2 ** 35 + 2 ** 32) + 2 ** 11 * (10421 + 8 * B + g * (3 + 2 * (B // 1088)) + 193381 + 300 * g))


print("1. One message without the layer, in steps: solver against ML-KEM; lattice solvers | the rest of a step under the layer")
for e, caps in ((13, (2 ** 54, 2 ** 54, 2 ** 47)), (18, (9 * 2 ** 54, 5 * 2 ** 54, 2 ** 51))):
    x = message("ML-KEM", 2 ** e), message("lattice", 2 ** e), layer(2 ** e)
    print("g = 2^%d: 2^%s; 2^%s | 2^%s | under 2^%s, 2^%s and 2^%s: %s" % (e, *(up(log2(v)) for v in x + caps), verdict(all(v <= c for v, c in zip(x, caps)))))


def work(m, move, step, rest, runs=2 ** 64, n=2 ** 40, key=2 ** 31):
    return 2 ** 97 + key * n + move * (3 * runs + 2 * 2 ** m) + step * 2 * 2 ** m + rest * 2 ** m


print("\n2. Own steps of a lattice solver at g = 2^13, 2^64 runs: steps; gates at 72 a step; plateau for one key and for 2^23 keys, in gates")
plateau = lambda w, price: log2(1.07) + (w - price) * 511 / 512
for name, t in (("without the layer, 2^72 messages (Lean)", 2 ** 126), ("with the layer, 2^72", work(72, 2 ** 54, 2 ** 54, 2 ** 47)),
                ("with the layer, 2^73", work(73, 2 ** 54, 2 ** 54, 2 ** 47)),
                ("with the layer, 2^73, runs bounded by 2^8 a message alone", work(73, 2 ** 54, 2 ** 54, 2 ** 47, runs=2 ** 81))):
    gates = log2(72 * t)
    table = 0.1 + gates - GATES  # the rule of Table 12 in margins/tables.py
    print("%s: 2^%s; 2^%s; 2^%s by the rule of Table 12, 2^%s and 2^%s with the power 511/512" % (name, up(log2(t)), up(gates), up(table), up(plateau(gates, GATES)), up(23 + plateau(gates, GATES))))
print("solver against ML-KEM with many keys, 2^72 and 2^73 messages: 2^%s, 2^%s steps" % tuple(up(log2(2 ** 31 * 2 ** 40 + (2 ** 54 + 2 ** 47) * 2 ** m)) for m in (72, 73)))
print("the same as resets-moulin-majority-work.py reads work (a step as one unit, g = 2^18): steps; the sum over 2^23 keys at %.1f, at %.1f, and there with 9 bits for look-ups" % (CORE, QUANTUM))
for m in (71, 73):
    t = log2(work(m, 5 * 2 ** 54, 9 * 2 ** 54, 2 ** 51, key=2 ** 35))
    print("2^%d messages: 2^%s; 2^%s, 2^%s, 2^%s" % (m, up(t), up(23 + plateau(t, CORE)), up(23 + plateau(t, QUANTUM)), up(23 + plateau(t + 9, QUANTUM))))

# 3. The circuit of a query of XOF (kind 3 of the lattice solvers), and the same with a test of the label and a pick between two keys.
G = 148000


def factor(a, more):
    worst = 0
    for n in range(3, 4000):
        l = 8 * n + 2
        for p in (1, 2, 9, 10):
            u = 5988 + 10 * l + (1127 + min(l, 25504) + 6 * a) * a + (2 if p > 9 else 1) * (G + G * ((l + 344) // 1088)) + (4352 + 1088 * a + G) * (p - 1)
            worst = max(worst, 1 + 2 * (u + more(l)) / (G * (n // 136 + p)))
    return worst


room = lambda m: 23 * 2 ** 39 + 11 * 2 ** 40 * (2 * 2 ** 64 + 2 * 2 ** m + 1) + 2 ** 37 * 2 ** m
print("\n3. A query of XOF: r_H without the layer at addresses of 116 bits: %s" % up(factor(116, lambda l: 0)))
for m in (72, 73):
    a = room(m).bit_length()
    r = factor(a, lambda l: 2 * min(l, 25504) + 1000)
    print("with the layer, 2^%d messages: tables of 2^%s bits, addresses of %d bits, r_H %s, %.2f bits beyond the 5.4 of the stock proof; 2^128 queries of one block take 2^%s gates"
          % (m, up(log2(room(m))), a, up(r), log2(r / 5.4), up(128 + log2(592662 * r))))
print("a function that is 2^129-wise independent, as a polynomial: 2^129 products a call, 2^257 for 2^128 calls")


# 4. The charges of Lemma W on a toy.
def play(seed, once=True, memo=True):
    """Three honest parties, of which party 0 is good. Rounds 3 to 7 are sealed, round 5 commits, and the replies to rounds 1 to 3 are free.
    Gives the counts, the most moves and replays charged to one step, the failed batches and the phases begun.
    Controls: with once false a base run gets a reply again, and with memo false no table keeps the states that were formed."""
    rng = random.Random(seed)
    procs, sent, had, charge, ended, known, began = [], {}, set(), {}, set(), set(), {}
    count, reached, again = dict(steps=0, runs=0, moves=0), {}, {}

    def move(key, step):
        if key not in had or not once:
            had.add(key)
            count["moves"] += 1
            charge[step] = charge.get(step, 0) + (step is not None)

    def send(i, v, step):
        sent.setdefault(v, {}).setdefault(i, step)
        return len(sent[v]) == 3

    for rid in range(6):
        procs += [dict(i=i, v=(rid,), live=True, phase=None) for i in range(3)]
    for _ in range(400):
        a = rng.choice(procs)
        count["steps"] += 1
        step, i, v, rid = count["steps"], a["i"], a["v"], a["v"][0]
        x = rng.random()
        if x < 0.15 and i:
            procs.append(dict(a))
        elif not a["live"]:
            continue
        elif x < 0.2 and 1 < len(v) < 5:  # End
            a["live"] = False
            if send(i, ("failed", rid), step) and rid not in ended:
                ended.add(rid)
                for j in range(3):
                    move(("end", rid, j), sent["failed", rid][j])
        elif len(v) < 8:  # the reply to round len(v)
            if len(v) >= 3 and len(sent.get(v, ())) < 3:
                a["live"] = rng.random() < 0.9  # the network waits, or the sum fails
                continue
            w = a["v"] = v + ((rng.random() < 0.1) * rng.randrange(1, 3) if len(v) <= 3 else 0,)
            reached.setdefault((i, w), step)
            if len(v) == 1 and ("start", rid, 0) not in had:
                count["runs"] += 3
                for j in range(3):
                    move(("start", rid, j), None), move(("reply", w[:1], 1, j), None)
            if len(v) == 7:  # rule 4: the last reply
                for j in range(3):
                    move(("reply", w, j), sent[v][j])
                continue
            if rid in ended:  # honest code: form the state at this node
                path = [w[:k] for k in range(2, len(w) + 1)]
                for u in path:
                    if (i, u) not in known or not memo:
                        again[reached[i, u]] = again.get(reached[i, u], 0) + 1
                known.update((i, u) for u in path)
            if len(w) >= 3 and send(i, w, step) and rid not in ended:
                for j in range(3):
                    move(("reply", w, j), sent[w][j])
        elif a["phase"] is None:  # a request: the good party takes each attempt once
            h = (rid, rng.randrange(2))
            if i or h not in began:
                began.setdefault(h, step) if i == 0 else None
                a["phase"] = [h, 1]
                send(i, ("phase", h), step)
        elif a["phase"][1] < 6 and len(sent["phase", a["phase"][0]]) == 3:
            h, r = a["phase"]
            for j in range(3):
                move(("begin", h, j), sent["phase", h][j])
            move(("next", h, r, i), step)
            a["phase"] = [h, r + 1]
    charge.pop(None, None)
    return count, max(charge.values(), default=0), max(again.values(), default=0), len(ended), sum(k[0] == "begin" for k in had) // 3


plays = [play(s) for s in range(2000)]
print("\n4. Toy, 2,000 plays of 400 steps: %d failed batches, %d phases begun" % (sum(p[3] for p in plays), sum(p[4] for p in plays)))
print("moves at most 2 runs + 2 steps, and at most two charged to a step:", verdict(all(c["moves"] <= 2 * c["runs"] + 2 * c["steps"] and m <= 2 for c, m, *_ in plays)),
      "| two are reached:", any(m == 2 for _, m, *_ in plays))
print("at most one replay charged to a step:", verdict(all(p[2] <= 1 for p in plays)), "| one is reached:", any(p[2] == 1 for p in plays))
print("control, replies given again: at most two moves a step:", control(all(play(s, once=False)[1] <= 2 for s in range(2000))))
print("control, no table of states: at most one replay a step:", control(all(play(s, memo=False)[2] <= 1 for s in range(2000))))

# 5. Signatures that the bounds on the code reach, at p = 0.58 and batches of 32.
sig = lambda batches: batches + log2(32 * 0.58)
print("\n5. 2^64 attempts: 2^%.1f signatures; 2^64 starts among 25 and among the 97 parties of a packed batch at 67 of 100: 2^%.1f, 2^%.1f"
      % (64 + log2(0.58), min(64 + log2(0.58), sig(64 - log2(25))), sig(64 - log2(97))))
least = {c: 25 - c - (17 - c - 1) for c in range(9)}  # honest parties with at least 16 - c honest ones above them
print("parties that can be the least honest signer at 17 of 25, with 0 to 8 corrupt: %s; a cap of 2^59 / 9 starts at each machine gives 2^%.1f batches, 2^%.1f signatures"
      % (sorted(set(least.values())), 59 - log2(9), sig(59 - log2(9))))
