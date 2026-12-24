#!/usr/bin/env python3
"""Work of the Lean solvers for Graupel under adaptive corruption, as their definitions evaluate.

Run: python3 adaptive-graupel-work.py
It serves proofs/adaptive-graupel.md (on the Lean model), proofs/adaptive-quantum-graupel.md (section 10) and lean/GUIDE-graupel.md.
A step is one test on an entry of a list, on a link of the chain of solved pads, or on an entry in use of a table that a search ranges over.
A map that is written by update, and the table of a private oracle, are read in one step. The last section walks these as chains too.
The counts are read from the definitions in lean/Graupel/Adaptive, which each section names. They are the work at one strategy of
the adversary that keeps the caps, so they show a count of calls or moves at which the work has passed a price, and no earlier count
is excluded. Toys run these definitions at small sizes, on numbers in place of pads and digests, and must meet the formulas.
The prices of ML-DSA-65 are the stored ones of margins/tables.out, with a step or a byte read as one unit.
"""
import re
from math import log2
from pathlib import Path

CALC = Path(__file__).resolve().parent.parent
row = next(l for l in (CALC / "margins/tables.out").read_text().splitlines() if l.startswith("| ML-DSA-65, MLWE |")).split("|")
CLASSICAL, QUANTUM = float(row[4]), float(row[5])  # the columns Core and Core, quantum
TABLE, SHARE = map(int, re.search(r"table bytes (\d+) \| share bytes (\d+)", (CALC / "graupel/spec_numbers.out").read_text()).groups())
BLOCK = 137 * 2 * SHARE + 98 * 8  # BlockHash of specs/graupel.md, section 12.1: 137 ciphertexts of two ring elements, and 98 bounds
T = 128                           # signers; T - 1 of them fall
BLOCKS, TRIES, MOVES = 2 ** 64, 2 ** 60, 2 ** 64  # the caps of Adaptive/Game.lean, with blocks summed over the parties, and the moves
PER_BLOCK, PER_BATCH, STEPS = 7, 8, 7             # attempts in a block, blocks in a batch, steps of a party for a batch and its session
PADS = 6 * 256 + 1 + 64 * 256 + 5 * 256           # the values of one Pads: w, v, the lock and z
verdict = lambda b: "pass" if b else "WRONG"


# The chain of solved pads. Store.sync (Whole/Statement/Imitate.lean) puts one more closure around Store.edge for each input in use at
# each fall, and Store.pad reads the chain from its newest link. A link forms the name of its input in each of its two tests.
def links(t, attempts, alike):
    """Each signer sends on a lock and a response of its own, and on a value of its own unless the builds are alike; w is shared."""
    return (t - 1) * attempts * (1 + 2 * t + (1 if alike else t))


def replays(t, attempts, alike):
    """The links that the falls walk: history reads the pad of the fallen party with each other signer on each of its four inputs."""
    size, total = links(t, 1, alike) // (t - 1), 0
    inputs = size * attempts
    for i in range(1, t):
        places = [0, 1, 2 + 2 * i, 3 + 2 * i] if alike else [0, 1 + 3 * i, 2 + 3 * i, 3 + 3 * i]  # among the inputs of one attempt
        own = sum(attempts * (inputs - p) - size * attempts * (attempts - 1) // 2 for p in places)
        total += (t - 1) * own + 4 * attempts * inputs * i * (i - 1) // 2
    return total


def toy_chain(t, attempts, alike, indexed):
    """All t signers sign, t - 1 fall, and the PRF is called at a name that no input has. Gives links walked and names formed by this
    call, and the links that the replays walk."""
    count = {"link": 0, "name": 0}
    tries = [(j, a) for a in range(attempts) for j in range(t)]
    the_input = lambda j, a, kind: (kind, a) if kind == "w" or (kind == "value" and alike) else (kind, a, j)
    out, table = {}, {}

    def name(x):
        count["name"] += 1
        return ("digest",) + x

    def sync(x, i, honest, older):
        def edge(z):
            count["link"] += 1
            if z[0] == name(x) and z[1] == i and z[2] in honest and i < z[2]:
                return (x, i, z[2])
            if z[0] == name(x) and z[2] == i and z[1] in honest and z[1] < i:
                return (x, i, z[1])
            return older(z)
        return edge

    edge = lambda z: None
    for i in range(1, t):  # falling in Whole/Statement/Front.lean
        for j, a in tries:
            for kind in ("w", "value", "response", "lock"):
                x = the_input(j, a, kind)
                if i not in out.setdefault(x, set()):
                    honest = set(range(t)) - out[x] - {i}
                    edge = sync(x, i, honest, edge)
                    table.update({(("digest",) + x, min(i, k), max(i, k)): (x, i, k) for k in honest})
                    out[x].add(i)
        for z in ((("digest",) + the_input(i, a, kind), min(i, k), max(i, k)) for a in range(attempts)
                  for kind in ("w", "value", "response", "lock") for k in range(t) if k != i):
            count["link"] += indexed
            assert indexed or edge(z) == table[z]
    replayed = count["link"]
    count.update(link=int(indexed), name=0)
    return (table.get if indexed else edge)((("digest", "none"), 0, 1)), count["link"], count["name"], replayed


print("== The toy of the chain")
sizes = [(t, a, alike) for t in (3, 4, 5) for a in (1, 2, 3) for alike in (False, True)]
meets = lambda indexed: all(toy_chain(*s, indexed) == (None, links(*s), 2 * links(*s), replays(*s)) for s in sizes)
print("a call walks each link and forms two names at it, and the replays walk their count, at 18 sizes:", verdict(meets(False)))
print("control, pads in an indexed table:", "DID NOT FAIL" if meets(True) else "fails, as it must")

batches = BLOCKS // (PER_BATCH * T)
attempts = batches * PER_BATCH * PER_BLOCK
assert attempts <= TRIES and STEPS * T * batches <= MOVES
print("\n== One call at the caps, among %d signers: 2^%.1f attempts, 2^%.1f moves" % (T, log2(attempts), log2(STEPS * T * batches)))
print("prices: 2^%.1f classical, 2^%.1f quantum; table %.1f MB, block %.1f MB" % (CLASSICAL, QUANTUM, TABLE / 1e6, BLOCK / 1e6))
print("builds | links | at 2^84; 2^128 calls | calls pass the prices from | replays | hashed | bytes a call | at 2^64; 2^84 calls"
      " | calls pass the prices from | bytes of the replays | calls and replays pass the classical price from")
for alike in (False, True):
    n, again = log2(links(T, attempts, alike)), log2(replays(T, attempts, alike))
    # Setting.handle, Setting.tid and Fixed.rid (Whole/Statement/Requests.lean): a name hashes the table and the blocks of its batch.
    # After influenced keys the handle is kept (Keys/Statement/Layers.lean), so the blocks are left.
    for what, size in (("table and 8 blocks", TABLE + PER_BATCH * BLOCK), ("8 blocks", PER_BATCH * BLOCK)):
        b, c = n + log2(2 * size), again + log2(2 * size)
        print("%s | 2^%.1f | 2^%.1f; 2^%.1f | 2^%.1f; 2^%.1f | 2^%.1f | %s | 2^%.1f | 2^%.1f; 2^%.1f | 2^%.1f; 2^%.1f | 2^%.1f | 2^%.1f" % (
            "alike" if alike else "different", n, n + 84, n + 128, CLASSICAL - n, QUANTUM - n, again, what, b, b + 64, b + 84,
            CLASSICAL - b, QUANTUM - b, c, log2(2 ** CLASSICAL - 2 ** c) - b))
handles = BLOCKS * PER_BLOCK + BLOCKS // PER_BATCH
print("a call of the coin's oracle, 2 searches over the commitments for each signer (Waits, behind): 2^%.1f tests" % log2(2 * T * handles))
print("a call of a commitment oracle, one search over the openers (place): 2^%.1f tests, which passes the classical price from 2^%.1f calls"
      % (log2(handles), CLASSICAL - log2(handles)))
print("values of pads drawn at the falls, %d sets of %d for each link: 2^%.1f" % (T, PADS, log2(links(T, attempts, False) * T * PADS)))


# The walk of the lists in the form for calls in superposition (Quantum/Statement/Imitate.lean). After each request reveal or bare,
# toss runs on each list. Its test Ripe searches the lists, and then the commitments once for each signer (Waits).
# A fall sends bare for each earlier step of its party.
def walks(lists, moves, signers, held):
    """Tests on lists and tests on commitments, where a batch holds 'held' commitments once all its steps are made."""
    on_lists = sum(r * (r + 1) // 2 for r in range(1, lists + 1)) + moves * lists * (lists + 1) // 2
    return on_lists, moves * lists * signers * held * lists


def toy_walk(lists, steps, signers, held, swapped):
    """One party makes 'steps' steps for each of its lists and then falls. The control tests first whether a list has its coin."""
    count = {"list": 0, "commitment": 0}
    listed, stage, tossed = [], {}, set()

    def ripe(y, tally):
        for z in listed:
            count["list"] += 1
            if z == y:
                break
        for k in range(signers):
            for h in stage:
                count["commitment"] += tally
                if stage[h] == ("sealed", y, k):
                    return False
        return True

    def after(tally):
        for y in listed:
            if swapped and y in tossed:
                continue
            if ripe(y, tally) and y not in tossed:
                tossed.add(y)

    for y in range(lists):
        stage[y, 0] = ("opened", y, 0)
        listed.insert(0, y)
        after(0)
        stage.update({(y, n): ("opened", y, n) for n in range(1, held)})
    for _ in range(steps * lists):
        after(1)
    return count["list"], count["commitment"]


print("\n== The toy of the walk")
sizes = [(l, s, 3, h) for l in (2, 5, 9) for s, h in ((2, 1), (3, 4))]
meets = lambda swapped: all(toy_walk(*s, swapped) == walks(s[0], s[0] * s[1], s[2], s[3]) for s in sizes)
print("tests on lists after each request, and on commitments at the fall, at 6 sizes:", verdict(meets(False)))
print("control, lists with a coin are skipped:", "DID NOT FAIL" if meets(True) else "fails, as it must")


def cubic(moves, blocks, counted):
    """log2 of the tests at this many moves, on batches of this many blocks (0: the coin's two steps alone)."""
    lists = min(moves / (3 if blocks else 2), BLOCKS / max(blocks, 1))
    on_lists = lists ** 3 / 6 + moves * lists ** 2 / 2
    return log2(on_lists + (moves * lists * T * (1 + PER_BLOCK * blocks) * lists if counted else 0))


def passes(blocks, counted):
    lo, hi = 1.0, 64.0
    while hi - lo > 1e-6:
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if cubic(2 ** mid, blocks, counted) >= QUANTUM else (mid, hi)
    return hi


print("\n== The walk at 2^64 moves, with no call of an oracle, and the moves from which it passes the quantum price")
print("lists alone, a search over commitments as no step: 2^%.1f tests, from 2^%.1f moves; each test hashes the table twice: 2^%.1f bytes"
      % (cubic(MOVES, 0, False), passes(0, False), cubic(MOVES, 0, False) + log2(2 * TABLE)))
print("with the searches over commitments, coins alone: 2^%.1f tests, from 2^%.1f moves" % (cubic(MOVES, 0, True), passes(0, True)))
most, soonest = max(range(1, PER_BATCH + 1), key=lambda b: cubic(MOVES, b, True)), min(range(1, PER_BATCH + 1), key=lambda b: passes(b, True))
print("with these searches, batches that fix w: 2^%.1f tests on %d blocks a batch, from 2^%.1f moves on %d"
      % (cubic(MOVES, most, True), most, passes(soonest, True), soonest))


# Maps as chains. update puts one more closure around a map: keeps (lean/Common/Oracle.lean) at each new call of a private oracle, and
# Commit.State.stage (lean/Graupel/Statement/Reductions/Commitments.lean) for each commitment.
def toy_update(n, stored):
    """n writes at new points, each after a read there, and then a search that reads each point. Gives the links walked by both."""
    count = [0]

    def update(older, z):
        def read(y):
            count[0] += 1
            return z if y == z else None if stored else older(y)
        return read

    table = lambda y: None
    for z in range(n):
        table(z)
        table = update(table, z)
    fresh, count[0] = count[0], 0
    for z in range(n):
        table(z)
    return fresh, count[0]


print("\n== If maps written by update are walked too")
meets = lambda stored: all(toy_update(n, stored) == (n * (n - 1) // 2, n * (n + 1) // 2) for n in (3, 8, 20))
print("toy: n new calls walk n (n - 1) / 2 links, and a search over n points n (n + 1) / 2:", verdict(meets(False)))
print("control, one link for each read:", "DID NOT FAIL" if meets(True) else "fails, as it must")
print("new calls of the PRF under keys that were not shown pass the classical price from 2^%.1f calls, with no move" % ((CLASSICAL + 1) / 2))
print("the tests of openers at the step steer, one search Waits for each signer, at the caps and with no call: 2^%.1f"
      % log2(T * attempts * T * handles ** 2 / 2))
per = 1 + PER_BLOCK * PER_BATCH  # at M moves: M requests, M / 3 lists, T searches for each, and per M / 3 commitments
print("the walk of the lists passes the quantum price from 2^%.1f moves" % ((QUANTUM - log2(T * per ** 2 / 54)) / 4))

