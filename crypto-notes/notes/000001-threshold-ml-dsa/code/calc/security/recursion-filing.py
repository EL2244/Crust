#!/usr/bin/env python3
"""What a circuit with no addressed memory pays to read a proof's first array from a log of hash calls.

Run: python3 recursion-filing.py
It serves Table G1 of security/recursion-inner-game.md, and the price of filing a call that recursion-salt.py takes.
The extractor descends from the root by pointers (proofs/aggregate.md, Appendix A), in one phase for each height and
one for the rows. A phase has B sorted targets, and the log may repeat a call at will.
 1. Once: give each call a class, and a print of its place and digest under a drawn linear map. Sort runs of the log
    by class and print with Batcher's network, which holds the sorted shorter runs too.
 2. In a phase, run by run: merge the targets in, mark a call that follows a live target with its key, switch this
    target off, and send the marks back through both networks. So at most B calls of the whole log are marked.
 3. Pad the log to 2^85 calls or more, lay it in G rows, turn each row by a drawn shift, and keep up to three or four
    marked calls of each column. Gather these in a buffer of B places by sorting, which also gives the next targets.
The map and the shifts are wired in: some choice does as well as the mean. The count is the price of this one circuit.
It takes gates of two inputs, as in the price of a call, wires and the unfolding of the circuit's text as free, and the
ideal case of Appendix A, in which a pointer has one preimage. The toy runs the sort, the merge, the marks and the
columns on records with exact keys, and only the exchange is run on gates.
"""
import random
import sys
from itertools import product
from math import comb, log2

from _filing import G, KEEP, exchange, merge, merges, outer, price, sort, sorts

good = True


def check(text, holds, must=True):
    global good
    good &= holds == must
    print(f"{text}: {'holds' if holds else 'fails'}" + ("" if must and holds else ", as it must" if holds == must else ", WRONG"), flush=True)


def toy(rng, live=True, shifts=True):
    """Reads a tree of depth 4 with rows of two calls from a log of 4,096 calls. Gives whether a dictionary reads the same."""
    made, rows, wide, run, bad = {}, 16, 256, 32, False
    call = lambda *x: made.setdefault(x, rng.getrandbits(64))
    leaves = [(rng.randrange(3), rng.randrange(3)) for _ in range(16)]          # few values, so that subtrees repeat
    level = [call("last", call("first", a), b) for a, b in leaves]
    while len(level) > 2:
        level = [call("node", x, y) for x, y in zip(level[::2], level[1::2])]
    used, again = [x for x in made if rng.random() < 0.95], rng.choice((0, 0.3))   # some calls are missing, and some logs repeat
    log = [rng.choice(used) if rng.random() < again else ("node", rng.getrandbits(64), i) for i in range(rows * wide)]
    for i, x in enumerate(used):                                                # the calls of the tree crowd two columns
        log[wide * (i // 2) + i % 2] = x
    turn, inner = [rng.randrange(wide) * shifts for _ in range(rows)], []
    order = sort(list(range(run)), inner)
    known, got, want = {(x[0], call(*x)): x for x in log}, level, level
    for kind in ("node",) * 3 + ("last", "first"):
        targets = sorted(("void", i) if t is None else (kind, t) for i, t in enumerate(got))
        net, on, marks = [], [True] * len(targets), []
        both = merge(list(range(len(targets))), [len(targets) + x for x in order], net)
        net = [(len(targets) + x, len(targets) + y) for x, y in inner] + net
        for at in range(0, len(log), run):
            wires, bits = [(t, 0, f) for t, f in zip(targets, on)] + [((x[0], call(*x)), 1, False) for x in log[at:at + run]], []
            for x, y in net:
                bits.append(wires[x][:2] > wires[y][:2])
                if bits[-1]:
                    wires[x], wires[y] = wires[y], wires[x]
            hit = [False] * len(wires)
            for x, y in zip(both, both[1:]):
                if wires[x][0] == wires[y][0] and wires[x][2] and wires[y][1]:
                    hit[x] = hit[y] = True
            for (x, y), c in zip(net[::-1], bits[::-1]):
                if c:
                    hit[x], hit[y] = hit[y], hit[x]
            on = [f and not (h and live) for f, h in zip(on, hit)]
            marks += hit[len(targets):]
        columns = [[log[i] for r in range(rows) for i in [wide * r + (c + turn[r]) % wide] if marks[i]][:KEEP] for c in range(wide)]
        buffer = [x for c in columns for x in c][:len(targets)]
        step = lambda found, ts: [y for t in ts for y in ((found[kind, t][1:] if (kind, t) in found else (None,) * 2)[:1 + (kind == "node")])]
        got, want = step({(x[0], call(*x)): x for x in buffer}, got), step(known, want)
        bad |= got != want
    return not bad


check("the exchange orders all pairs of records of 3 + 1 bits, at the price used",
      all((lambda x, y, c, g: x[2::-1] <= y[2::-1] and sorted((x, y)) == sorted((list(a), list(b))) and g == price(3, 1))(*exchange(a, b, 3))
          for a in product((0, 1), repeat=4) for b in product((0, 1), repeat=4)))
sizes = [(m, n, []) for m in (1, 4, 16) for n in (16, 64)], [(b, []) for b in range(1, 9)]
check("the networks have the counted sizes", all(merge(list(range(m)), list(range(m, m + n)), t) and len(t) == merges(m, n) for m, n, t in sizes[0])
      and all(sort(list(range(2**b)), t) and len(t) == sorts(b) * 2**b - 1 for b, t in sizes[1]))
trials = lambda **k: sum(toy(random.Random(s), **k) for s in range(40))
for text, k, must in (("the toy reads what a dictionary reads", {}, True), ("control, found targets stay live", dict(live=False), False),
                      ("control, no shifts", dict(shifts=False), False)):
    n = trials(**k)
    check(f"{text} ({n} of 40 logs)", n == 40, must)

# The small sets, whose first trees are the deepest: mu, cut, and fold and rate of level 0; bits of a digest, of a round and of a print; calls kept
FORMS = (("module digest (specs/aggregate-proof-system.md, section 10)", 256, 142, 176, 3,
          [(20, c, 6, 11) for c in (360448, 262144, 98304)] + [(22, c, 6, 9) for c in (1441792, 1048576, 393216)]),
         ("ring digest (specs/two-layer-variants.md, section 1)", 256, 142, 176, 3,
          [(20, c, 6, 11) for c in (393216, 294912, 131072)] + [(22, c, 6, 9) for c in (1572864, 1179648, 589824)]),
         ("near category 3 (section 2 there)", 384, 206, 240, 4, [(20, c, 6, 12) for c in (393216, 294912)]),
         ("unregistered keys (specs/unregistered-keys.md, section 6)", 256, 142, 176, 3,
          [(20, c, 6, 11) for c in (376832, 294912, 212992)] + [(22, c, 6, 9) for c in (1245184, 851968)]))
print("gates for each logged call of the outer hash; the chances of a false match and, at Q = 2^85, of a full column")
crowd = lambda depth, keep: log2((depth + 1) * comb(2**depth, keep + 1) * G**keep) - 85 * keep
for name, digest, kappa, k, keep, systems in FORMS:
    depth = max(mu - fold + rate for mu, _, fold, rate in systems)
    small = max(depth + 1 - k + kappa, crowd(depth, keep) - 85 + kappa) < -6
    check(f"  {name}: 2^{max(log2(outer(*s, digest, k, keep)) for s in systems):.2f}; 2^{depth + 1 - k + kappa} and 2^{crowd(depth, keep) - 85 + kappa:.0f} times Q kappa, under 2^-6", small)
check("control, three kept calls near category 3", crowd(26, 3) - 85 + 206 < -6, False)
print("one sort of a whole log of 2^85 or 2^126 calls, with rows of 64 words:", " or ".join(f"2^{log2(sorts(b) * price(178, 4096)):.1f}" for b in (85, 126)))
print(f"drawn text, at Q up to 2^200: 2^{log2(240 * (5 + 26 + 384 - 240) + 200 * G):.1f} bits")
print("all checks hold" if good else "a check FAILED")
sys.exit(0 if good else 1)
