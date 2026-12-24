"""A toy of Tables A, C and D in proofs/seed-engine-packed.md, on packed wires of bits. Parties take messages only.

Run:  python3 engine_slots_wires.py

Points lie in GF(32) and the check in GF(2^20). Seven parties with two cheaters have two slots, and nine have three slots with anchors of two. Pair keys are given. The set-up of keys for covers,
the dealing on pair keys, merged values, echoes, lists, the test of form, both ways to send, levels, tags, the hand-off and step 8 by points run as messages. A drawn source sums one dealing of each preparer.
The top is a stand-in of three gates. There is no low part, no link, no tie and no signature. A block of a shared wire stands for its top, and opens on a single wire after a later batch.
Each play fails under all rules, and works with the rules of its row dropped. Where a row drops the test that keys for covers are held, a party leaves out the covers that it lacks.
A guess names other values of the hidden factors. It is ruled out if no values of the hidden masks, covers and pads give the messages that were sent.
"""
import sys

from _inputs_kit import controls
from _engine_slots_wires_exits import *

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds:
        bad.append(name)


print("nine parties: slots", A9, "| points", X9[:9], "| anchors", PAIRS)
six = dict(N=6, M=6, points=X7[:6])
eight = dict(N=8, M=8, points=X7[:8])
ten = dict(N=10, points=X9)
weak = next(c for c in combinations(BAD, 3) if len(set(sum(c, ()))) == 6)
meets = dict(anchors=((0, 1), (2, 3)))
short = tuple(B for B in family(profile()) if set(B) & {5, 6})
bent = lambda which, how, **kw: lie(both(flip(3, (0, 1, 4)), bend(which, how)), **kw)
first = dict(C=(0, 1), turn=2)
fives = tuple(combinations(range(7), 5))
mixed = meets["anchors"] + tuple(c for c in fives if not any(set(O) <= set(c) for O in meets["anchors"]))
rest = lambda pairs: [j for j in range(9) if j not in sum(pairs, ())]
onto = dict(zip(sum(weak, ()) + tuple(rest(weak)), sum(PAIRS, ()) + tuple(rest(PAIRS))))
turned = dict(points=tuple(X9[onto[j]] for j in range(9)), anchors=weak)      # on these points the weak pairs pass the test of rank
reply = lambda fn: lie(lambda r, j, a, b, run: (a | dict(el=fn(a["el"])) if r == 3 else a, b))
table = [
    ("A2 preparers for the degree, C6 product", "six parties on two slots: cheaters bend the first list, and a false top passes", [bent(0, "honest", C=(4, 5), prof=six)]),
    ("A3 slots apart", "a cheater on a slot holds the value of an honest owner's wire", [on_slot]),
    ("A4 rank", "anchors that fail the test of rank: false guesses are ruled out", [leak((weak[0][0], weak[1][0]), "nine", prof=dict(anchors=weak), turn=weak[0][1])]),
    ("A4 each set holds an anchor", "all anchors meet the cheaters: false guesses are ruled out", [leak((0, 2), prof=meets, turn=1)]),
    ("A4 size of small anchors", "anchors of M - f members: false guesses are ruled out", [leak((5, 6), prof=dict(named=tuple(range(7)), anchors=fives)), leak((0, 2), prof=dict(named=tuple(range(7)), anchors=mixed), turn=1)]),
    ("A5 family", "a listed family with no hidden set: false guesses are ruled out", [leak((5, 6), prof=dict(family=short))]),
    ("A6 terms, A9 terms", "a set-up on other anchors: false guesses are ruled out", [leak((0, 2), other=meets, turn=1)]),
    ("A9 terms", "a set-up under other points or another f is named for the key: false guesses are ruled out", [foreign((weak[0][0], weak[1][0]), weak[0][1], turned, "nine"), foreign((0, 2), 1, meets | dict(f=1))]),
    ("C2 number", "seven preparers on a family for eight: false guesses are ruled out", [leak((2, 4), prof=eight, prep=tuple(range(1, 8)))]),
    ("C2 named set", "small anchors on another set of preparers: false guesses are ruled out", [leak(C, "nine", prof=ten, prep=tuple(j for j in range(10) if j != o), turn=7) for C, o in (((2, 3), 1), ((1, 3), 2), ((1, 2), 7))]),
    ("C3 keys for covers", "a packed batch on a set-up with no anchor: false guesses are ruled out", [leak((5, 6), bare=True)]),
    ("C3 keys for covers, C3 no run", "a packed batch on the run of pair keys: false guesses are ruled out", [leak((5, 6), su=b"run")]),
    ("C4 shape", "a carried packed wire is read as a single one: the last lists leave two of eight values for another block", [shared("shape")]),
    ("C5 one place for a mask", "two places under one mask show the sum of their values", [same_mask]),
    ("C6 distinct", "a window that repeats honest parties shows their bare terms", [repeats]),
    ("C6 product", "a window of 2f + 1 for a product of packed wires: the last lists show a form in hidden points", [window]),
    ("C6 linear", "a window of f + 1 on a packed wire: the last lists leave two of eight values for another block", [shared("window")]),
    ("C8 positions", "two masks from the same positions show the sum of two values", [same_mask]),
    ("C9 once", "new slices after the test of form raise the degree of a single mask, and all pass", [lambda net: high(net, True)]),
    ("C10 words", "merged values move an honest owner's wire, and a false top passes", [lie(reslice)]),
    ("C11 degree", "one false point of y_0: the last lists rule out false guesses", [unfit]),
    ("C11 raised single entry", "single masks of degree f' pass, and sets of f + 1 read other values", [high]),
    ("C12 pads", "bare terms by values: false guesses are ruled out", [leak((5, 6), by="values")]),
    ("C13 wide", "covers that are zero on the slots: false guesses are ruled out", [leak((5, 6))]),
    ("C13 all wide words", "five bits from each key: false guesses are ruled out", [leak((4, 6)), leak((1, 2), "nine")]),
    ("C13 position", "two places under one cover: false guesses are ruled out", [leak((5, 6))]),
    ("C14 chain", "flips in the kernel of the weights pass", [kernel]),
    ("C15 row by elements", "a false reply by elements passes", [lie(flip(2, (0, 1, 2)))]),
    ("C15 row by values", "a false reply by values passes", [lie(flip(3, (0, 0, 1)))]),
    ("C15 row of the unpacking", "a false reply at the unpacking passes", [unpack_lie]),
    ("C15 weights by slot", "flips in two slots cancel", [lie(flip(3, (0, 0, 2), (0, 1, 2)))]),
    ("C15 domain in each slot", "a cheater's dealing of a factor leaves the image in slot 2, and a false top is taken", [off_image]),
    ("C15 block counts", "no room for x_0 and y_0: the first list has no mask on the slots", [crowded]),
    ("C17 own points", "lists bent through the other honest points pass a false top", [bent(0, "others")]),
    ("C17 MACs", "lists bent through the own point pass a false top", [bent(0, "own")]),
    ("C17 degree of X", "one bent point of the first list passes a false top", [bent(0, "one", **first)]),
    ("C17 degree of Y", "one bent point of Y passes a false top", [bent(1, "one", **first)]),
    ("C17 degree of Z", "one bent point of Z passes a false top", [bent(2, "one", **first)]),
    ("C17 sum of traces", "a false top passes", [lie(flip(3, (0, 1, 4)))]),
    ("C17 low mask", "the first list shows a form in hidden wires", [tied]),
    ("D1 equal slots", "tag keys with equal slots: flips in two slots pass the tags", [false_top(dict(equal=True), flips=(0, 1))]),
    ("D1 hand off with tags", "a hand-off with no tag: a false top is taken", [false_top(dict(tags=False))]),
    ("D3 size of S", "the signers are cheaters only, and the hand-off shows bare points", [cheaters_only]),
    ("D3 second kind", "step 8 by points among f + 1 signers passes a false top", [few]),
    ("D4 slot and lane", "a request moves a block to another slot or to other lanes, which open", [shared("slot"), shared("lane")]),
    ("D4 by values only, D14 slot and lanes of a block", "a shared wire is kept by elements, the call after the message names the slot at fill, and the other block opens", [shared("elements")]),
    ("D9 all slots", "a tag on one slot: a false top in the other is taken", [false_top(flips=(1,))]),
    ("D9 a mask for each tag", "two tags under one mask give an equation in an honest key", [equation("twice")]),
    ("D11 panel, C6 panel", "a panel of f + 1 gives an equation in an honest key, on a top of one wire", [equation("panel")]),
    ("D11 once, D11 S", "hand-offs to three sets give a bare point", [bare("again")]),
    ("D11 whole points", "streams of three bits show the top before the message", [early]),
    ("D11 position", "two outputs at one position show differences of points", [bare("position")]),
    ("D11 own pass, D13 own pass", "the false top of a failed batch opens and passes its tag", [failed]),
    ("D12 fresh bytes", "a lone honest signer in the panel shows its bare point", [bare("bytes")]),
    ("D14 wire of the attempt", "the top of another attempt opens", [other_wire]),
    ("D14 exit", "a request names an exit with no tag, and a false top is taken", [false_top(copy=dict(tags=False))]),
    ("D14 slot of the mask", "the mask of an honest signer opens toward a cheater", [equation("slot")]),
    ("D14 no point of a packed wire", "a weighted point of a packed mask gives an equation in an honest key", [equation("point")]),
    ("D16 own share stays", "the mask of an honest signer opens", [equation("own")]),
    ("D16 tag", "a false top is taken", [false_top(), false_top(flips=(0, 1))]),
    ("D17 MACs first", "a value on a view of its own shows the points of a top of one wire, which has not opened", [split8]),
    ("D17 a weight for each slot", "flips in two slots cancel in step 8", [step8("slots")]),
    ("D17 own value", "values bent through the other honest ones pass a false top", [step8("own")]),
    ("D17 MACs on values", "values bent through the own one pass a false top", [step8("macs")]),
    ("D17 degree", "with degree f a false top passes step 8", [step8("degree")]),
]
idle = [
    ("A6 terms", "the terms at a set-up alone (A9 refuses)", [leak((0, 2), other=meets, turn=1)]),
    ("C3 no run", "the ban on a run alone (the test on keys refuses)", [leak((5, 6), su=b"run")]),
    ("C11 raised low entry", "the raised entry for the low mask (the degree of the first list or the sum of traces refuses)", [lie(h, cheat=dict(high=("r",))) for h in (flip(3, (0, 0, 1)), both(flip(3, (0, 0, 1)), refit))]),
    ("C14 form", "the form of a reply: short, wide or empty", [reply(lambda el: [e[:1] for e in el]), reply(lambda el: [[v ^ 9 for v in e] for e in el]), reply(lambda el: [])]),
    ("D4 by values only", "by values only, alone (the other slot is fill, and does not open)", [shared("elements")]),
    ("D14 slot and lanes of a block", "slot and lanes from memory alone, on a block that is kept by values (a lane at fill holds its mask)", [shared("elements"), shared("fill")]),
    ("D11 panel", "the panel by rule alone (C6 refuses)", [equation("panel")]),
    ("D11 once", "one hand-off alone, with the set of the request", [bare("again")]),
    ("D11 own pass", "the pass at the panel alone", [failed]),
    ("D13 own pass", "the pass at the signer alone", [failed]),
]
runs = [honest("seven", (5, 6)), honest("seven", (), exit="unpack", tags=False, T=5), honest("nine", (0, 8)), honest("nine", (3, 4), exit="unpack", tags=False, T=5),
        honest("nine", (2, 9), **ten), honest("seven", (5, 6), key=dict(su=b"run")), shared("true"), shared("lanes")]
controls(check, table, idle, runs)
print("%d checks fail" % len(bad))
sys.exit(1 if bad else 0)
