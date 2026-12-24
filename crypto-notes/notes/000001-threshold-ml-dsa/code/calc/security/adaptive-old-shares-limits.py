"""Limits of the rule on old shares (proofs/adaptive-mobile.md, sections 6 to 8), played on the steps of its Tables A and B.

Run:  python3 adaptive-old-shares-limits.py   (about a minute)

Machines and operators are those of ../variants/mobile_rule_inputs.py, which take messages. They make all their tests, but in part 2. Keys, signatures and the runs of the design
are ideal, echoes are tags under keys of pairs, and shares are linear forms, so that the rank of the view decides whether the key shows. The bound on reads is f = T - 1.
The adversary is network and coordinator. A read gives it a copy of the machine to act with, and the true machine goes on as before.
Lost means that no T true machines hold true shares of one sharing. Each move stands beside the same move with one party fewer, at another time or under another rule.
"""
import importlib
import sys
from pathlib import Path

import numpy  # noqa: F401 (the modules of ../variants need it)

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "variants"))
globals().update({k: v for k, v in vars(importlib.import_module("_mobile_rule_plays")).items() if not k.startswith("_")})
SIZES = ((3, 4), (7, 10), (17, 25))
bad = []


def show(text, got, wanted):
    print("%s %-92s %s" % ("ok  " if got == wanted else "FAIL", text, got), flush=True)
    bad.extend([] if got == wanted else [text])


def state(w, key):
    """lost() and fit() read (B): a play that exceeds this bound is told apart."""
    return ("shown" if w.fixes() else "hidden") + (", past (B)" if not w.fit() else ", lost" if w.lost(key) else ", kept")


def approved(w, T, N, deadline=None, **more):
    """A key at its first committee, and a move to other machines that all operators have approved."""
    A = born(w, T=T, N=N, deadline=deadline and w.now + deadline)
    B = target(w, A, deadline=deadline and w.now + 2 * deadline, **more)
    B.key = A.key
    assert duties(A, B) and B.told("move", A.key, A) and give(A, B)
    return A, B


def early(T, N, reads, late=False):
    """New places are read after their approval. The copies join, store, echo and help to sign the report, and the network shows nothing to the true machines.
    With late set, the true machines run the move and are read once the key file exists."""
    w = World(reads)
    w.beyond = True      # More than N - T early reads pass the bound (A), and the play shows what this costs.
    A, B = approved(w, T, N)
    for j in [] if late else B.all[:reads]:
        B.play(j), B.told("move", A.key, A, who=[j])
    r = Run(B)
    r.deal(A, A.name), r.hear(), r.store()
    t = r.trigger(A.key, A)
    [B.play(j) for j in B.all[:reads] if late]
    hand(A.key, t, *A.ms)
    return state(w, A.key) + (", old places %d" % len(A.alive()))


def unmarked(T, N, drop):
    """N - T new places are controlled. The coordinator lets 2T - N sound ones store, and asks these T for the report. The other places have sent no echo, and their timers erase them."""
    w = World(T, drop)
    A, B = approved(w, T, N, corrupt=range(1, N - T + 1))
    r = Run(B)
    r.deal(A, A.name), r.hear(), r.store(B.all[:T])
    B.mark(r.name, B.all[:T])
    hand(A.key, B.file(r.name, A.key), *A.ms)
    [B.do(j, "timer") for j in B.all[T:]], r.store(B.all[T:])
    return state(w, A.key) + (", old places %d" % len(A.alive()))


def outage(T, N, periods):
    """No message is delivered. One machine is read in each period, and all clocks go on. Then T copies sign a message that nobody approved, and T true machines an approved one."""
    w = World(T)
    A, copies = born(w, T=T, N=N, deadline=periods and w.now + 10 * periods), []
    group, S, at = list(A.ms), A.all[:T], None
    for n, m in enumerate(group, 1):
        copies.append(m.read())
        at = at or w.fixes() and n
        w.now += 10
        [x.tick() for x in group]
    signs = all([A.say(j, "to sign", name=A.name, text=M) for j in S]) and A.sign(A.name, S)
    A.ms = copies
    forged = A.sign(A.name, S, text=("0", b"not approved"))
    return ("shown at read %d" % at if at else "hidden") + (", forged" if forged else ", no forgery") + (", the group signs" if signs else ", the group is gone")


def stalled(T, N, deadline, stall):
    """Nobody is read. The old places have the deadline 50 and the new ones 100. A stalling coordinator starts the run at time 60, and another one at time 0."""
    w = World(T)
    A, B = approved(w, T, N, deadline)
    for now in (0, 60):
        w.now += now
        [x.tick() for x in w.machines]
        if stall == bool(now):
            r = Run(B)
            r.deal(A, A.name) and r.hear() and r.store() and hand(A.key, r.trigger(A.key, A), *A.ms)
    return state(w, A.key)


def cut_off(T, N, f0, away, failed=0, deaf=0):
    """The description asks for receipts, with g2 = N - T. f0 places are read in the window. Before the move some others are cut off, and some lose their disks.
    The rest deal, and all but the deaf ones get the key file, erase and show their receipts. Once the window has closed, all old machines are read."""
    w = World(f0)
    A = born(w, T=T, N=N, g2=N - T)
    near = A.all[:N - away - failed]
    [m.read() for m in A.ms[:f0]]
    [m.lose() for m in A.ms[N - failed:]]
    B = target(w, A)
    if not (duties(A, B) and move(A, B, near[:T])):
        return "no move"
    hand(A.key, B.trigger, *[A.m(j) for j in near[:len(near) - deaf]])
    strings = [(j, x) for j in near for x in [A.m(j).receipt(hash=A.desc["lines"][j - 1][2])] if x]
    if not B.m(1).op.count(key=A.key, hash=A.hash, strings=strings):
        return "moved, the window stays open"
    [m.read() for m in A.ms]
    return "moved, window closed, " + ("shown" if w.fixes() else "hidden")


def in_all(T, N, read, failed, away):
    """Some new places are read early as in part 1, and the copies leave after the key file. Then others fail or are cut off, and the rest try the next move."""
    w = World(read)
    A, B = approved(w, T, N)
    true = list(B.ms)
    for j in B.all[:read]:
        B.play(j), B.told("move", A.key, A, who=[j])
    r = Run(B)
    r.deal(A, A.name), r.hear(), r.store()
    B.name, B.trigger = r.name, r.trigger(A.key, A)
    B.ms = true
    handed(B, B.trigger, A)
    [m.lose() for m in true[read:read + failed]]
    C, holders = target(w, B, 2, tag="c"), B.all[read + failed:N - away]
    return "moved" if duties(B, C) and move(B, C, holders[:T]) else "no move"


print("1. Early reads of new places (section 6)")
for T, N in SIZES:
    g = N - T
    show("%d of %d: %d new places are read before the report" % (T, N, g + 1), early(T, N, g + 1), "hidden, lost, old places 0")
    show("   control, %d" % g, early(T, N, g), "hidden, kept, old places 0")
    show("   control, %d after the key file" % (g + 1), early(T, N, g + 1, True), "hidden, kept, old places 0")
    g + 1 < T - 1 and show("   %d before the report" % (T - 1), early(T, N, T - 1), "hidden, lost, old places 0")
    show("   %d before the report" % T, early(T, N, T), "shown, past (B), old places 0")
print("2. A report with no mark (section 6)")
for T, N in SIZES:
    show("%d of %d, the mark dropped: %d sound places store beside %d faulty ones" % (T, N, 2 * T - N, N - T), unmarked(T, N, ["the mark"]), "hidden, lost, old places 0")
    show("   control, all rules", unmarked(T, N, []), "hidden, kept, old places %d" % N)
print("3. An outage of all, with one read in each period (section 7)")
for T, N in SIZES:
    show("%d of %d: shares wait for the trigger" % (T, N), outage(T, N, None), "shown at read %d, forged, the group signs" % T)
    show("   control, the deadline variant, with the deadline after %d periods" % (T - 1), outage(T, N, T - 1), "hidden, no forgery, the group is gone")
    show("   the same after %d periods" % T, outage(T, N, T), "shown at read %d, forged, the group is gone" % T)
print("4. A coordinator that stalls the move (section 7)")
for T, N in SIZES:
    show("%d of %d: the deadline variant" % (T, N), stalled(T, N, 50, True), "hidden, lost")
    show("   control, no stall", stalled(T, N, 50, False), "hidden, kept")
    show("   control, no deadline", stalled(T, N, None, True), "hidden, kept")
print("5. Places that miss the news, with receipts (section 8)")
for T, N in SIZES:
    g = N - T
    show("%d of %d: %d read in the window, and %d cut off" % (T, N, T - g, g), cut_off(T, N, T - g, g), "moved, window closed, shown")
    show("   control, %d read" % (T - g - 1), cut_off(T, N, T - g - 1, g), "moved, window closed, hidden")
    show("   control, %d read, and one more place misses the key file" % (T - g - 1), cut_off(T, N, T - g - 1, g, deaf=1), "moved, the window stays open")
    show("   none read, %d failed and %d cut off" % (g - g // 2, g // 2), cut_off(T, N, 0, g // 2, g - g // 2), "moved, window closed, hidden")
    show("   none read, %d failed and %d cut off" % (g - g // 2, g // 2 + 1), cut_off(T, N, 0, g // 2 + 1, g - g // 2), "no move")
print("6. Early reads, failures and places that are cut off, in one committee (section 8)")
for T, N in SIZES:
    g = N - T
    a, b = (g + 2) // 3, (g + 1) // 3
    show("%d of %d: %d read early, %d failed, %d cut off" % (T, N, a, b, g - a - b), in_all(T, N, a, b, g - a - b), "moved")
    show("   one more cut off", in_all(T, N, a, b, g - a - b + 1), "no move")
print("all as stated" if not bad else "FAIL %d" % len(bad))
sys.exit(bool(bad))
