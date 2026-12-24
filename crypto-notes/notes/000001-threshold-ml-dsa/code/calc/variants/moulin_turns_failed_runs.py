"""Failed runs beside one cheater in majority Moulin for changing committees (ideas/chain/moulin-majority-ahead.md, "Keys first, then the set";
proofs/adaptive-moulin-majority-ahead.md, "Failed batches" below Table D).

Run:  python3 moulin_turns_failed_runs.py   (about half a minute)

It runs the places and coordinators of moulin_turns_inputs.py, which keep the rows of Table D, on one committee of four. The network drops and delays nothing.
Runs and signing are ideal, take no time, and each attempt signs. There are no disputes. The cheater falls silent after the task of each run of an honest coordinator.
In an epoch in which it has rank 0 it also runs a true batch and true phases, and holds each signature back. Most plays last 25 steps inside one such epoch.
"""
import sys

from _moulin_turns_plays import *


def play(shows, D=4, periods=1, step=12, epochs=1, drop=()):
    """shows names the parties to which the cheater hands its signatures, and when: at once, or as the honest rank 1 starts. With None it never coordinates.
    periods is the number of invitations that the pace allows in half a gap. With several epochs the 25 steps are split among them, and the ranks move on at each.
    It gives due heights, signatures, runs that failed after their task, and runs that lacked T answers."""
    blocks = 25 * step
    E = blocks // epochs if epochs > 1 else blocks + step
    w = World(Net(1, drop), [K1], [(K1, "a")], E=E, D=D, step=step, size=32, pi=1, epochs=epochs)
    dues, mine, failed, own, shown = [h for h in range(blocks) if w.p[K1, "b"].due(h)], {}, [], [], [-1]
    w.cut = lambda sender, place, act, m: place.corrupt and not sender.corrupt and act == "task"
    for lead in w.leads.values():
        lead.fail = lambda key, silent=(), note=lead.fail: (failed.append(bool(silent)), note(key, silent))

    def hook():
        h = max(x for x in dues if x <= w.height)
        if h >= E:
            return
        own or own.extend(batch(w, K1, "a", 32, ready=True))
        if h not in mine:
            d = H(w.blocks[h])
            mine[h] = dict(height=h, digest=d, pk=w.pk, sig=w.I.sign(own[0], w.pk, framed(w.st, h, d), len(mine), w.driver(K1, "a").phase(*own, w.pk, h, len(mine))))
        if h > shown[-1] and (shows[1] == "at once" or w.height == min(x for x in dues if x > shown[-1]) + D + D // 2):
            [p.signature(**mine[h]) for p in w.of(K1, shows[0])]
            shown.append(h)
    if shows:
        w.hook = hook
    w.to(blocks - 1, 2 * periods // (D // 2))      # the pace and its allowance take two steps of the clock
    assert w.failed() == len(failed) and all(p.held["height"] >= dues[-3] for p in w.honest(K1))
    return len(dues), len(set(shown[1:]) | {h for h, _ in w.signed}), sum(failed), len(failed) - sum(failed)


good = []
def check(text, ok): print("%s  %s" % ("ok  " if ok else "FAIL", text), flush=True); good.append(ok)
def told(x): return "%d due heights, %d signatures, %d failed runs (%d after the task, %d for want of three answers)" % (x[0], x[1], x[2] + x[3], x[2], x[3])
if __name__ == "__main__":
    print("Under all rules. The bound j + 1 is 2 for each coordinator. The cheater shows each signature to one party as rank 1 starts.")
    for D, step, epochs in ((4, 12, 1), (4, 13, 1), (4, 14, 1), (4, 15, 1), (2, 11, 1), (2, 12, 1), (4, 12, 4)):
        for periods in (1, 2, 3):
            x = play(("c", "late"), D, periods, step, epochs)
            check("gap %d, step %d, %s, invitations in half a gap %d: %s" % (D, step, "one epoch" if epochs == 1 else "four epochs with rank 0 in the first", periods, told(x)), x[2] + x[3] > 2 * epochs)
    print("Controls at gap 4 and step 12, with three invitations in half a gap.")
    for text, shows, epochs, most in (("it shows each signature to all at once", ("bcd", "at once"), 1, 0), ("it shows each signature to all as rank 1 starts", ("bcd", "late"), 1, 0),
                                      ("it never coordinates", None, 1, 2), ("it never coordinates, four epochs", None, 4, 6)):
        x = play(shows, periods=3, epochs=epochs)
        check("control, %s: %s" % (text, told(x)), x[2] + x[3] <= most)
    print("With a queue for each due height, which Table D excludes, at gap 4 and step 12, with one invitation in half a gap.")
    for text, shows in (("it never coordinates", None), ("it shows each signature to one party as rank 1 starts", ("c", "late"))):
        x = play(shows, drop=("a queue names no height",))
        check("%s: %s" % (text, told(x)), x[2] + x[3] > 2)
    sys.exit(0 if all(good) else 1)
