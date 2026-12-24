"""Unsigned votes on links: f + 1 cheaters, a fault of the links, and one crashed validator.

Run: python3 attacks-link-votes.py   (a few seconds)

The validators are those of variants/_cheaper_links.py, which keep all rules of unsigned votes on links. Links are ideal.
1. f + 1 cheaters send ready messages on a block for which no honest validator voted.
2. A fault of the links lets the adversary speak in the name of one honest validator h toward the group B of f honest validators. The group A holds the other f + 1, with h.
   A corrupt leader shows P to A and Q to B, messages from A to B are slow, and the cheaters vote and are ready for P toward A and for Q toward B, where they also speak as h.
3. One validator has crashed, so no subject has votes from all N, and each acceptance waits for ready messages. The count is in delays from the proposal, with equal links.
"""
import importlib
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "variants"))
globals().update({k: v for k, v in vars(importlib.import_module("_cheaper_links")).items() if not k.startswith("_")})  # the toy of the folder variants

P, Q, VIEW = H("p"), H("q"), (1, 1)


def line(kind, text, got, words):
    print(f"{kind:7} | {text} | {words[0] if got else words[1]}")
    assert bool(got) == (kind == "event")


def readies(N, cheaters):
    w = Links(Net(1), N, cheaters)
    w.run(w.lie("ready", "notarize", VIEW, P, w.good))
    assert not w.n.cast.get((w.dom, "notarize", VIEW, P))
    return sum(x == P for x in w.took("notarize", VIEW)), len(w.good)


def fork(N, fault):
    w = Links(Net(2), N, (N - 1) // 3)
    A, B = w.good[:w.f + 1], w.good[w.f + 1:]
    voices = w.bad + A[:1]
    w.sk[A[0]] = w.v[A[0]].sk if fault else w.n.rng.bytes(32)
    slow = lambda m: m["link"] in A and m["to"] in B and id(m) not in forged
    for word, kind in (("vote", "notarize"), ("ready", "notarize"), ("vote", "finalize"), ("ready", "finalize")):
        block = lambda x: x if kind == "notarize" else None
        lies = w.lie(word, kind, VIEW, block(P), A, w.bad[::-1]) + w.lie(word, kind, VIEW, block(Q), B, voices[-2::-1] + voices[-1:])
        forged = {id(m) for m in lies}
        w.run(lies, hold=slow)
    w.release()
    return len({x for x in w.took("finalize", VIEW) if x}) > 1


def delays(N, crashed):
    """Delays until all hold the finalization, and the messages that a validator sends in the view."""
    w = Links(Net(3), N, crashed)
    view = (1, N)  # validator 0 leads
    w.run(w.each("enter", epoch=1, view=N))
    flight, rounds, final, count = w.each("propose", w.good[:1], proposal=P), 0, None, 0
    while flight:
        rounds, count = rounds + 1, count + len(flight)
        flight = [y for m in flight if m["to"] in w.v for y in w.v[m["to"]].take(**m) or []]
        final = final or (set(w.took("finalize", view)) == {P} and rounds)
    return final, count / len(w.good)


for N in (4, 7, 25):
    f = (N - 1) // 3
    for cheaters in (f + 1, f):
        took, of = readies(N, cheaters)
        line("event" if cheaters > f else "control", f"N = {N}: {cheaters} cheaters send ready messages on a block with no honest vote", took, (f"{took} of {of} honest validators accept its notarization", "none accepts"))
    line("event", f"N = {N}: f cheaters also speak as one honest validator on f links", fork(N, True), ("two blocks final in one view", "no fork"))
    line("control", f"N = {N}: the same messages under a false link key", fork(N, False), ("two blocks final in one view", "no fork"))
    (calm, few), (slow, many) = delays(N, 0), delays(N, 1)
    line("event", f"N = {N}: one validator crashed", slow > calm, (f"final after {slow} delays in place of {calm}, and each live validator sends {many:.0f} messages ({few:.0f} with no crash)", ""))
