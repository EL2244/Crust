"""Frazil for large groups with absent holders: a reader of ML-KEM seeds takes repairs (proofs/tables-large-absent.md, limit 2), under all rules.

Run:  python3 attacks-tables-absent-seed-reader.py   (seconds)

It runs on the places of variants/tables_absent_inputs.py among seven with f = 2, at small size, and shares the limits of that toy: values are linear
forms, and the rank of the view decides what shows. The key is dealt. The adversary reads the ML-KEM seeds of some honest places, beside the state of the cheaters if there are any. For each seed it joins a star run
in the name of this place, the callers of the others admit the run, and five of them give a repair.
"""
import importlib
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "variants"))
globals().update({k: v for k, v in vars(importlib.import_module("_absent_moves")).items() if not k.startswith("_")})      # places and coordinator of the toy


def reader(net, seeds, cheaters, admit=True):
    """The independent sums on the key that the view fixes."""
    A = first(net, cheaters)
    for j in seeds:
        true, ghost = A.p[j], Machine(net, ("reader", j), True).draw(j, A.order)
        net.tell(true.dk)
        ghost.dk, ghost.ek, ghost.vk = net.use(true.dk), true.ek, true.vk
        ghost.take(desc=A.desc)
        A.p[j] = ghost
        try:
            A.run(A.all, [j], [A.kid, ("repair", A.kid)] * admit)
            repair(A, [l for l in A.all if l != j][:5], [j])
        except Stop:
            A.p[j] = true
    return net.fixes()


whole = Forms(0, ())
[p.read() for p in first(whole).p.values()]
for text, seeds, cheaters, admit, want in (("three seeds", (4, 5, 6), (), True, True), ("one seed beside two cheaters", (6,), C, True, True), ("control, two seeds", (5, 6), (), True, False),
                                           ("control, one seed beside one cheater", (6,), C[:1], True, False), ("control, three seeds, and no caller admits the runs", (4, 5, 6), (), False, False),
                                           ("control, one seed beside two cheaters, and no caller admits the run", (6,), C, False, False)):
    got = [reader(Forms(i, ()), seeds, cheaters, admit) for i in range(3)]
    AR.check(f"{text}: the view fixes {got} of {whole.fixes()} sums on the key in three runs", got == [whole.fixes() * want] * 3)
sys.exit(1 if AR.bad else 0)
