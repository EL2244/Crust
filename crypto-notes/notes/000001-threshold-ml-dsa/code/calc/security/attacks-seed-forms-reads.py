"""Five forms of a prepared seed under all their rules: how many disks or votes open the seeds of an epoch (ideas/seeds/seed-forms.md, Table 1).

Run: python3 attacks-seed-forms-reads.py   (a few seconds)

The parties are those of variants/seed_forms_inputs.py, which follow Tables A, B and D to G of proofs/seed-forms.md among four and among seven places, with cheaters at low and at high places.
Ideal, as there: sharings, proofs, KEM, signatures, links and the chain. A value is a linear form in hidden draws, and the judge tests by rank whether the view of the adversary fixes it.
After the set-up the adversary holds the f cheaters, and reads the disks of honest parties with their keys, from the highest place down.
A line gives the number of disks, those of the cheaters among them, at which it first knows the values of all views with no vote cast.
The last lines give the number of honest votes at which it first knows the value of the first view with no read.
"""
import importlib
import sys
from pathlib import Path

import numpy  # noqa: F401 (the modules of ../variants need it)

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "variants"))
low, dealt, bound, hashed, parts = (importlib.import_module("_seed_forms_" + name) for name in ("low", "dealt", "bound", "hashed", "parts"))
World = parts.World

SIZES = ((4, {1}), (4, {4}), (7, {1, 2}), (7, {3, 7}))


def low_form(w, N, C):
    g, D = low.start(w, N, C)
    assert g.finalize(dict(dealings=D))
    return g, lambda u: low.value(g, u)


def late_form(w, N, C):
    g = bound.start(w, N, C)
    return g, lambda u: bound.value(g, u)


def hashed_form(cls):
    def form(w, N, C):
        g = hashed.start(w, N, C, cls)
        assert g.ok
        return g, lambda u: hashed.secret(g, u)
    return form


def public_form(w, N, C):
    g = dealt.group(w, dealt.Public, N, C)
    assert dealt.settle(g, dealt.mixed(g))
    return g, lambda u: dealt.true_values(g, u)


def disks(form, seed, N, C):
    w = World(seed)
    g, value = form(w, N, C)
    for count, i in enumerate([None] + g.good[::-1]):
        if i:
            g.p[i].read_disk()
        if w.knows([value(u) for u in range(1, g.V + 1)]):
            return g.f + count


def votes(form, seed, N, C):
    w = World(seed)
    g, value = form(w, N, C)
    for count, i in enumerate([None] + g.good[::-1]):
        if i:
            assert g.run(1, [i])
        if w.knows(value(1)):
            return count


FORMS = (("low-threshold seed", low_form, 1, 0), ("late binding", late_form, 1, 1), ("dealings that can be rerun", hashed_form(hashed.Rerun), 1, 1),
         ("columns in the vote", hashed_form(hashed.Columns), 1, 1), ("publicly verifiable dealing", public_form, 2, 1))
bad = False
for what, count, want in (("disks that open all views", disks, lambda f, d, v: d * f + 1), ("honest votes that open a view", votes, lambda f, d, v: v * f + 1)):
    for name, form, d, v in FORMS:
        got = [count(form, seed, N, C) for seed, (N, C) in enumerate(SIZES)]
        ok = got == [want((N - 1) // 3, d, v) for N, _ in SIZES]
        kind = "control" if (d, v)[count is votes] == (2, 1)[count is votes] else "event"
        print(f"{kind:7} | {name}, {what}, at f = 1, 1, 2, 2 | {', '.join(map(str, got))}" + ("" if ok else " | UNEXPECTED"))
        bad |= not ok
sys.exit(1 if bad else 0)
