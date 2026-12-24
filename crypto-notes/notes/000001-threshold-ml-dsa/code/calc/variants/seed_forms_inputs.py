"""Plays on Tables A to K of proofs/seed-forms.md. Run: python3 code/calc/variants/seed_forms_inputs.py

Parties take messages and make the tests of the tables, among four and among seven places, and ten in one row. Sharings, proofs, KEM, signatures, links and the chain are ideal.
Each play fails under all rules, and at least one play of a row works with the rules of this row dropped. It exits with 1 if a check fails.
Its forms stand in _seed_forms_bound.py, _seed_forms_hashed.py, _seed_forms_locks.py and _seed_forms_low.py, which it loads by name.
"""
import importlib
import sys

from _seed_forms_parts import World, controls

PARTS = ("low", "dealt", "bound", "hashed", "locks")
bad = []


def check(text, ok):
    print(("ok    " if ok else "FAIL  ") + text)
    if not ok:
        bad.append(text)


mods = [importlib.import_module("_seed_forms_" + m) for m in sys.argv[1:] or PARTS]
table, idle, honest = ([x for m in mods for x in getattr(m, k)] for k in ("table", "idle", "honest"))
controls(check, table, idle, honest, World)
for m in mods:
    if hasattr(m, "chances"):
        print("dealers in turn, N = 25: a view is known early if f honest places are left out, m = 2 and 8: %.3f, %.4f" % tuple(m.chances()))
        print("dealers in turn, under all rules: a leader that aims at the first view knows its seed in %d plays of 4" % m.aimed())
print("rows with a play: %d, plays: %d, idle rows: %d" % (len(table), sum(len(p) for *_, p in table), len(idle)))
sys.exit(1 if bad else 0)
