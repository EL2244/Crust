"""What the lean profile loses on ML-DSA-44 against the sizes as specified, cell by cell (proofs/other-sets-machinery.md, section 1).

Run: python3 sets_machinery_lean.py
A loss is the level at the sizes as specified less the level at the lean sizes, among 25 with 8 corrupt, in the five models of security/margins.md.
Terms and prices are those of sets_machinery_levels.py, which prints the largest loss only. Frazil in two rounds has a fixed turn of garblers here,
and sets_frazil_adaptive.py counts a turn that requests name.
"""
import re
from dataclasses import replace
from pathlib import Path

from _sets_cores import CORES
from _sets_margins import MODELS, margins
from _sets_profile import TODAY, TWO

N, F, bad = 25, 8, []
CELLS = {"yedoma": dict(T=17, N=N, f=F), "serac": dict(T=17, N=N, f=F), "frazil": dict(T=17, N=N, f=F, two=0), "frazil, two rounds": dict(T=17, N=N, f=F, two=1),
         "frazil-robust": dict(N=N)}


def check(text, ok):
    print(("ok   " if ok else "FAIL ") + text)
    bad.extend([] if ok else [text])


def losses(name, lean=TWO):
    c = CORES[name, 44]
    a, b = (margins(name.split(",")[0], 44, p, CELLS[name], over=c.get("over", {}), core=c.get("core"), prime=c.get("prime", 1021)) for p in (TODAY, lean))
    return {m: a[m][0] - b[m][0] for m in b}


print("Bits lost by the lean profile (" + ", ".join(MODELS) + "); the robust form has no cells at the depths")
table = {n: losses(n) for n in CELLS}
for n, r in table.items():
    print(f"     {n}: " + ", ".join("%.4f" % abs(x) for x in r.values()))
most = lambda names, models: max(table[n][m] for n in names for m in models if m in table[n])
print("     at most %.4f in the classical models, %.4f at depth 2^40 and %.4f at depth 2^64 (Yedoma alone %.4f)" % (most(CELLS, MODELS[:3]), most(CELLS, ["q40"]), most(CELLS, ["q64"]), most(["yedoma"], ["q64"])))
said = float(re.search(r"the lean profile against current sizes: at most ([\d.]+) bit", (Path(__file__).parent / "sets_machinery_levels.out").read_text())[1])
check("the largest loss is the %.2f of sets_machinery_levels.out" % said, round(most(CELLS, MODELS), 2) == said)
short = losses("yedoma", replace(TWO, ell=176, ell_ring=176))["q64"]
check("control: with fields of 176 bits Yedoma loses %.1f bits at depth 2^64" % short, short > 1)
raise SystemExit(1 if bad else 0)
