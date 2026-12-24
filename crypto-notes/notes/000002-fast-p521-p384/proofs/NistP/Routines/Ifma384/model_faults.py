#!/usr/bin/env python3
"""model_faults.py: in the Lake directory, after the build.  One line of a program, the schedule or the flow is changed at a time; the old script, or the proof of the flow, has to fail."""
import os, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
D = "NistP/Routines/Ifma384/"
body = lambda f: re.sub(r"^import .*\n", "", open(D + f).read(), flags=re.M)
def nth(t, after, old, new):
    i = t.index(old, t.index(after)); return t[:i] + new + t[i + len(old):]
FAULTS = [("none", "TimesOdd", "", "", ""), ("none in the flow", "TimesSound", "", "", ""), ("a factor of the table", "TimesOdd", "def odd.lines1", ".smul 3", ".smul 2"), ("a sign in the table", "TimesOdd", "def odd.lines4", ".sub", ".add"),
          ("a sign in the columns", "TimesLine", "def columns.lines5", ".sub", ".add"), ("the scale of the columns", "TimesLine", "def columns.lines8", ".smul 2", ".smul 4"),
          ("the tangent at the start", "TimesTwin", "def begin.lines0", ".smul 3", ".smul 2"), ("a doubling for the last addition", "TimesLine", "def times384.steps4", ".add 303 98 false", ".dbl 303"),
          ("the top column's sign", "TimesSound", "def timesSign", " ∨ q / 4 = 23", ""), ("the flag", "TimesSound", "def timesDigits", "then 0 else 1", "then 1 else 0"), ("the end", "TimesSound", "def lineEnd", ".smul 2", ".smul 4")]
def run(f):
    name, module, *change = f
    flow = module == "TimesSound"
    t = nth("".join(body(m + ".lean") for m in (("TimesFlow",) if flow else ("TimesProg", "TimesSched", "TimesScripts")) + (module,)), *change)
    head = [D.replace("/", ".") + "Times" + m for m in ("Odd", "Line", "Twin")] + ["NistP.Cores.P384Ifma256.Scaled.Sound"] if flow else ["NistP.Cores.P384Ifma256.Model.TableScripts"]
    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=D) as h:
        h.write("".join("import %s\n" % m for m in head) + t); h.flush()
        r = subprocess.run(["lake", "lean", h.name, "--", "--tstack=8000000"], capture_output=True, text=True)
    ok = r.returncode == 0
    print(name + ":", "passes" if ok else "refused: " + " ".join(re.findall(r"error.*", r.stdout + r.stderr)[:2])[:200], flush=True)
    return ok if not change[1] else not ok and (flow or "over_script" in r.stdout + r.stderr)
sys.exit(not all(ThreadPoolExecutor(11).map(run, FAULTS)))
