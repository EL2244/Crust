#!/usr/bin/env python3
"""Joins the solver columns of ../catalogue/lanes/NOTES.md to out/answers.txt: every "none in P" must be the answer
INFEASIBLE for each curve and each ending that its cell covers."""
import os, re, sys
here = os.path.dirname(os.path.abspath(__file__))
none = set()
for line in open(os.path.join(here, "out/answers.txt")):
    w = line.split(" | ")
    if w[1] == "INFEASIBLE": none.add(tuple(w[0].split()[:5]))
def curves(text, own):
    named = [c for c, p in (("any", r"any a|also for"), ("m3", r"a = -3(?! c)"), ("W", r"a = -3 c")) if re.search(p, text)]
    return [c + "z" * own for c in named or (["any", "m3"] if own else ["any", "m3", "W"])]
def questions(window, column, p, text):
    own = window.endswith("B"); m = re.search(r"(\d+) R", window); t = int(m.group(1)).bit_length() - 1
    if column == "parabola":
        blocks = "t1,t1" if window.startswith("two") else "t%d" % t
        yield "parabola.py", blocks, p, "full" if own else "mixed", "none" if t == 1 else "geu" if "c^2" in text else "true"
    elif "T2" in window:
        for c in curves(text, own): yield "chords_many.py", str(t), "a" * window.count("T"), p, c
    else:
        for c in curves(text, own):
            for end in [e for e in ("one", "two") if e + " chord" in text] or ("one", "two"): yield "chords.py", str(t), p, c, end
asked = missing = 0
for line in open(os.path.join(here, "../catalogue/lanes/NOTES.md")):
    cells = [c.strip() for c in line.split("|")[1:-1]]
    if len(cells) != 5 or " R + " not in cells[0]: continue
    for column, cell in zip(("chords", "parabola"), cells[3:]):
        for clause in filter(None, cell.split("; ")):
            m = re.match(r"none in (\d+)(.*)", clause)
            if not m: sys.exit("cannot read: " + clause)
            for q in questions(cells[0], column, *m.groups()):
                asked += 1
                if q not in none: missing += 1; print("no answer INFEASIBLE:", cells[0], "|", clause, "|", " ".join(q))
print(asked, "answers needed,", missing, "missing")
sys.exit(missing > 0)
