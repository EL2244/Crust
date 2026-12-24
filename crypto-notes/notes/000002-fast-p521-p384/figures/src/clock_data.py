# The results of bench/clock, read through its summary.py; the fitted weights from results/weights.txt.
import os, sys
TOP = os.path.dirname(os.path.abspath(__file__)) + "/../../bench/clock"
sys.path.insert(0, TOP)
from summary import stream, shape, weighted
def weights(cpu, fit="first"):
    lines = open(TOP + "/results/weights.txt").read().split("\n")
    w = {q[2]: float(q[3]) for q in map(str.split, lines) if q[:2] == [cpu, fit]}
    head = next(l for l in lines if l.startswith(f"# {cpu} ") and ("deep" in l) == (fit == "deep"))
    return dict(w, **{k: 1 for k in head.split("of weight 1: ")[1].split()})
