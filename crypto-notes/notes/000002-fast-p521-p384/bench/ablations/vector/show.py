#!/usr/bin/env python3
"""show.py NAME.json ..: prints the plan of a kernel that gen.py wrote."""
import sys
from program import Program
from plan import *
def show(pl, q):
    d = pl.price(q, True)
    print(round(d["T"],1), "P", round(d["P"],1), "L", round(d["L"],1), d["counts"], sum(v for k,v in d["counts"].items() if k not in ("load","store")), "masks", d["masks"], "bad", d["bad"])
    sc = d["script"]
    names = {}
    def nm(f):
        if f is None: return "."
        return "+".join(f"{c}*{'x' if k<0 else 'p'}{-k if k<0 else k%ROUND}{chr(39)*(3-k//AGE) if k>=0 else ''}" for k,c in sorted(f.items()))
    for s in sc["steps"]:
        if s[0]=="build": print("  build", s[1], s[3], s[4], "->", s[5], "bias" if s[9] else "")
        elif s[0]=="product": print("  product", s[1], sc["where_of"][s[1]], "S" if s[4] else "M", s[2], s[3], "start", s[5], "->", s[-1], [nm(f) for f in sc["vecs"][s[-1]].forms], "joined" if s[1] in sc["joined"] else "")
        elif s[0]=="out": print("  out", s[2])
        else: print("  carry", s[1], s[2], "->", s[3], [nm(f) for f in sc["vecs"][s[-1]].forms])
    print("  vecs", [(i, v.key, v.age) for i, v in enumerate(sc["vecs"]) if v.age and v.used], d["size"])
if __name__ == "__main__":
    import json
    from engines import engine
    for path in sys.argv[1:]:
        d = json.load(open(path))
        pl = Planner(Program(d["formula"], d["feed"]), engine(d["engine"]), d["core"])
        pl.late, pl.effort = d["late"], 2000
        print(path, d["counts"], d["bounds"])
        show(pl, Plan.load(d["plan"]))
