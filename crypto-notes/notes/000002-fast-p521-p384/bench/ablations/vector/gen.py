#!/usr/bin/env python3
"""gen.py ENGINE FORMULA[+FORMULA..] [options]: searches plans for a formula of the catalogue, repeated as a loop, on a field engine, and writes kernels.

ENGINE is an expression such as "Ifma384Lanes(4)" (engines.py lists them). For each kernel NAME the directory gets NAME.s (registers of any number, for
../search), NAME.state (memory to start from), NAME.cases.json (for native.py) and NAME.json (plan, counts, bounds by model)."""
import argparse
import hashlib
import json
import os
import struct
import sys
from itertools import islice
from multiprocessing import Pool
import emit
import native
from engines import engine
from plan import Plan, Planner
from program import Program
from realise import Kernel
from ssa import ANY, Refused, run


def smooth(p, l): return (p**5 + l**5)**0.2


def one(job):
    spec, ids, feed, core, rounds, loads, mad, late, steps, seed, seeds, *quick = job      # quick: by prices alone, nothing is solved
    pl = Planner(Program(ids, feed), engine(spec), core)
    seen = {}

    def bounds(q):
        """By the graph itself: price, pipes, path."""
        key = json.dumps(q.dump())
        if key not in seen:
            g = Kernel(pl, q).count()
            n = emit.counts(g)
            p, l = emit.pipe_bound(n, core, g.lanes), emit.path_bound(g, core)
            seen[key] = smooth(p, l) + 0.1 * pl.unit["alu"] * sum(n.values()), p, l
        return seen[key]

    def stands(q):
        try:
            return Kernel(pl, q).solve()
        except Refused:
            return None
    for pl.strict in range(4):                      # plans that the exact ranges refuse are dropped; if all are, factors are held smaller
        found = sorted(pl.race(rounds, loads, mad, steps, seed, late, (seed, seeds))[:10], key=lambda x: bounds(x[1]))
        if quick:
            return [bounds(q) + (late, q.dump()) for _, q in found[:2]]
        if found and sum(pl.pr["mul"].values()) * pl.k < 3000:
            found = [pl.polish(bounds(found[0][1])[0], found[0][1], lambda q: bounds(q)[0])] + found
        good = list(islice((q for _, q in found[:7] if stands(q)), 2))
        if good or not found:
            return [bounds(q) + (late, q.dump()) for q in good]
    return []


def write(spec, ids, feed, core, plan, late, directory, label, can_run=True, plain=False):
    """Solves the constants, tests, and writes the files; the name, or None if the plan can't be realised."""
    e, prog = engine(spec), Program(ids, feed)
    pl = Planner(prog, e, core)
    pl.late, pl.effort = late, 2000
    k = Kernel(pl, Plan.load(plan))
    try:
        g = k.solve()
    except Refused as x:
        print(label, "refused:", str(x)[:200], file=sys.stderr)
        return None
    k.test()
    ops, cases, at = g.live(), [], emit.layout(g)
    for n in range(6):
        state, inputs, check = k.case(1 + n, 100 + n, (0, 0.5, 1)[n % 3])
        out = run(g, state, inputs, 1 + n, ops)
        assert check(out)
        cases.append({"turns": 1 + n, "in": [w for v in state + inputs for w in v], "out": [None if q is ANY else w for (v, _, _), ws in zip(g.carried, out) for w, q in zip(ws, v.r)]})
    cases = {"words": at[4] * g.lanes, "cases": cases}
    name = "k_" + hashlib.sha256(json.dumps([spec, ids, feed, plan], sort_keys=True).encode()).hexdigest()[:10]
    head = f"{'+'.join(ids)} on {e.name}, planned for {core}"
    if can_run:
        plain = emit.Writer(g, name).text(True, head)
        assert native.wrong(plain, cases) == 0, "the assembled kernel is wrong"
        assert e.one == 1 or not native.traps(plain, cases), "a double leaves the normal range"
        spoilt = dict(cases, cases=[dict(c, **{"in": [w ^ 1 for w in c["in"]]}) for c in cases["cases"]])
        assert native.wrong(plain, spoilt), "the test sees nothing"
    os.makedirs(directory, exist_ok=True)
    base = os.path.join(directory, label)
    text = emit.Writer(g, name).text(False, head)
    open(base + ".s", "w").write(text.replace("#@ code", f"#@ state {label}.state\n#@ code", 1))
    if plain:
        open(base + ".plain", "w").write(emit.Writer(g, name).text(True, head))
    words = cases["cases"][0]["in"]
    open(base + ".state", "wb").write(struct.pack(f"<{len(words)}Q", *words))
    json.dump(cases, open(base + ".cases.json", "w"))
    n = emit.counts(g)
    json.dump(dict(engine=spec, name=e.name, isa=e.isa, formula=ids, feed=feed, core=core, late=late, plan=plan, counts=n, copies=e.copies, aside={str(j): str(x) for j, x in k.sc["lam"].items()},
                   bounds={c: [emit.pipe_bound(n, c, g.lanes), emit.path_bound(g, c)] for c in emit.CORES if e.runs_on(c)}), open(base + ".json", "w"))
    return label


def rounds_for(prog, slots):
    """The numbers of rounds that are tried: the least that the products and their depth allow, and one more."""
    k = len(prog.products)
    return [k] if slots == 1 else list(range(-(-k // slots), k + 1))


def main():
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("engine"), a.add_argument("formula")
    a.add_argument("--core", default="icx"), a.add_argument("--out", default="out"), a.add_argument("--label")
    a.add_argument("--rounds", type=int, nargs="*"), a.add_argument("--loads", type=int, nargs="*", default=[1, 0], help="moves by loads (1), permutations (0) or both (2)")
    a.add_argument("--mad", type=int, nargs="*", default=[1]), a.add_argument("--late", type=float, nargs="*", default=[0.3])
    a.add_argument("--steps", type=int, default=8000), a.add_argument("--seeds", type=int, default=2), a.add_argument("--keep", type=int, default=2)
    a.add_argument("--feed", default="{}"), a.add_argument("--jobs", type=int, default=4)
    o = a.parse_args()
    ids, feed = o.formula.split("+"), json.loads(o.feed)
    e, prog = engine(o.engine), Program(ids, feed)
    prog.check(e.p)
    pl = Planner(prog, e, o.core)
    rounds = o.rounds or list(islice((r for r in rounds_for(prog, e.slots) if pl.first(r, 1, 1)), 2))
    jobs = [(o.engine, ids, feed, o.core, r, l, m, t, o.steps, s, o.seeds) for r in rounds for l in (o.loads if e.slots > 1 else [1]) for m in o.mad for t in o.late for s in range(o.seeds)]
    with Pool(o.jobs) as pool:
        found = sorted((x for r in pool.map(one, jobs, 1) for x in r), key=lambda x: x[0])
    kept, seen = 0, set()
    for c, p, l, late, q in found:
        if (p, l) in seen:
            continue
        seen.add((p, l))
        label = f"{o.label or o.formula + '.' + e.name}.{o.core}.{kept}"
        if write(o.engine, ids, feed, o.core, q, late, o.out, label):
            print(label, "rounds", q["rounds"], "loads", q["loads"], "pipes %.1f path %.1f" % (p, l))
            kept += 1
            if kept == o.keep:
                break


if __name__ == "__main__":
    main()
