#!/usr/bin/env python3
"""sweep.py screen|deepen|write|table|work DIR [options]: plans for all formulas of races.py on all engines.
With --list the searches are only listed, and any number of "work DIR" take them. screen: a short search for every formula. deepen: a longer one for the best formulas of each family. write: kernels for the best plans. table: the costs of the best plan of each formula.
Plans gather in DIR/plans.jsonl, one line a search; a search that is there is not repeated."""
import argparse
import hashlib
import json
import os
import re
import time
import traceback
from multiprocessing import Pool
import gen
import races
from engines import engine
from plan import Planner
from program import Program


def search(job):
    key, args = job
    try:
        return key, gen.one(args)
    except Exception:
        traceback.print_exc()
        return key, []


def rounds(job):
    spec, ids, feed, core = job
    e, prog = engine(spec), Program(ids.split("+"), feed)
    pl = Planner(prog, e, core)
    least = next(r for r in gen.rounds_for(prog, e.slots) if pl.first(r, 1, 1))
    return job[:2], [least, least + 1][:1 + (e.slots > 1 and least < pl.k)]


def put(job):
    try:
        for plan in job[1]:
            if gen.write(*plan):
                return plan[7]
    except Exception:
        traceback.print_exc()


def main():
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("what"), a.add_argument("dir"), a.add_argument("--engines", default="^p"), a.add_argument("--families", default=".")
    a.add_argument("--cores", nargs="*", default=["icx", "zen3", "zen4", "zen5"]), a.add_argument("--steps", type=int), a.add_argument("--within", type=float, default=1.35)
    a.add_argument("--list", action="store_true"), a.add_argument("--minutes", type=float, default=20), a.add_argument("--share", default="0/1")
    a.add_argument("--source", nargs="*", help="only the plans of these searches count"), a.add_argument("--by", help="deepen: the core whose screening chooses the formulas")
    a.add_argument("--rounds", type=int, default=1, help="2: one round more than the least is tried too"), a.add_argument("--loads", type=int, nargs="*", default=[2])
    a.add_argument("--set", default="DOUBLINGS"), a.add_argument("--keep", type=int, default=1), a.add_argument("--seeds", type=int, default=2)
    o = a.parse_args()
    os.makedirs(o.dir + "/taken", exist_ok=True)
    path = o.dir + "/plans.jsonl"
    if o.what == "work":
        start, (i, n) = time.time(), map(int, o.share.split("/"))
        for job in json.load(open(o.dir + "/jobs.json"))[i::n]:
            if time.time() - start > 60 * o.minutes:
                break
            try:
                os.mkdir(o.dir + "/taken/" + hashlib.sha256(json.dumps(job[0]).encode()).hexdigest()[:16])
            except FileExistsError:
                continue
            key, plans = search(job)
            open(path, "a").write(json.dumps(dict(key, plans=plans[:3])) + "\n")
        return
    have = [json.loads(l) for l in open(path)] if os.path.exists(path) else []
    forms = getattr(races, o.set)
    cells = [(name, core, specs[core[0] == "z"]) for name, specs in races.ENGINES.items() if re.search(o.engines, name) for core in o.cores if engine(specs[core[0] == "z"]).runs_on(core)
             and core in ("icx", "zen5" if "512" in name else "zen3" if "avx2" in name else "zen4")]      # plans for Zen: by Zen 5 at 512 bits, Zen 3 for AVX2, else Zen 4
    best = {}                                       # (engine, core, family): {formula: plans, cheapest first}
    for x in have:
        n = next((t[2] for t in forms.get(x["family"], ()) if t[0] == x["formula"]), None)
        if n and races.ENGINES.get(x["engine"], ("", ""))[x["core"][0] == "z"] == x["spec"] and x["what"] in (o.source or [x["what"]]):
            best.setdefault((x["engine"], x["core"], x["family"]), {}).setdefault(x["formula"], []).extend([p[0] / n] + p[1:] for p in x["plans"])
    for d in best.values():
        for v in d.values():
            v.sort(key=lambda p: p[0])
    top = lambda name, core: min((v[0][0] for k, d in best.items() if k[:2] == (name, core) for v in d.values() if v), default=0)
    n = len(os.sched_getaffinity(0))
    if o.what == "table":
        for (name, core, family), d in sorted(best.items()):
            print(name, core, family, " ".join(f"{f}:{v[0][0]:.0f}/{v[0][1]:.0f}/{v[0][2]:.0f}" for f, v in sorted(d.items(), key=lambda x: x[1][0][0] if x[1] else 9e9) if v))
        return
    if o.what == "write":
        can, jobs = "avx512ifma" in open("/proc/cpuinfo").read(), []
        for name, core, spec in cells:
            for family in forms:
                d = best.get((name, core, family), {})
                plans = sorted(((p, f) for f, v in d.items() for p in v), key=lambda x: x[0][0])
                if plans and re.search(o.families, family) and plans[0][0][0] <= o.within * top(name, core):
                    feed = {t[0]: t[1] for t in forms[family]}
                    kinds = list({(f, p[4]["loads"], p[4]["rounds"]): 0 for p, f in plans})[:o.keep]         # further kernels differ in formula, moves or rounds
                    for i, kind in enumerate(kinds):
                        label = f"{name}.{family}.{core}.{i}"
                        if not os.path.exists(f"{o.dir}/{core}/{label}.s"):
                            mine = [(p, f) for p, f in plans if (f, p[4]["loads"], p[4]["rounds"]) == kind] + plans * (i == 0)
                            jobs.append((label, [(spec, f.split("+"), feed[f], core, p[4], p[3], f"{o.dir}/{core}", label, can) for p, f in mine[:8]]))
        with Pool(n) as pool:
            for job, r in zip(jobs, pool.imap(put, jobs)):
                print(job[0], "written" if r else "NOT written", flush=True)
        return
    todo = []
    for name, core, spec in cells:
        slots = engine(spec).slots
        for family, members in forms.items():
            if races.fits(family, slots) and re.search(o.families, family):
                d = best.get((name, o.by or core, family), {})
                if o.what == "deepen" and d:
                    rank = sorted((v[0][0], f) for f, v in d.items() if v)
                    members = [m for m in members if any(m[0] == f and c <= 1.03 * rank[0][0] and c <= o.within * top(name, o.by or core) for c, f in rank[:2])]
                todo += [(name, core, spec, slots, family, f, feed) for f, feed, _ in members]
    done = {(x["engine"], x["core"], x["spec"], x["formula"], x["rounds"], x["loads"], x["steps"], x["seed"]) for x in have}
    with Pool(n) as pool:
        many = dict(pool.map(rounds, list({(t[2], t[5]): (t[2], t[5], t[6], t[1]) for t in todo}.values())))
        jobs = []
        for name, core, spec, slots, family, f, feed in todo:
            k = len(Program(f.split("+"), feed).products)
            steps = (o.steps or (7000 if o.what == "screen" else 24000)) * max(1, round(k / 8))
            for r in many[spec, f][:o.rounds]:
                for loads in (1,) if slots == 1 else o.loads:
                    seeds = 1 if o.what == "screen" else o.seeds
                    for seed in range(seeds):
                        key = dict(what=o.what, engine=name, core=core, spec=spec, family=family, formula=f, rounds=r, loads=loads, steps=steps, seed=seed)
                        if (name, core, spec, f, r, loads, steps, seed) not in done:
                            jobs.append((key, (spec, f.split("+"), feed, core, r, loads, 1, 0.3, steps, seed, seeds) + (1,) * (o.what == "screen")))
        jobs.sort(key=lambda j: (j[0]["core"], -j[0]["steps"]))
        print(len(jobs), "searches", flush=True)
        if o.list:                                  # for workers that come and go: work takes them one by one
            json.dump(jobs, open(o.dir + "/jobs.json", "w"))
            return
        for i, (key, plans) in enumerate(pool.imap_unordered(search, jobs)):
            open(path, "a").write(json.dumps(dict(key, plans=plans[:3])) + "\n")
            if i % 50 == 0:
                print(i, flush=True)


if __name__ == "__main__":
    main()
