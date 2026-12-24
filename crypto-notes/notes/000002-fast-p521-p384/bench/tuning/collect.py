#!/usr/bin/env python3
"""collect.py OUT NAME...: the files of OUT from the folders OUT/NAME that run.sh wrote.  Rows of other processors stay."""
import collections, csv, os, statistics as st, sys

out, names = sys.argv[1], sys.argv[2:]
title = lambda n: n.replace("-", " ").title()
files = collections.defaultdict(list)
FORMS = {"measures": "copy no_addresses plain_loads no_drain no_fences no_room", "ahead": "copy no_ahead no_loads"}


def summary(name, folder):
    path = os.path.join(out, name, folder, "summary.csv")
    for r in csv.DictReader(open(path)) if os.path.exists(path) else ():
        if r["library"].startswith("small-") and int(r["processes"]) >= 3:
            r["backend"], r["form"] = r["library"][6:].split("__")
            yield r


for n in names:
    for folder in FORMS:
        rows = list(summary(n, folder))
        key = lambda r: (r["curve"], r["backend"], r["op"], r["scenario"])
        built = {key(r): float(r["cycles"]) for r in rows if r["form"] == "built"}
        by = collections.defaultdict(dict)
        for r in rows:
            if key(r) in built:
                by[key(r)][r["form"]] = f"{float(r['cycles']) / built[key(r)]:.4f}"
        forms = FORMS[folder].split()
        files[folder, "processor curve backend operation scenario built " + " ".join(forms)] += [[title(n), *k, round(built[k]), *(v.get(f, "") for f in forms)] for k, v in by.items()]
    files["portable", "processor curve operation backend form processes cycles error"] += [
        [title(n), r["curve"], r["op"], r["backend"], r["form"], r["processes"], r["cycles"], r["error"]] for r in summary(n, "portable")]
    on = {(r["curve"], r["backend"], r["op"]): r for r in summary(n, "ssbd-enabled")}
    files["ssbd", "processor curve backend operation bypass_enabled error bypass_disabled error ratio"] += [
        [title(n), *k, on[k]["cycles"], on[k]["error"], r["cycles"], r["error"], f"{float(r['cycles']) / float(on[k]['cycles']):.4f}"]
        for r in summary(n, "ssbd-disabled") if (k := (r["curve"], r["backend"], r["op"])) in on]
    path, rows = os.path.join(out, n, "wait", "rows.csv"), collections.defaultdict(list)
    for name, stores, kept, ns, slow in csv.reader(open(path)) if os.path.exists(path) else ():
        if int(kept) >= 300:
            rows["P-" + name[-6:-3], *name[4:-8].split("__"), stores].append((float(ns), float(slow)))
    files["wait", "processor curve backend form stores processes ns slow"] += [[title(n), *k, len(v), *(round(st.median(x), 3) for x in zip(*v))] for k, v in rows.items()]
for (name, head), rows in files.items():
    if rows:
        path, by = os.path.join(out, name + ".csv"), collections.defaultdict(list)
        for r in list(csv.reader(open(path)))[1:] if os.path.exists(path) else ():
            by[r[0]].append(r)
        for processor in dict.fromkeys(r[0] for r in rows):
            by[processor] = [r for r in rows if r[0] == processor]
        csv.writer(open(path, "w"), lineterminator="\n").writerows([head.split()] + sum(by.values(), []))
