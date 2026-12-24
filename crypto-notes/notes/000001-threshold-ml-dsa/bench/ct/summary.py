#!/usr/bin/env python3
"""summary.py: the tables of README.md, from results/*/*.csv. Controls and runs on another clock are left out."""
import csv, glob, os, re, statistics as st
R = os.path.dirname(os.path.abspath(__file__)) + "/results"
CORES = "cascade-lake ice-lake sapphire-rapids emerald-rapids granite-rapids zen-2 zen-3 zen-4 zen-5 neoverse-n1 neoverse-v1 neoverse-v2 apple-m2".split()
call = lambda r: re.fullmatch(r"make|begin|c_\w+|(sign|assist|keygen|batch|join|leave)\d+", r["op"])
short = lambda x: f"{x:.2g}" if x < 10 else f"{x:,.0f}"


SSBD = "ice-lake emerald-rapids granite-rapids".split()  # where the calling programs set it


def cell(core, name, keep=lambda r: True, switch=lambda core: "none"):
    path = f"{R}/{core}/{name}.csv"
    rows = [r for r in (csv.DictReader(open(path)) if os.path.exists(path) else []) if keep(r) and r["switch"] == switch(core) and r["counter"] == "constant rate"
            and r["lib"] != "control" and r["set"] not in ("planted", "plain") and not r["op"].startswith("control")]
    judged = [r for r in rows if r["verdict"].startswith(("pass", "differs"))]
    if not judged:
        return "", ""
    limits = [x for r in judged if (x := float(r["limit_shift"])) < float("inf")]
    differ = sum(r["verdict"] == "differs" for r in rows)
    return f"{len(judged) - differ}; {differ}; {len(rows) - len(judged)}", f"{short(st.median(limits))}; {short(max(limits))}"


both = lambda switch: [("machine", lambda r: not call(r), switch), ("machine", call, switch)]
for head, columns in [("binaries: procedures, calls", both(lambda core: "SSBD" if core in SSBD else "none")),
                      ("binaries without SSBD: procedures, calls", both(lambda core: core in SSBD and "none")),
                      ("binaries with SSBD on the other cores: procedures, calls", both(lambda core: core not in SSBD and "SSBD")),
                      ("crates, and crates for x86-64-v3", [("crates",), ("crates-v3",)])]:
    print(f"\n{head}: pass; differ; undecided | median; largest limit in cycles")
    for core in CORES:
        cells = [x for c in columns for x in cell(core, *c)]
        if any(cells):
            print("|", core.replace("-", " ").title(), "|", " | ".join(cells), "|")

print("\npointer probe on whole calls, runs that touched the line (calls): no SSBD | SSBD | trained, no SSBD | trained, SSBD; then procedures")
aim = {(r["core"], r["switch"], r["training"], r["kind"]): r for r in csv.DictReader(open(R + "/machine-aim.csv")) if r["set"] == "all"}
for kind in "call", "procedure":
    for core in CORES:
        rows = [aim.get((core, switch, training, kind)) for training in ("none", "trained") for switch in ("none", "SSBD")]
        if any(rows):
            print("|", core.replace("-", " ").title(), "|", " | ".join(f"{int(r['touched']):,} of {int(r['runs']):,} ({r['operations_touched']})" if r else "" for r in rows), "|")
