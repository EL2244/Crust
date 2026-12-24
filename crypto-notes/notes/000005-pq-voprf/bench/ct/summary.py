#!/usr/bin/env python3
"""summary.py collect OUT...   results/ct/cells.csv and flags.csv from runs of time.sh (further=OUT for that group), and their record timing.txt.
                            A case that was noisy or not settled may be run again; a difference stays.
summary.py [check]          the tables of README.md; check compares them, and fails if a case lacks a row or a control misbehaves"""
import csv, gzip, os, re, statistics, subprocess, sys

os.chdir(os.path.dirname(os.path.abspath(__file__)) + "/../..")
COLUMNS = ("processor lib set op switch counter verdict runs cycles limit_shift limit_late limit_scatter limit_single finer finer_limit finer_z "
           "finer_flag classes figures flags processes calls step null_sd null_max welch_max").split()
FIGURES = "cls history figure estimate error z flag repeat repeat_error note".split()
SIZES = ("under 5,000 cycles", 5e3), ("to 50,000", 5e4), ("to 1,000,000", 1e6), ("longer", 1e99)
UNTIMED = "api_(?!mixed|near)|app_(?!near)|x86_|nizk_|keygen_|client_|server_|load_|leak_|ok_|#"
key = lambda r: tuple(r[k] for k in COLUMNS[:6])
read = lambda f: list(csv.DictReader(f))
short = lambda v: f"{v:.2g}" if v < 10 else f"{v:,.0f}"
planted = lambda r: r["op"].startswith("leak_") or r["lib"] == "control" and r["op"] != "clean"


def collect(runs):
    cells, flags = {}, {}
    for group, _, out in (x.rpartition("=") for x in runs):
        figures = read(gzip.open(out + "/figures.csv.gz", "rt"))
        for r in read(open(out + "/cells.csv")):
            cell, r["switch"] = ".".join(key(r)[1:5]), "+".join(x for x in (r["switch"], group) if x not in ("", "none")) or "none"
            old = cells.setdefault(key(r), dict(r, runs=0))
            rank = lambda x: (x["verdict"] != "differs", x["verdict"] in ("open", "noisy"), float(x["limit_shift"]))
            if not old["runs"] or rank(r) < rank(old) and not planted(r):
                old.update(r)
                flags[key(r)] = [x for x in figures if x["flag"] and x["cell"] == cell and not planted(r)]
            old["runs"] += 1
    with open("results/ct/cells.csv", "w") as f, open("results/ct/flags.csv", "w") as g:
        csv.writer(f, lineterminator="\n").writerows([COLUMNS] + [[r[k] for k in COLUMNS] for r in cells.values()])
        csv.writer(g, lineterminator="\n").writerows([COLUMNS[:6] + FIGURES] + [list(k) + [x[c] for c in FIGURES] for k, v in flags.items() for x in v])
    text, wrong = tables()
    subprocess.run([sys.executable, "../../tools/check/record.py", "write", "timing", "results/ct/timing.txt", "FAIL" if wrong else "PASS", "Cargo.toml", "Cargo.lock",
                    "rust-toolchain.toml", "code", "!code/*/tests/*", "!code/wasm/*", "results/ct/cells.csv", "results/ct/flags.csv", "results/ct/ssbd.csv"],
                   input="Collected from runs on the processors of machines.csv. The verdict is on the controls and on missing rows.\n\n" + "\n".join(text), text=True, check=True)


def tables():
    cells, flags = read(open("results/ct/cells.csv")), read(open("results/ct/flags.csv"))
    ours = [r for r in cells if r["lib"] != "control" and not r["op"].startswith(("leak_", "ok_"))]
    run = lambda r: r["processor"] + ", SSBD" * ("SSBD" in r["switch"]) + ", core cycles" * (r["counter"] != "constant rate") + ", further classes" * ("further" in r["switch"])
    limits = "| processor | passed | " + " | ".join(s for s, _ in SIZES) + " |\n|---" + "|--:" * 5 + "|\n"
    differ = "| processor | cases that differ | a class | random secrets | one input | not settled |\n|---|---|--:|--:|--:|---|\n"
    for p in dict.fromkeys(map(run, ours)):
        of = [r for r in ours if run(r) == p]
        sizes = [[float(r["limit_shift"]) for r in of if a <= float(r["cycles"]) < b and r["verdict"] != "noisy"] for (_, a), (_, b) in zip([(0, 0), *SIZES], SIZES)]
        if "further" not in p:
            limits += f"| {p} | {sum(r['verdict'].startswith('pass') for r in of)} of {len(of)} | " + " | ".join(v and f"{short(statistics.median(v))}, {short(max(v))}" or "" for v in sizes) + " |\n"
        names = lambda passed, differs: " ".join(sorted({r["op"] for r in of if (r["verdict"][:4] == "pass", r["verdict"] == "differs") == (passed, differs)}))
        stands = [(x["figure"], abs(float(x["estimate"])), float(r["cycles"])) for r in of for x in flags if key(x) == key(r) and x["flag"] == "stands"]
        stands += [("deviation", float(r["finer"]), float(r["cycles"])) for r in of if r["finer_flag"] == "stands"]
        most = lambda *kinds: (v := [x[1:] for x in stands if x[0] in kinds]) and f"{short(max(v)[0])}, {100 * max(a / b for a, b in v):.1g}%" or ""
        if names(False, True) or names(False, False):
            differ += f"| {p} | {names(False, True)} | {most('median', 'mean90')} | {most('deviation')} | {most('outlier')} | {names(False, False)} |\n"
    wrong = [f"{run(r)} {r['op']}: {r['verdict']}" for r in cells if r not in ours and r["verdict"][:4] != ("diff" if planted(r) else "pass")]
    timed = {l.split()[0] for l in open("tools/ct/marks.list") if not re.match(UNTIMED, l)}
    for p in {r["processor"] for r in cells}:
        have = {r["op"] for r in cells if run(r) == p and r["set"] not in ("base", "whole")}
        apps = {op for op in timed if "Apple" in p and re.match("ap[ip]_|pw_|tok_", op)}
        wrong += [f"{p}: no row for {op}" for op in sorted(timed - apps - have | {"clean", "branch", "leak_branch", "leak_once", "leak_index"} - have)]
        wrong += [f"{p}: no rows at the base level"] * (not re.match("Apple|Neoverse", p) and not any(run(r) == p and r["set"] == "base" for r in ours))
    return (limits, differ), wrong


if sys.argv[1:2] == ["collect"]:
    collect(sys.argv[2:])
else:
    text, wrong = tables()
    if sys.argv[1:] == ["check"]:
        wrong += ["README.md lacks a table"] * any(t not in open("bench/ct/README.md").read() for t in text)
    else:
        print(*text, sep="\n")
    sys.exit("\n".join(wrong) or 0)
