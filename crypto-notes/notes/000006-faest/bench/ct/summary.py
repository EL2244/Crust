#!/usr/bin/env python3
"""summary.py [OUT...]: joins the timing runs in these folders of run.sh into results/, and prints the table of README.md."""
import csv, glob, os, statistics, subprocess, sys

here = os.path.dirname(os.path.abspath(__file__))
read = lambda path: list(csv.DictReader(open(path)))


def write(name, rows):
    with open(f"{here}/results/{name}", "w") as file:
        out = csv.DictWriter(file, rows[0], lineterminator="\n")
        out.writeheader(), out.writerows(rows)


if sys.argv[1:]:
    cells, differences = [], []
    for path in (path for out in sys.argv[1:] for path in sorted(glob.glob(out + "/*/cells.csv"))):
        cells += read(path)
        differences += [{"processor": cells[-1]["processor"]} | r for r in read(os.path.dirname(path) + "/differences.csv")]
    if not cells:
        sys.exit("no cells.csv in these folders")
    write("cells.csv", cells), write("differences.csv", differences or [{"processor": ""}])
    subprocess.run([f"{here}/../../../../tools/ct/table.py", f"{here}/results/cells.csv"], stdout=open(f"{here}/results/table.md", "w"), check=True)

rows = [r for r in read(here + "/results/cells.csv") if r["lib"] != "control"]
group = lambda r: ("ML-KEM" if r["set"] == "mlkem" else "primitives" if r["set"] in ("core", "gcm") else
                   "rounds" if r["set"] == "potluck" or r["op"] == "keygen" else "signer" if r["op"].startswith("sign") else
                   "long" if r["op"] in ("prove", "check", "wide") else "MPC commands")
groups = "primitives", "ML-KEM", "rounds", "MPC commands", "long", "signer"
short = lambda v: f"{v:.2g}" if v < 10 else f"{v:,.0f}"
print("| processor | pass, differ, noisy | " + " | ".join(groups) + " |\n|---|--:" + "|--:" * len(groups) + "|")
for processor in dict.fromkeys(r["processor"] for r in rows):
    own = [r for r in rows if r["processor"] == processor]
    counts = [sum(r["verdict"].startswith(v) for r in own) for v in ("pass", ("differs", "open"), "noisy")]
    limits = [[float(r["limit_shift"]) for r in own if group(r) == g and r["verdict"] != "noisy"] for g in groups]
    cells = [f"{short(statistics.median(x))}, {short(max(x))}" if x else "" for x in limits]
    print(f"| {processor} | {', '.join(map(str, counts))} | " + " | ".join(cells) + " |")
