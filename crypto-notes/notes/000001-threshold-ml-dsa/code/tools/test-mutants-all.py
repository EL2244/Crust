#!/usr/bin/env python3
"""test-mutants-all.py [run] [CRATE...]  tests the reports of test-mutants.py against the tree.

A report is a file in the folder runs of a crate whose first line is its command. Each must hold for the source as it is, and each row of
tests/mutants.tsv, mutants-random.tsv, mutants-laws.tsv, mutants-laws-long.tsv and lean.tsv must have the verdict that is due in one report of its crate (a drawn row may also fail
to compile). With run, the command of each report
first runs again on the rows whose lines do not hold. CRATE is a folder under code/, or ../commonware/NAME. The exit code is 1 if a report
does not hold or a row has no such line."""
import collections
import concurrent.futures
import os
import re
import subprocess
import sys
from pathlib import Path

code = Path(__file__).resolve().parents[1]
again, chosen = sys.argv[1:2] == ["run"], [x for x in sys.argv[1:] if x != "run"]
lists = [x for top in (code, code.parent / "commonware") for name in ("mutants.tsv", "mutants-random.tsv", "mutants-laws.tsv", "mutants-laws-long.tsv", "lean.tsv") for x in top.glob("**/tests/" + name) if "target" not in x.parts]
crates = sorted({x.parents[1] for x in lists if not chosen or os.path.relpath(x.parents[1], code) in chosen})
if not crates or set(chosen) - {os.path.relpath(x, code) for x in crates}:
    sys.exit(__doc__)
reports = [(x, x.read_text().splitlines()) for crate in crates for x in sorted(crate.glob("runs/*.txt"))]
reports = [(x, lines) for x, lines in reports if lines and re.match(r"# .*python3 tools/test-mutants\.py ", lines[0])]


def holds(report):
    if again:
        subprocess.run(report[1][0][2:] + " --missing", shell=True, cwd=code, check=False)  # the next call judges
    return subprocess.run(report[1][0][2:] + " --check", shell=True, cwd=code, capture_output=True).returncode == 0


# The first call of cargo installs the pinned compiler, which calls side by side would race for.
subprocess.run(["cargo", "-V"], cwd=code, capture_output=True, check=True)
with concurrent.futures.ThreadPoolExecutor(1 if again else os.cpu_count()) as pool:
    held = list(pool.map(holds, reports))
verdicts, failed, total, drawn = collections.defaultdict(set), 0, collections.Counter(), collections.Counter()
for (path, lines), ok in zip(reports, held):
    if not ok:
        failed = 1
        print(os.path.relpath(path, code), "does not hold")
        continue
    name = re.search(r"--list (\S+)", lines[0])
    for x in [x.split("\t") for x in path.read_text().splitlines() if not x.startswith("#")]:
        verdicts[path.parents[1], name[1] if name else "mutants.tsv", x[0]].add(x[1])
for path in sorted(x for x in lists if x.parents[1] in crates):
    rows = [x.split("\t") for x in path.read_text().splitlines() if x and not x.startswith("#")]
    due = {x[0]: "survives" if x[5:6] == ["none"] else "caught" for x in reversed(rows)}
    left = [x for x in due if not {due[x], *["does not compile"] * ("random" in path.name)} & verdicts[path.parents[1], path.name, x]]
    total.update(lists=1, rows=len(due), left=len(left))
    if "random" in path.name:
        found = {x[0]: verdicts[path.parents[1], path.name, x[0]] for x in rows}
        drawn.update("none" if x[5:6] == ["none"] else "added" if x[6:7] == ["added"] else "caught" if "caught" in found[x[0]] else "unbuilt" for x in rows)
    if left:
        failed = 1
        print(os.path.relpath(path, code), len(left), "of", len(due), "rows have no line with the verdict that is due:", *sorted(left)[:8])
print("%d of %d reports hold; %d of %d rows in %d lists have the verdict that is due" % (sum(held), len(held), total["rows"] - total["left"], total["rows"], total["lists"]))
if not failed:
    print("%d rows are chosen and %d drawn: " % (total["rows"] - drawn.total(), drawn.total()), end="")
    print("%(unbuilt)d do not compile, %(none)d are marked none, %(added)d are marked added, and older tests catch %(caught)d" % drawn)
sys.exit(failed)
