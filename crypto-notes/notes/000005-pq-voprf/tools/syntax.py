#!/usr/bin/env python3
"""syntax.py [list] [MODULES]: runs Syntax.lean on these modules of lean/ and what they import, or on all, before anything is built. It reads those under Sylvanite and Challenge."""
import collections, functools, os, pathlib, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
os.chdir(pathlib.Path(__file__).resolve().parent.parent / "lean")
sys.setrecursionlimit(100000)
env = dict(l.split("=", 1) for l in subprocess.run(["../tools/lk", "env", "env"], capture_output=True, text=True, check=True).stdout.splitlines() if "=" in l)
env["LEAN_PATH"] = ":".join(p for p in env["LEAN_PATH"].split(":") if not p.startswith(os.getcwd() + "/.lake/build"))
run = lambda *a: subprocess.run(["lean", "--tstack=1000000", "--run", "../tools/Syntax.lean", *a], env=env, stdout=subprocess.PIPE, text=True)
files = {str(p)[:-5].replace("/", "."): str(p) for d in ("Sylvanite", "Meta", "Challenge") for p in sorted(pathlib.Path(d).rglob("*.lean"))}
out = run("imports", *files.values())
if out.returncode:
    sys.exit(1)
imports = dict(zip(files, (l.split()[1:] for l in out.stdout.splitlines()), strict=True))
reach = functools.cache(lambda m: frozenset([m]).union(*map(reach, imports.get(m, []))))
args = [a for a in sys.argv[1:] if a != "list"]
if unknown := [a for a in args if a not in files]:
    sys.exit(f"syntax: no module {' '.join(unknown)}")
groups = collections.defaultdict(list)
for m in sorted(frozenset().union(*map(reach, args))) or files:
    if m.startswith(("Sylvanite.", "Challenge.")) and m in files:
        groups[frozenset(x for x in reach(m) if x not in files and not ("Mathlib" in reach(m) and x.startswith("Mathlib."))), frozenset(x for x in reach(m) if x.startswith("Meta."))].append(files[m])
# The commands of lean/Meta, whose files are pinned.
rules = lambda meta: [re.sub(r"\b\w+:(?=\w)", "", r) for m in sorted(meta)
                      for r in re.findall(r'^(?:elab|macro|syntax \(name := numeral\)) (".*?: (?:command|tactic|term))(?: =>|$)', open(files[m]).read(), re.M)]
jobs = [(sorted(libs), rules(meta), fs[i:i + 100]) for (libs, meta), fs in groups.items() for i in range(0, len(fs), 100)]
allow = "list" if "list" in sys.argv else "../tools/syntax.allow"
with ThreadPoolExecutor(int(os.environ.get("JOBS", 4))) as pool:
    done = list(pool.map(lambda j: run(allow, *j[0], "--", *j[1], "--", *j[2]), jobs))
print(*(d.stdout for d in done), sep="", end="")
sys.exit(any(d.returncode for d in done))
