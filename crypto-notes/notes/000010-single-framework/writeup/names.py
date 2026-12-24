"""The Lean names in the text are results or definitions; lean/claims.txt lists the results printed by Claims.lean and Evidence.lean."""
import glob, re, sys

read = lambda *patterns: "".join(open(f, encoding="utf8").read() for p in patterns for f in glob.glob(p))
shown = lambda f: re.findall(r"^#guard_msgs in #check (\S+)", read(f"lean/{f}.lean"), re.M)
rows = [l.split() for l in read("lean/claims.txt").split("\n") if l.startswith(("claim ", "witness "))]
faults = [f"in claims.txt or in {f}.lean, and not both: {n}" for f in ("Claims", "Evidence")
          for n in sorted(set(shown(f)) ^ {n for r in rows if r[1] == f for n in r[2:]})]
printed = shown("Claims") + shown("Evidence")

source = read("lean/Base/*.lean", "lean/Frm/*.lean")
defined = lambda n: re.search(r"^(noncomputable )?(def|structure|abbrev|class|inductive) ([\w.]*\.)?" + re.escape(n.split(".")[-1]) + r"(?!\w)", source, re.M)
names = {n.replace("\\_", "_") for n in re.findall(r"\\lean\{([^}]*)\}", read("writeup/*.tex"))}
names |= set(re.findall(r"`([A-Z]\w*\.[\w.']+|[a-z]\w*_[\w']+)`", read("SOUNDNESS.md", "README.md")))
for n in sorted(names - {"Frm", "Comp", "propext", "Classical.choice", "Quot.sound"}):
    if "/" not in n and not n.endswith((".lean", ".md", ".lock")) and not any(c == n or c.endswith("." + n) for c in printed) and not defined(n):
        faults.append(f"not a result or a definition: {n}")
print(*faults, f"{len(names)} names in the text, {len(printed)} results", sep="\n")
sys.exit(bool(faults))
