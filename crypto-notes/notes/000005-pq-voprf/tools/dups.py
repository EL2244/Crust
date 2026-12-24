#!/usr/bin/env python3
"""dups.py: refuses names that two Lean files declare with different statements, which cannot be imported together."""
import os
import pathlib
import re
import sys

DECL = (r"^(?:@\[[^\]]*\]\s*)?(?:(?:noncomputable|protected|nonrec|partial|unsafe|scoped|local) +)*"
        r"(namespace|section|mutual|end|theorem|lemma|def|abbrev|axiom|opaque|structure|inductive|class|instance)\b[ \t]*(?:\(priority := \w+\) *)?([^\s({\[:]*)(?=(.*?)(?::=|\bwhere\b|\n\n|\Z))")
# One statement, written in two ways.
SAME = {"Sylvanite.Impl.deref_val", "Sylvanite.Comp.run_kernel", "Sylvanite.Sample.uniform_map_equiv"}
os.chdir(pathlib.Path(__file__).resolve().parent.parent)
rc, seen = 0, {}
for p in sorted(pathlib.Path("lean/Sylvanite").rglob("*.lean")):
    code, scope = re.sub(r"/-.*?-/|--[^\n]*", "", p.read_text(), flags=re.S), []
    # Constructors count as declarations.
    code = re.sub(r"^((?:noncomputable )?inductive (\S+)[^\n]*(?:\n[ |][^\n]*)*)",
                  lambda m: m[1] + "".join(f"\n\ndef {m[2]}.{c} :=" for c in re.findall(r"\n *\| (\w+)", m[1])), code, flags=re.M)
    for kw, name, rest in re.findall(DECL, code, re.M | re.S):
        if kw in ("namespace", "section", "mutual"):
            scope.append(name if kw == "namespace" else "")
        elif kw == "end":
            scope = scope[:-1]
        elif name:
            full = name[7:] if name.startswith("_root_.") else ".".join([s for s in scope if s] + [name])
            # Lean accepts two theorems with one name and one statement.
            here = (str(p), " ".join(rest.split()) if kw in ("theorem", "lemma") else str(p))
            first = seen.setdefault(full, here)
            if first[0] != here[0] and first[1] != here[1] and full not in SAME:
                print(f"{p}: {full} is also declared in {first[0]}")
                rc = 1
sys.exit(rc)
