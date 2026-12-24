#!/usr/bin/env python3
r"""check.py [final | accept NAME...]: holds the paper to the tree. Refuses unknown Lean names, files and values, and
numbers typed by hand or marked as quoted (\ext) with no citation beside them. Lists as marks claims without exactly one theorem and the statements and files that changed since the
text was last read against them (read.lock); final refuses these too, and accept records a reading (all: every name)."""
import json, re, sys
import repo
from repo import HERE, ROOT, CLAIMS, uses, expand, resolve

mode, *args = sys.argv[1:] or ["draft"]
if mode not in ("draft", "final", "accept"): sys.exit(__doc__)
bad, marks, now = (HERE / "gen/failed.txt").read_text().splitlines(), [], {}
values = json.loads((HERE / "gen/values.json").read_text())
for macro in ("lean", "leanthm"):
    for at, names in uses(macro):
        for n in (n for x in names.split(",") for n in expand(x.strip())):
            if len(resolve(n)) != 1: bad.append(f"{at}: {n} resolves to {resolve(n)[:3]}")
            elif macro == "leanthm": now[resolve(n)[0]] = repo.digest(n)
stated = [n for _, n in uses("begin{claimthm}")]
marks += [f"claim {n}: {stated.count(n)} theorems in the paper" for n in {*CLAIMS, *stated} if stated.count(n) != (n in CLAIMS)]
now |= {c["name"]: c["lock"] for c in CLAIMS.values()}
bad += [f"{at}: no file {f}" for m, d in (("leanfile", repo.LEAN), ("repofile", ROOT)) for at, f in uses(m) if not (d / f).exists()]
now |= {f: repo.sha((repo.LEAN / f).read_text()) for _, f in uses("leanfile") if (repo.LEAN / f).is_file()}
bad += [f"{at}: no value {k}" for at, k in uses("val") if "??" in str(values.get(k, "??"))]

bad += [f"{p}:{i}: \\ext without \\cite" for p, t in repo.sources().items() for i, l in enumerate(t.split("\n"), 1) if "\\ext{" in l and "\\cite" not in l]
bad += [f"{at}: no section {n} in SPEC.md" for at, n in uses("specsec") if f"# {n} " not in (HERE / "SPEC.md").read_text()]

skip = (r"\\(val|ext|lit|specsec|lean\w*|repofile|cite|[cC]?ref|eqref|label|input|url|href|begin|end|[hv]space|setlength|multicolumn|cmidrule|documentclass)"
        r"\*?(\[[^\]]*\]|\([^)]*\))*(\{[^{}]*\})+(\[[^\]]*\])?|\\begin\{tikzpicture\}.*?\\end\{tikzpicture\}|[\d.]+\s*(pt|em|ex|cm|mm|in|\\\w*width)\b"
        r"|(RFC|FIPS|Lean|Section|Theorem|Thm\.|Lemma|Figure|Fig\.|Table|Def\.)[~ ]\d[\d.-]*|[A-Za-z]+(-[A-Za-z]+)*-?\d[\w-]*|0x[0-9a-f]+")
for p, t in repo.sources().items():
    t = re.sub(skip, lambda m: "\n" * m[0].count("\n"), re.sub(r"\\begin\{tikzpicture\}.*?\\end\{tikzpicture\}", "", t, flags=re.S), flags=re.S)
    bad += [f"{p}: {m[0]} is typed by hand: use \\val, \\ext or \\lit" for m in re.finditer(r"\d+\.\d+|\d\d+", t)]

lock = HERE / "read.lock"
read = dict(l.split() for l in lock.read_text().splitlines()) if lock.exists() else {}
if mode == "accept":
    bad += [f"accept: nothing is named {a}" for a in args if a != "all" and not any(a in (n, n.split(".")[-1]) for n in now)]
    read = {n: now[n] if "all" in args or n in args or n.split(".")[-1] in args else read.get(n, "-") for n in sorted(now)}
    lock.write_text("".join(f"{n} {h}\n" for n, h in read.items()))
marks += [f"changed since read: {n}" for n in now if read.get(n) != now[n]]
print("\n".join(marks + bad + [f"paper: {len(marks)} marks, {len(bad)} faults"]))
sys.exit(bool(bad) or mode == "final" and bool(marks))
