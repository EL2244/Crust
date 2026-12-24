#!/usr/bin/env python3
"""sources.py [references | standards] [--print]: fails unless the Lean packages that Lake uses have the sources pinned in tools/pins.toml.
With references: the packages that references/ adds. With standards: the files of tools/standards.list but the manifest, where they lie."""
import hashlib
import json
import sys
import tomllib
from pathlib import Path

LEAN = Path(__file__).resolve().parent.parent / "lean"
load = lambda p: {x["name"]: x for x in json.loads(p.read_text())["packages"]} if p.exists() else {}
packages = load(LEAN / "lake-manifest.json") | load(LEAN / ".lake/package-overrides.json")
table = "sources"
if "references" in sys.argv:
    ref, table = LEAN.parent / "references", "reference-sources"
    ours, more = load(LEAN / "lake-manifest.json"), load(ref / "lake-manifest.json")
    if any(more.get(n, {"rev": None}).get("rev", "") != x.get("rev", "") for n, x in ours.items()) or (ref / ".lake/package-overrides.json").exists():
        sys.exit("sources: references/ does not take the packages of lean/")
    packages = {n: x for n, x in more.items() if n not in [*ours, "sylvanite"]}


def digest(top, files):
    h = hashlib.sha256()
    for p in sorted(files):
        h.update(f"{p.relative_to(top)}\0{hashlib.sha256(p.read_bytes()).hexdigest()}\n".encode())
    return h.hexdigest()


if "standards" in sys.argv:
    files = [LEAN.parent / l for l in (LEAN.parent / "tools/standards.list").read_text().split() if not l.endswith(".json")]
    h = digest(next(p.parent for p in files if p.name == "lakefile.toml"), files)
    if "--print" in sys.argv:
        sys.exit(print(f'standards = "{h}"'))
    sys.exit(h != tomllib.loads((LEAN.parent / "tools/pins.toml").read_text())["sources"]["standards"] and "sources: not as pinned: standards")
have = {}
for name, x in sorted(packages.items()):
    top = LEAN / x.get("dir", f".lake/packages/{name}")  # references/ keeps its packages there too
    top.is_dir() or sys.exit(f"sources: {top} is missing")
    have[name] = digest(top, (p for g in ("**/*.lean", "lakefile.toml", "lean-toolchain") for p in top.glob(g) if ".lake" not in p.relative_to(top).parts))
if "--print" in sys.argv:
    print("".join(f'{n} = "{h}"\n' for n, h in have.items()), end="")
elif have != (want := tomllib.loads((LEAN.parent / "tools/pins.toml").read_text())[table]):
    sys.exit(f"sources: not as pinned: {sorted(n for n in have.keys() | want.keys() if have.get(n) != want.get(n))}")
