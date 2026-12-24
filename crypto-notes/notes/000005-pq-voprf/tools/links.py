#!/usr/bin/env python3
"""links.py [update]: checks, before anything is built, that Cargo links what the other checks read.
Each package of the tree is code/NAME, named sylvanite-NAME (code/sylvanite: sylvanite), with its code under src/; the others come from
crates.io, in the versions of Cargo.lock. The files that are trusted by reading are pinned in tools/trusted.sha256, no other file of the
repository can change what names or symbols mean, and rustc is the pinned one. Cargo's settings outside the repository are not read."""
import hashlib
import json
import re
import subprocess
import sys
import tomllib
from pathlib import Path

from extract import only_code

ROOT = Path(__file__).resolve().parent.parent
PINS = ROOT / "tools/trusted.sha256"
TRUSTED = ["Cargo.toml", "rust-toolchain*", ".cargo/**/*", "lean-toolchain", "lean/lean-toolchain", "lean/lake*", "references/lake*", "references/lean-toolchain", "lean/Meta/**/*", "code/ct/**/*", "code/sylvanite/Cargo.toml", "code/sylvanite/src/**/*",
           "code/wasm/build.sh", "code/wasm/Cargo.toml", "code/wasm/src/**/*", "code/wasm/js/*.json", "code/wasm/js/src/**/*", "lean/Second/**/*", "lean/Sylvanite/TCB/Ct/Prim.lean", "tools/translate.py", "tools/cosim/cases/**/*",
           "lean/Sylvanite/Gen/Shipped.lean", "lean/Sylvanite/Gen/T/Perm.lean", "lean/Sylvanite/Gen/T/Hasher.lean"]
LINKING = (r"\b(no_mangle|export_name|link_section|link_name|linkage|global_asm|naked\w*|panic_handler|alloc_error_handler|global_allocator|include\w*|macro_rules)\b"
           r"|#\s*!?\s*\[[^]]*\b(feature\s*\(|(link|lang|path)\s*[(=])|\bextern\s+crate\s+(?!(alloc|std);)")
mode, bad = "".join(sys.argv[1:]), []
now = {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for g in TRUSTED for p in sorted(ROOT.glob(g)) if p.is_file()}
if mode == "update":
    PINS.write_text("".join(f"{h}  {f}\n" for f, h in now.items()))
old = dict(l.split()[::-1] for l in PINS.read_text().splitlines())
bad += [f"{f} is trusted by reading: read the change, then run tools/links.py update" for f in now if now[f] != old.get(f)]
bad += [f"{p}: changes the compiler or its flags" for g in ("code/**/.cargo", "code/**/rust-toolchain*") for p in ROOT.glob(g) if "node_modules" not in p.parts]
top = subprocess.run(["git", "rev-parse", "--show-toplevel"], cwd=ROOT, capture_output=True, text=True).stdout.strip() or ROOT
bad += [f"{p / '.cargo'}: changes the compiler or its flags" for p in ROOT.parents if p.is_relative_to(top) and (p / ".cargo").exists()]
bad += [f"{p}: a symbolic link can show each tool another file" for p in ROOT.glob("code/*/src/**/*") if p.is_symlink()]
bad += [f"{f} is missing" for f in old.keys() - now.keys()]
if bad:
    sys.exit("\n".join("links: refused: " + b for b in bad))

pin = tomllib.loads((ROOT / "tools/pins.toml").read_text())["rust"]["commit"]
bad += ["rustc is not that of tools/pins.toml"] * (f"\ncommit-hash: {pin}\n" not in subprocess.run(["rustc", "-vV"], cwd=ROOT, stdout=subprocess.PIPE, text=True, check=True).stdout)
meta = json.loads(subprocess.run(["cargo", "metadata", "-q", "--format-version=1", "--all-features", *["--locked"] * (mode != "update")], cwd=ROOT, stdout=subprocess.PIPE, check=True).stdout)
for p in meta["packages"]:
    at, libs = Path(p["manifest_path"]).parent, {t["name"] for t in p["targets"] if not set(t["kind"]) & {"bin", "test", "example", "bench", "custom-build"}}
    if p["source"]:
        if p["source"] != "registry+https://github.com/rust-lang/crates.io-index" or any(re.fullmatch(r"sylvanite.*|core|alloc|std", n) for n in libs):
            bad.append(f"{p['name']} is not a plain package of crates.io")
        continue
    if at.parent != ROOT / "code" or p["name"] != ("sylvanite-" + at.name).replace("sylvanite-sylvanite", "sylvanite") or p["links"]:
        bad.append(f"{p['name']} in {at}: a package of the tree is code/NAME, named sylvanite-NAME")
    bad += [f"{p['name']}: {t['name']} must use edition 2024, in which the checks read its source" for t in p["targets"] if t["edition"] != "2024"]
    for t in p["targets"]:
        kind, src = t["kind"][0], Path(t["src_path"]).resolve()
        if not {"custom-build": src == ROOT / "code/ct/build.rs", "bin": src.is_relative_to(at / "src"), "proc-macro": False, "test": True, "example": True,
                "bench": True}.get(kind, src == at / "src/lib.rs" and t["name"] == p["name"].replace("-", "_")):
            bad.append(f"{p['name']}: {kind} {t['name']} in {src}")
    bad += [f"{p['name']}: dependency {d['name']} is renamed" for d in p["dependencies"] if d["rename"]]
    # ct_models/run.py reads code/ct, and subset.rs the verified crates. Programs choose their allocator.
    for f in sorted((at / "src").rglob("*")) if at.name not in ["ct", *(ROOT / "tools/verified-crates").read_text().split()] else []:
        if f.is_file() and str(f.relative_to(ROOT)) not in now:
            code = only_code(f)
            code = code.replace("#[global_allocator]", "") if f.parent.name == "bin" else code
            bad += [f"{f.relative_to(ROOT)}: {m[0]}: only a pinned file may change what is linked" for m in re.finditer(LINKING, code)]
for b in bad:
    print("links: refused:", b)
sys.exit(bool(bad))
