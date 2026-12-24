#!/usr/bin/env python3
"""key.py WORKSPACE CRATE WORD...: a hash of what a run of all.sh reads: the words, the tools, and the crate with all that it depends on.
With tests as the first word, the same for check.sh CRATE, which reads the tests too and no Valgrind."""
import hashlib, json, os, re, shutil, subprocess, sys, tomllib
from pathlib import Path

code, (space, crate, *words) = Path(__file__).resolve().parents[3], sys.argv[1:]
said = lambda *a: subprocess.run(a, cwd=space, capture_output=True, text=True, check=True).stdout
tree = sorted(set(said("cargo", "tree", "--locked", "-p", crate, "--all-features", "--prefix", "none", "--no-dedupe", "--format", "{p}").splitlines()))
files = {code / x for x in ("ct.sh", "tools/altered.py", ".cargo/config.toml", "rust-toolchain.toml", "common/ct/runs/all.sh", "common/ct/runs/key.py")} | set(code.glob("common/ct/*.py"))
tests = words[:1] == ["tests"]
if tests:
    files |= {code / "check.sh", code / "tools/wiping.py", Path(space, "Cargo.toml").resolve(), *code.glob("prototypes/graupel-acyclic/*.patch")}
    files |= {x.resolve() for x in (Path(space, "rustfmt.toml"), Path(space, ".cargo/config.toml")) if x.exists()}
else:
    for tool in Path(shutil.which("valgrind")).resolve().parents[1].glob("libexec/valgrind/memcheck-*"):  # its code, which two builds share
        words.append(hashlib.sha256(said("objdump", "-s", "-j", ".text", tool).partition("Contents")[2].encode()).hexdigest())
left = {"target"} | (set() if tests else {"tests", "benches"})
stored = lambda x: any(at.name == "runs" and (at.parent / "Cargo.toml").exists() for at in x.parents)  # outputs of a crate
kept = lambda x, top: x.is_file() and x.name != "README.md" and not re.fullmatch(r"(mutants.*|faults)\.tsv", x.name) and not left & set(x.relative_to(top).parts) and not stored(x)
todo, seen = [Path(x) for line in tree for x in re.findall(r"\((/[^)]*)\)", line)] + [code / "common/harness"], set()
while todo:
    if (place := todo.pop().resolve()) in seen or not place.exists() or code.is_relative_to(place):
        continue
    seen.add(place)
    if place.suffix == ".rs" and re.search(r"(?m)^\s*(pub )?mod \w+;", place.read_text()):
        todo.append(place.parent)
    for file in [place] if place.is_file() else [x for x in place.rglob("*") if kept(x, place) and (tests or x.suffix != ".md")]:
        files.add(file)
        if file.suffix in (".rs", ".toml"):  # files that a crate takes by path
            todo += [at / x for x in re.findall(r'"(?:{})?/?((?:\.\./)+\w[\w./-]*)"', file.read_text()) for at in (file.parent, file.parent / "inline", place)]
            todo += [place / x for x in re.findall(r'"(?:{})?/?((?:\.\./)+[\w./-]*){', file.read_text()) if tests]  # a path that a test completes
        if tests and file.suffix in (".rs", ".py"):  # a file named from code/ or the note
            todo += [at / x for x in re.findall(r'"(\w[\w.-]*/[\w./-]*\w)"', file.read_text()) for at in (code, code.parent) if (at / x).is_file()]
named = "".join(x.read_text() for x in files if x.suffix in (".rs", ".py"))
files = {x for x in files if x.parent.name != "specs" or x.suffix != ".md" or x.stem in named}  # no test reads a page that it does not name
manifest = tomllib.loads(Path(space, "Cargo.toml").read_text())
key = hashlib.sha256(json.dumps([words, said("rustc", "-V"), [re.sub(r" \(.*", "", x) for x in tree], manifest.get("profile"), manifest["workspace"].get("dependencies"),
                                 sorted(x for x in os.environ.items() if x[0].startswith("CT_") and x[0] not in ("CT_TARGET_DIR", "CT_KEEP"))]).encode())
for file in sorted(files, key=lambda x: os.path.relpath(x, code)):
    key.update(hashlib.sha256(os.path.relpath(file, code).encode() + file.read_bytes()).digest())
print(key.hexdigest()[:24])
