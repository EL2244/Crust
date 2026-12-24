#!/usr/bin/env python3
"""mutants.py CRATE TOP [--auto N] [--jobs J] [--seed S] [--keep DIR] [--list FILE] [--rows]  tests the proofs on a crate by changing its source.

TOP is the Lean module that must fail, such as Refine.Rime.Main. CRATE:MODULE translates one further translation alone. Mutants come from mutants.tsv or FILE in the crate's folder (rows of id,
file under src, old text, new text, and kill or pass, split by tabs; the old text must stand once in the file, and \\n stands for a new line) and,
with --auto, from N seeded edits of comparisons, constants, operators and checks in the translated files. Each mutant
is translated, and TOP is built on it. The verdicts are killed (a proof fails), survived, void (the compiler, the
translators or Lean refuse the code itself) and same (the Lean text does not change). Two controls must pass: the tree
itself and a changed comment. A listed row marked kill must end as killed or stopped, and a seeded edit may also end as
void or same. The exit code is 1 if a verdict is not the expected one.

lean/ties must be built first. LEAN_TIES names that folder if it lies elsewhere, and LEAN_BUILD may name a program that
takes a folder and a module in place of lake build, and prints "- MODULE" for each failure ("- !MODULE" where a proof ran
out of time or memory, which gives the verdict stopped). With --keep, nothing is built: each translation is left in DIR/ID,
with the verdict kept, for a build elsewhere. --rows prints the mutants as JSON and runs none."""
import argparse
import atexit
import concurrent.futures
import json
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import tomllib
from pathlib import Path

ap = argparse.ArgumentParser()
ap.add_argument("crate")
ap.add_argument("top")
ap.add_argument("--auto", type=int, default=0)
ap.add_argument("--jobs", type=int, default=2)
ap.add_argument("--seed", type=int, default=1)
ap.add_argument("--keep")
ap.add_argument("--list", default="mutants.tsv")
ap.add_argument("--rows", action="store_true")
a = ap.parse_args()
CODE = Path(__file__).resolve().parent.parent
TIES = Path(os.environ.get("LEAN_TIES", CODE.parent / "lean" / "ties")).resolve()
# Cargo obeys .cargo/config.toml in each folder above a build, so the work lies where no other user can write.
CACHE = Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache") / "threshold-ml-dsa"
CACHE.mkdir(parents=True, exist_ok=True)
WORK = Path(tempfile.mkdtemp(prefix="mutants-", dir=os.environ.get("TRANSLATE_WORK") or CACHE))
atexit.register(shutil.rmtree, WORK, ignore_errors=True)
SPACES = [x for x in (CODE, CODE.parent / "commonware") if x.exists()]
found = [(x, p.parent) for x in SPACES for p in x.rglob("translate.toml") if "target" not in p.parts]
SPACE, crate = next((x, p.parent) for x, p in ((x, f / "Cargo.toml") for x, f in found) if tomllib.loads(p.read_text())["package"]["name"] == a.crate.partition(":")[0])
lib = tomllib.loads((crate / "Cargo.toml").read_text()).get("lib", {}).get("path", "src/lib.rs")
source = Path(os.path.normpath(crate / lib)).parent.relative_to(SPACE)
toml = tomllib.loads((crate / "translate.toml").read_text())
modules = [toml["module"]] + [m["module"] for m in toml.get("more", [])]
EDITS = [(" < ", " <= "), (" <= ", " < "), (" > ", " >= "), (" >= ", " > "), (" == ", " != "), (" != ", " == "),
         (r" \+ ", " - "), (" - ", " + "), (" && ", " || "), (r" \|\| ", " && "), (" & ", " | "), (r" \^ ", " | "),
         (" << ", " >> "), (r"\b0\.\.", "1.."), (r"\btrue\b", "false"), (r"\bfalse\b", "true"), ("wrapping_add", "wrapping_sub"),
         (r"(?<![\w.\"])(\d+)(?![\w.\"])", lambda m: str(int(m[1]) + 1)), (r"\bif (?!let )(.+) \{$", r"if false && (\1) {"),
         (r"^(\s*)([\w.:]+\(.*\);)$", r"\1// \2"), (r'b"(\w)', r'b"_\1')]
SKIPPED = r"\s*(//|#|(pub(\(\w+\))? )?(use|mod|fn|const fn|struct|enum|type|trait) |impl)"


def rows():
    """Each row is an id, a file, a line number, the old and the new text, and the expected verdict."""
    out, listed = [], crate / a.list
    if a.list != "mutants.tsv" and not listed.exists():
        sys.exit(f"no file {listed}")
    for line in listed.read_text().splitlines() if listed.exists() else []:
        if line.strip() and not line.startswith("#"):
            i, f, old, new, want = line.replace("\\n", "\n").split("\t")
            if want not in ("kill", "pass"):
                sys.exit(f"{i}: the mark {want!r} is neither kill nor pass")
            text = (SPACE / source / f).read_text()
            if text.count(old) != 1:
                sys.exit(f"{i}: the old text stands {text.count(old)} times in {f}")
            out.append((i, f, text[: text.index(old)].count("\n") + 1, old, new, want))
    generated = [p for m in modules if a.crate.partition(":")[2] in ("", m) for p in (TIES / "Rust" / m).rglob("*.lean")]
    places = []
    named = {x for p in generated for x in re.findall(rf"Source: '{source}/([^']+)'", p.read_text())}
    # A file that a prepare script writes lies in the copy alone.
    for f in sorted(x for x in named if (SPACE / source / x).exists()):
        lines = (SPACE / source / f).read_text().split("#[cfg(test)]\nmod tests {")[0].splitlines()
        for n, line in enumerate(lines, 1):
            if not re.match(SKIPPED, line):
                places += [(f, n, line, re.sub(p, r, line, count=1)) for p, r in EDITS if re.search(p, line.split("//")[0])]
    random.Random(a.seed).shuffle(places)
    return out + [(f"auto-{k}", *place, "kill") for k, place in enumerate(places[: a.auto])]


def build(work):
    """Builds TOP on the copy, and gives the modules that fail, or None if the build passes."""
    ties = work / "lean" / "ties"
    command = [os.environ["LEAN_BUILD"], str(ties), a.top] if "LEAN_BUILD" in os.environ else ["lake", "build", a.top]
    done = subprocess.run(command, cwd=ties, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    return re.findall(r"(?m)^- (\S+)$", done.stdout) if done.returncode else None


def judge(row):
    i, f, n, old, new, want = row
    work = WORK / i / "notes" / "note"  # the project names the standards and Aeneas's library by relative paths, and commonware a crate
    work.mkdir(parents=True)
    for x in [TIES.parents[3] / "tools", *TIES.parents[2].glob("*-standards"), *TIES.parents[2].glob("000002-*")]:
        (WORK / i / x.relative_to(TIES.parents[3])).symlink_to(x)
    for x in SPACES:
        shutil.copytree(x, work / x.name, ignore=shutil.ignore_patterns("target"))
    copied = [TIES / "Rust" / m for m in modules] + [TIES / ".lake" / "build"] * ("LEAN_BUILD" not in os.environ and not a.keep)
    for x in copied:
        shutil.copytree(x, work / "lean" / x.relative_to(TIES.parent), symlinks=True)
    (work / "lean" / "ties" / ".lake").mkdir(exist_ok=True)
    for x in [*TIES.parent.iterdir(), *TIES.iterdir(), *(TIES / "Rust").iterdir(), *TIES.glob(".lake/package*")]:
        if not (work / "lean" / x.relative_to(TIES.parent)).exists():
            (work / "lean" / x.relative_to(TIES.parent)).symlink_to(x)
    if f:
        path = work / SPACE.name / source / f
        lines = path.read_text().split("\n")
        path.write_text("\n".join(lines[: n - 1] + ["\n".join(lines[n - 1 :]).replace(old, new, 1)]))
    env = dict(os.environ, LEAN_TIES=str(work / "lean" / "ties"), TRANSLATE_WORK=str(WORK / f"build-{threading.get_ident()}"))  # a thread keeps its built libraries
    done = subprocess.run(["bash", "translate.sh", a.crate], cwd=work / "code", env=env, capture_output=True, text=True)
    if done.returncode:
        verdict, why = "void", done.stderr.strip().split("\n")[0][:100]
    elif f and all(x.endswith(" 0 changed") for x in done.stdout.strip().split("\n")):
        verdict, why = "same", ""
    elif a.keep:
        for m in modules:
            shutil.copytree(work / "lean" / "ties" / "Rust" / m, Path(a.keep) / i / "Rust" / m, dirs_exist_ok=True)
        verdict, why = "kept", want
    elif (failed := build(work)) is None:
        verdict, why = "survived", ""
    else:
        verdict = "void" if not failed or any(x.startswith("Rust.") for x in failed) else "killed"
        verdict, why = "stopped" if failed and all(x.startswith("!") for x in failed) else verdict, " ".join(failed[:3])
    shutil.rmtree(WORK / i)
    return row, verdict, why


if a.rows:
    sys.exit(print(json.dumps([(i, os.path.normpath(Path(SPACE.name) / source / f), *more) for i, f, *more in rows()])))
top = (SPACE / source / "lib.rs").read_text().split("\n")[0]
controls = [("control-tree", "", 0, "", "", "pass"), ("control-comment", "lib.rs", 1, top, top + " ", "pass")]
wrong, counts, chosen = 0, {}, rows()
if not chosen:
    sys.exit("no mutant to run")
with concurrent.futures.ThreadPoolExecutor(a.jobs) as pool:
    for (i, f, n, old, new, want), verdict, why in pool.map(judge, controls + chosen):
        idle = ("void", "same") if i.startswith("auto-") else ()
        bad = verdict not in (("killed", "stopped", "kept", *idle) if want == "kill" else ("survived", "same", "kept"))
        wrong += bad
        counts[verdict] = counts.get(verdict, 0) + (not i.startswith("control"))
        print(f"{'WRONG ' * bad}{i} {verdict} {f}:{n} [{' '.join(old.split())[:60]}] -> [{' '.join(new.split())[:60]}] {why}", flush=True)
print("mutants", " ".join(f"{k} {v}" for k, v in sorted(counts.items())), "wrong", wrong)
sys.exit(bool(wrong))
