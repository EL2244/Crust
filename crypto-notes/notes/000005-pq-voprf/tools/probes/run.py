#!/usr/bin/env python3
"""run.py [--check] [PATTERN]: tests Charon and Aeneas against rustc, one small program for each construct.

A probe is a block "//# NAME" of a file *.rs here: a crate with "pub fn p() -> u32". Translated with the flags of extract.py and run in
Lean, p must return what rustc's build returns, or both must panic. A probe that the tools translate and that gives another result must
be refused by a check of the tree (translate.sh, raw.py, the list of tested models) when it stands as code/core.
The file "refused" names the probes without the same result, and what refuses each; --check fails if it is stale.
run.py selftest: a changed constant in Aeneas's output must show.
"""

import os
import re
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
sys.dont_write_bytecode = True
from extract import AENEAS, BIN, CHARON, ROOT

W, JAIL, JOBS = ROOT / "target/probes", ROOT / "tools/jail", int(os.environ.get("JOBS", min(8, os.cpu_count())))
USE = "use alloc::boxed::Box;\nuse alloc::vec;\nuse alloc::vec::Vec;\n"
LIB = "#![no_std]\n#![forbid(unsafe_code)]\nextern crate alloc;\n" + USE
sh = lambda *a, **k: subprocess.run(list(map(str, a)), capture_output=True, text=True, errors="replace", **k)


def must(*cmd, **kw):
    if (r := sh(*cmd, **kw)).returncode:
        sys.exit(f"probes: refused: {' '.join(map(str, cmd))[:200]}\n{(r.stdout + r.stderr)[-3000:]}")
    return r.stdout


def rust(probes):
    """What each probe returns, which must be the same with and without optimization."""
    (W / "main.rs").write_text("extern crate alloc;\n" + "".join(f"mod {n} {{\n{USE}{t.replace('crate::', f'crate::{n}::')}}}\n" for n, t in probes.items())
                               + "fn main() { std::panic::set_hook(Box::new(|_| {}));\n"
                               + "".join(f'println!("{n} {{:?}}", std::panic::catch_unwind({n}::p).ok());\n' for n in probes) + "}\n")
    seen = set()
    for level in "03":
        must("rustc", "--edition=2024", "-Awarnings", "-Coverflow-checks=on", f"-Copt-level={level}", W / "main.rs", "-o", W / "main", cwd=ROOT)
        seen.add(must(JAIL, "--", W / "main"))
    if len(seen) != 1:
        sys.exit("probes: refused: the results depend on the optimization level")
    return dict(l.split() for l in seen.pop().splitlines())


def translate(name, text):
    """Aeneas's text for the probe, or the tool that refuses it."""
    (d := W / name / "src").mkdir(parents=True)
    (d / "lib.rs").write_text(LIB + text)
    if sh(BIN / "charon", *CHARON, "--dest-file", "crate.llbc", "--", "--crate-type=lib", "-Zallow-features=", f"--crate-name=probe_{name}",
          "--edition=2024", "-Awarnings", "src/lib.rs", cwd=d.parent).returncode:
        return "Charon"
    r = sh(BIN / "aeneas", "crate.llbc", *(a for a in AENEAS if a != "-split-files"), cwd=d.parent)
    if r.returncode or re.search(r"\[.{0,6}Error", r.stdout + r.stderr):
        return "Aeneas"
    lean = next(d.parent.glob("*.lean")).read_text()
    return "no-model" if re.search(r"^axiom ", lean, re.M) else lean


def lean(texts, path):
    """The results of the translations, run in one file; "Lean" for those with an error. Like Gen, the file has no noncomputable section."""
    text, lines = "import Aeneas\nattribute [-instance] optionCoe\n", {}
    for n, t in texts.items():
        start = text.count("\n")
        text += ("section\n" + t.partition("import Aeneas\n")[2].replace("noncomputable section", "")
                 + f'\n#eval IO.println (match probe_{n}.p.match with | .ok v => s!"{n} Some({{v.val}})" | _ => "{n} None")\nend\n')
        lines[n] = range(start + 1, text.count("\n") + 1)
    (file := W / f"{n}-{len(texts)}.lean").write_text(text)
    r = sh(JAIL, "--", "lean", "--tstack=400000", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DmaxErrors=100000", file,
           cwd=ROOT / "lean", env=dict(os.environ, LEAN_PATH=path, LEAN_NUM_THREADS="1"))
    errors, got = set(map(int, re.findall(r"\.lean:(\d+):\d+: error", r.stdout))), dict(re.findall(r"^(\w+) (None|Some\(\d+\))$", r.stdout, re.M))
    return {n: got[n] if n in got and not errors & set(lines[n]) else "Lean" for n in texts}


def refuser(name, text):
    """The first check that refuses the probe as code/core, in a tree that holds nothing else."""
    t = W / name / "tree"
    for d in ("tools", "code/core/src", "lean/.lake", "lean/Sylvanite/TCB"):
        (t / d).mkdir(parents=True)
    for p in [*(p for p in (ROOT / "tools").iterdir() if p.is_file()), *ROOT.glob("lean/la*.*"), *map(ROOT.joinpath, (
            "lean/lean-toolchain", "Cargo.toml", "rust-toolchain.toml", "code/core/Cargo.toml"))]:
        shutil.copy(p, t / p.relative_to(ROOT))
    for d in ("code/ct", "lean/Sylvanite/TCB/Model"):
        shutil.copytree(ROOT / d, t / d)
    (t / "tools/verified-crates").write_text("core\n")
    (t / "code/core/src/lib.rs").write_text(LIB + text)
    models = "tools/lk env lean --run ../tools/Models.lean ../tools/models.allow Sylvanite.Gen $(cd lean; find Sylvanite/Gen -name '*.lean' | sed 's/.lean$//; s|/|.|g')"
    for check, cmd, says in (("translate.sh", "tools/translate.sh", "translate: refused: "), ("raw.py", "tools/raw.py", "raw: refused"), ("Models.lean", models, "not tested: ")):
        r = sh("bash", "-c", cmd, cwd=t, env=dict(os.environ, LAKE_CACHE_DIR=str(t / "cache"), LEAN_NUM_THREADS="1"))
        if r.returncode:
            if says not in r.stdout + r.stderr:
                sys.exit(f"probes: refused: {check} failed on {name}\n{(r.stdout + r.stderr)[-3000:]}")
            return check
    return None


def main():
    args = [a for a in sys.argv[1:] if a not in ("--check", "selftest")]
    pattern = "^names_clash$" if "selftest" in sys.argv else "|".join(args)
    blocks = [b for p in sorted(HERE.glob("*.rs")) for b in re.findall(r"^//# (\w+)\n(.*?)(?=^//# |\Z)", p.read_text(), re.S | re.M)]
    assert len(dict(blocks)) == len(blocks), "two probes have one name"
    probes = {n: t for n, t in blocks if re.search(pattern, n)}
    if not probes:
        sys.exit(f"probes: none matches {pattern}")
    shutil.rmtree(W, ignore_errors=True)
    W.mkdir(parents=True)
    path = must(ROOT / "tools/lk", "env", "printenv", "LEAN_PATH").strip()
    with ThreadPoolExecutor(JOBS) as pool:
        want = pool.submit(rust, probes)
        made = dict(zip(probes, pool.map(translate, probes, probes.values())))
        if "selftest" in sys.argv:
            made = {n: t.replace("1000#u32", "1001#u32") for n, t in made.items()}
        texts = {n: t for n, t in made.items() if "\n" in t}
        got = made | {n: v for r in pool.map(lambda k: lean(dict(list(texts.items())[k::JOBS]), path), range(min(JOBS, len(texts)))) for n, v in r.items()}
        got |= {n: v for r in pool.map(lambda n: lean({n: texts[n]}, path), [n for n in texts if got[n] == "Lean"]) for n, v in r.items()}  # again, alone
        want = want.result()
        ran = lambda n: re.match("None|Some", got[n])
        differ = [n for n in probes if ran(n) and got[n] != want[n]]
        by = dict(zip(differ, pool.map(refuser, differ, map(probes.get, differ))))
    bad = [f"{n}: rustc gives {want[n]}, Lean {got[n]}, and no check refuses it" for n in differ if not by[n]]
    if "selftest" in sys.argv:
        open(os.environ.get("PLANTS", os.devnull), "a").write("probes\n" * len(bad))
        sys.exit(None if bad else "probes: selftest: a planted fault was not seen")
    listed = "".join(f"{n} {got[n]}\n" for n in probes if not ran(n)) + "".join(f"{n} differs, {by[n]}\n" for n in differ)
    print(f"probes: {len(probes)} run: {sum(got[n] == want[n] for n in probes)} the same, {len(differ)} different, the others refused by Charon, Aeneas or Lean or without a model")
    kept = "".join(l for l in (HERE / "refused").read_text().splitlines(True) if re.search(pattern, l.split()[0]))
    if "--check" in sys.argv and listed != kept:
        bad.append("tools/probes/refused is stale: run tools/probes/run.py\n" + "\n".join(sorted(set(listed.split("\n")) ^ set(kept.split("\n")))))
    if bad:
        sys.exit("\n".join("probes: refused: " + b for b in bad))
    if not args and "--check" not in sys.argv:
        (HERE / "refused").write_text(listed)


main()
