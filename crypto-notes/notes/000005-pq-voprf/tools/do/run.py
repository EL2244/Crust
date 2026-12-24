#!/usr/bin/env python3
"""run.py [PATTERN]: tests the elaborator that Aeneas puts in place of Lean's for `do` blocks of type Result.

1. Aeneas's own tests of it pass. The library does not import them, since Lean 4.34 words one warning differently.
2. Each such block in Gen, TCB, Spec, Witness and Challenge is the same term, up to a proof, when Lean's elaborator reads it
   (Twice.lean). In Gen, where all blocks have this type, they are also counted.
run.py selftest: both steps must refuse an elaborator that swaps the branches of an if.
"""
import functools
import os
import re
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LEAN, W, LK = ROOT / "lean", ROOT / "target/do", ROOT / "tools/lk"
LIB = LEAN / ".lake/aeneas"
out = lambda *a: subprocess.run(a, check=True, stdout=subprocess.PIPE, text=True).stdout
module = lambda p: ".".join(p.relative_to(LEAN).with_suffix("").parts)


@functools.cache
def aeneas(m):
    """The module imports Aeneas's library, directly or not."""
    p = LEAN.joinpath(*m.split(".")).with_suffix(".lean")
    return any(map(aeneas, re.findall(r"^import (\S+)", p.read_text(), re.M))) if p.exists() else m.startswith("Aeneas")


def lean(name, text, path, *flags):
    """Lean's exit code and messages for this text."""
    (W / f"{name}.lean").write_text(text)
    r = subprocess.run([ROOT / "tools/jail", W, "--", "lean", "--tstack=1000000", "-R", W, *flags, W / f"{name}.lean"], cwd=LEAN,
                       env=dict(os.environ, LEAN_PATH=path, LEAN_NUM_THREADS="1"), capture_output=True, text=True)
    return r.returncode, r.stdout + r.stderr


def check(files, path):
    """The faults found, and the number of blocks read twice."""
    tests = re.sub(r"(?<=Variable name `)(\w+)(?=`)(\S+ is not explicitly referenced\.\n)\n(The binding .*)",
                   lambda m: f"{m[1]}{m[2]}\nHint: {m[3]} Alternatively, prefix the name with `_` to silence this warning:\n  [apply] _{m[1]}",
                   (LIB / "Aeneas/Do/Tests.lean").read_text())
    rc, log = lean("Tests", tests, path)
    bad = [f"Aeneas/Do/Tests.lean\n{log[:2000]}"] * bool(rc)
    rc, log = lean("Twice", (HERE / "Twice.lean").read_text(), path, "-o", W / "Twice.olean")
    if rc:
        sys.exit(log)

    def one(p):
        rc, log = lean(module(p).replace(".", "_"), "import Twice " + p.read_text(), f"{W}:{path}",
                       "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-Dlinter.all=false")
        n = len(set(re.findall(r":(\d+:\d+): warning: read twice", log)))
        missed = p.is_relative_to(LEAN / "Sylvanite/Gen") and n != len(re.findall(r":= do$", p.read_text(), re.M))
        return n, [f"{module(p)}: {n} blocks read twice\n" + re.sub(r".*warning.*\n", "", log)[:2000]] * bool(rc or missed)

    with ThreadPoolExecutor(int(os.environ.get("JOBS", 4))) as pool:
        seen = list(pool.map(one, files))
    return bad + [b for _, bs in seen for b in bs], sum(n for n, _ in seen)


def main():
    test, pattern = sys.argv[1:] == ["selftest"], "".join(sys.argv[1:])
    shutil.rmtree(W, ignore_errors=True)
    W.mkdir(parents=True)
    files = [p for d in ("Sylvanite/Gen", "Sylvanite/TCB", "Sylvanite/Spec", "Sylvanite/Witness", "Challenge") for p in sorted((LEAN / d).rglob("*.lean"))
             if re.search(r"\bdo\b", p.read_text()) and aeneas(module(p)) and re.search("Gen.Zq$" if test else pattern, module(p))]
    out(LK, "build", *map(module, files))
    files.sort(key=lambda p: -p.stat().st_size)
    path = out(LK, "env", "printenv", "LEAN_PATH").strip()
    os.environ["PATH"] = out(LK, "env", "printenv", "PATH").strip()
    if test:
        built = LIB / ".lake/build/lib/lean"
        shutil.copytree(built, W / "lib", copy_function=os.symlink)
        for p in (W / "lib/Aeneas/Do").glob("Elab.*"):
            p.unlink()
        path = f"{W}/lib:{path}"
        (W / "Aeneas/Do").mkdir(parents=True)
        wrong = (LIB / "Aeneas/Do/Elab.lean").read_text().replace("mkIteExpr propExpr thenExpr result", "mkIteExpr propExpr result thenExpr")
        if lean("Aeneas/Do/Elab", wrong, path, "-o", W / "lib/Aeneas/Do/Elab.olean")[0]:
            sys.exit("do: selftest: the planted elaborator does not build")
        shutil.rmtree(W / "Aeneas")
        sys.exit(0 if sum("error" in b for b in check(files, path)[0]) == 2 else "do: selftest: a wrong elaborator was accepted")
    bad, n = check(files, path)
    print(*bad, f"do: {n} blocks in {len(files)} modules read twice, {len(bad)} faults", sep="\n")
    sys.exit(bool(bad or not n))


main()
