#!/usr/bin/env python3
"""references.py [check | update | selftest]: the definitions under the claims against outside references (references/).

check     builds, and checks sources, syntax, axioms, names, holes in imported modules, a replay in the kernel
          and references/lock; then con-leche and nanoda check the theorems with all that they rest on (tools/lean of the repository)
update    rewrites the lock: a SHA-256 for each theorem with a comment, over its statement and all definitions under it
selftest  check; then each change of references/mutants must compile and break a proof here; then faults planted in references/,
          in tools/pins.toml and in the export must be refused
"""
import json, os, re, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from claims import EXE, ROOT, digest, sha

REF, LK = ROOT / "references", [ROOT / "tools/lk", "-d", "../references"]
JOBS = int(os.environ.get("JOBS", 4))
LIBRARIES = "Mathlib Batteries Aesop Qq Plausible ProofWidgets ImportGraph LeanSearchClient Cli Aeneas AeneasMeta VCVio ToMathlib PolyFun ToCslib Cslib"
MODS = sorted(".".join(p.relative_to(REF).with_suffix("").parts) for p in REF.glob("References/**/*.lean"))


def run(*cmd, **kw):
    r = subprocess.run(cmd, capture_output=True, text=True, **kw)
    return r.returncode, r.stdout, r.stderr


def need(what, *cmd, **kw):
    rc, out, err = run(*cmd, **kw)
    if rc:
        sys.exit("".join(re.findall(r"^(?!warning|info|trace|Note|✔|⚠|ℹ).+\n", out + err, re.M)[-40:]) + f"references: refused: {what}")
    return out


def build():
    need("source", ROOT / "tools/lint.py", cwd=ROOT)
    need("packages", ROOT / "tools/lk", "env", "true"); need("packages", *LK, "env", "true")
    need("packages", ROOT / "tools/sources.py", "references")
    # As tools/syntax.py: each file is parsed over the libraries that it imports, before it is built.
    text = {m: (REF / f"{m.replace('.', '/')}.lean").read_text() for m in MODS}
    libs = lambda m: {x for i in re.findall(r"^import (\S+)", text[m], re.M) for x in (libs(i) if i in text else [i])}
    need("build", *LK, "build", *set().union(*map(libs, MODS)))
    allow = REF / ".lake/syntax.allow"; allow.write_text((ROOT / "tools/syntax.allow").read_text() + (REF / "syntax.allow").read_text())
    parse = lambda m: need("syntax", *LK, "env", "lean", "--tstack=1000000", "--run", "../tools/Syntax.lean", allow, *libs(m), "--", "--", REF / f"{m.replace('.', '/')}.lean")
    with ThreadPoolExecutor(JOBS) as pool:
        list(pool.map(parse, MODS))
    need("build", *LK, "build")


def pinned(files="References/**/*"):
    return [(re.search(r"^namespace (\S+)", t, re.M)[1] + "." + n) for p in sorted(REF.glob(files + ".lean")) for t in [p.read_text()]
            for n in re.findall(r"-/\ntheorem (\S+)", re.sub(r"/-!.*?-/", "", t, flags=re.S))]


def lock():
    names = pinned()
    need("pins", ROOT / "tools/kernels.sh", "build", "pins")
    rows = [l.split("\t") for l in need("pins", *LK, "env", "bash", "-c", 'ulimit -s unlimited; exec "$@"', "pins", EXE, "env", *MODS, "--", *names).splitlines()]
    rows = [r for r in rows if r[0] in ("theorem", "def", "code", "data")]
    items = {r[1]: (r[0], r[2], sha(r[3]), r[4].split()) for r in rows}
    if len(items) != len(rows):
        sys.exit("references: refused: two constants print alike")
    return "".join(f"{n} {digest(items, [n])}\n" for n in names)


def kernels(*options):
    claims = REF / ".lake/claims.txt"
    claims.write_text(f"source ../lean\nlibrary {LIBRARIES}\n" + "".join(f"claim {m} * {' '.join(pinned(m.replace('.', '/')))}\n" for m in MODS))
    (REF / "basis.txt").exists() and sys.exit("references: refused: references/basis.txt could exempt a theorem from a kernel")
    env = os.environ | {"LEAN435": need("kernels", ROOT / "tools/kernels.sh", "release").strip(), "LK_GUARD": ""}
    return run(*LK, "env", "python3", ROOT / "../../tools/lean/check.py", "-C", REF, "--claims", claims, "kernels", *options, env=env)


def check():
    build()
    mods = need("axioms or names", *LK, "env", "lean", "--tstack=1000000", "--run", "../tools/References.lean", *MODS, "--", *pinned()).split()
    need("replay", *LK, "env", "xargs", "-n1", "-P", str(JOBS), "leanchecker", input="\n".join(mods), env=os.environ | {"LEAN_NUM_THREADS": "1"})
    if (now := lock()) != (old := (REF / "lock").read_text()):
        names = sorted({l.split()[0] for l in set(now.splitlines()) ^ set(old.splitlines())})
        sys.exit(f"changed, or a definition under it: {' '.join(names)}\nIf the change is meant, run tools/references.py update.\nreferences: refused: lock")
    rc, out, err = kernels(*(["--passed", os.environ["PASSED"] + "/references"] if os.environ.get("PASSED") else []))
    if rc:
        sys.exit(out[-2000:] + err[-2000:] + "references: refused: kernels")
    print(f"references: {len(now.splitlines())} theorems, {len(mods)} modules replayed, {out.split('kernels: ')[-1].strip()}")


def passes(file, path, old, new):
    """Whether the file compiles over the changed module, which lies beside links to the other compiled modules."""
    text = (ROOT / "lean/Sylvanite" / path).read_text()
    with tempfile.TemporaryDirectory() as w:
        shutil.copytree(ROOT / "lean/.lake/build/lib/lean/Sylvanite", f"{w}/Sylvanite", copy_function=os.symlink)
        src = Path(w, "Sylvanite", path); src.write_text(text.replace(old, new)); src.with_suffix(".olean").unlink()
        lean = lambda *a: run(*LK, "env", "bash", "-c", 'LEAN_PATH=$0:$LEAN_PATH exec lean -DautoImplicit=false "$@"', w, *a)[0]
        if text.count(old) != 1 or lean("-R", w, src, "-o", src.with_suffix(".olean")):
            sys.exit(f"references: selftest: {old!r} does not apply or does not compile")
        return not lean(REF / f"References/{file}.lean")


def selftest():
    check()
    jobs = [tuple(x.replace("\\n", "\n") for x in m) for m in re.findall(r"^@ (\S+) (\S+)\n- (.*)\n\+ (.*)", (REF / "mutants").read_text(), re.M)]
    len(jobs) == (REF / "mutants").read_text().count("\n@") or sys.exit("references: selftest: references/mutants is malformed")
    same = list({f: (f, p, old, old) for f, p, old, _ in jobs}.values())  # without a change, each file passes
    with ThreadPoolExecutor(JOBS) as pool:
        for j, ok in zip(jobs + same, pool.map(lambda j: passes(*j), jobs + same)):
            ok == (j in same) or sys.exit(f"references: selftest: {j}: {'accepted' if ok else 'refused'}")
    lwe, end = "references/References/Lwe.lean", "end References.Lwe"
    plants = [("packages", "tools/pins.toml", 'VCVio = "', 'VCVio = "0'),
              ("source", lwe, end, "theorem t : False := sorry\n" + end),
              ("source", lwe, end, "instance : LE Nat := ⟨fun _ _ => True⟩\n" + end),
              ("source", lwe, "import References.Oracle", "import\nReferences.Oracle"),
              ("source", lwe, end, "private def mlweAdv := 0\n" + end),
              ("source", lwe, "open Oracle", "open Oracle\nvariable [Fact False]"),
              ("source", lwe, end, "/- /-- x -/\ntheorem t : False -/\n" + end),
              ("syntax", lwe, end, "theorem t : eval% (1 + 1 : Nat) = 2 := rfl\n" + end),
              ("axioms or names", lwe, "import References.Oracle", "import References.Oracle\nimport VCVio.CryptoFoundations.GPVHashAndSign"),
              ("axioms or names", lwe, end, end + "\ndef Sylvanite.t := 0"),
              ("axioms or names", "references/References/Cbd.lean", end, "def mlweAdv := 0\n/-- x -/\ntheorem t : mlweAdv = 0 := rfl\n" + end),
              ("axioms or names", "references/References/Cbd.lean", end, "def decide := 0\n/-- x -/\ntheorem t : decide = 0 := rfl\n" + end),
              ("lock", lwe, "(P.red ∘ ·) <$> sE, fun s A => A *ᵥ (P.red ∘ s), sU⟩ B =", "(P.red ∘ ·) <$> id sE, fun s A => A *ᵥ (P.red ∘ s), sU⟩ B =")]
    for why, f, old, new in plants:
        p = ROOT / f; good = p.read_text()
        try:
            p.write_text(good.replace(old, new, 1)); rc, _, err = run(__file__, "check")
        finally:
            p.write_text(good)
        old in good and rc and err.strip().endswith(why) or sys.exit(f"references: selftest: {f}: {new!r} is not refused for {why}: {err[-300:]}")
    build()
    # The last theorem of each export gets the proof of the one before it.
    with tempfile.TemporaryDirectory() as w:
        kernels("--write", w)
        files = list(Path(w).glob("*.ndjson"))
        files and not kernels("--read", *files)[0] or sys.exit("references: selftest: the exports are refused before any change")
        for f in files:
            rows = f.read_text().split("\n")
            a, b = [i for i, r in enumerate(rows) if r.startswith('{"thm"')][-2:]
            wrong = json.loads(rows[b]); wrong["thm"]["value"] = json.loads(rows[a])["thm"]["value"]
            rows[b] = json.dumps(wrong, separators=(",", ":"))
            f.write_text("\n".join(rows))
        out = kernels("--read", *files)[1]
        all(out.count(f"refused ({k})") == len(files) for k in ("con-leche", "nanoda")) or sys.exit(f"references: selftest: a wrong proof is not refused: {out[-300:]}")
    print(f"references: selftest: {len(jobs) + len(plants) + 1} faults refused")


sys.setrecursionlimit(100000)
mode = "".join(sys.argv[1:]) or "check"
if mode == "update":
    build(); (REF / "lock").write_text(lock())
else:
    {"check": check, "selftest": selftest}.get(mode, lambda: sys.exit(__doc__))()
