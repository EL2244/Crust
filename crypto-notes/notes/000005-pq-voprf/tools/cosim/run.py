#!/usr/bin/env python3
"""run.py [PIECE...] [PATTERN]: runs the cases in tools/cosim/cases, compiled by rustc and translated to Lean, on the same inputs.

Pieces: cover, real64, real32, fast64, fast32; by default all, or the 64-bit runs if there is a pattern. They can run on different machines,
and COSIM_PART=I/N keeps every N-th run. COSIM_ONLY=CRATE leaves out the cases of the other crates, apart from core.
  cover   every region and every outcome of every condition of the verified crates is run by a case of the real pieces, or is in uncovered.allow;
          the cases of tools/proof-crates count for those crates only
  real    all cases but fast_*, compiled over the Aeneas library
  fast    the cases fast_*, compiled over fast/Aeneas.lean, a stand-in with arrays and machine words
  64, 32  the width of usize in Lean; the Rust side is x86-64 or wasm32
"run.py known [PATTERN]" needs no Lean: it compares the results of the Rust with the hashes in vectors/cases.txt, which "run.py known write" stores. "run.py selftest" plants a fault.
A case is "pub fn NAME(x: &[u64; 16]) -> Vec<u64>" in the Aeneas subset, in cases/ (core) or cases/CRATE/. "/// runs: N" above it
sets how often it runs, and "/// runs: N, counted" makes x[0] the number of the run. Both sides must return the same words, or both
must panic. A case "pub fn NAME(d: &[u8]) -> Vec<u64>" runs on each line of corpus/CRATE-NAME.hex. The file in_M.rs can call the private functions of module M. A case named fast_* is too large for the library's lists. Cases that print every constant are generated.
"""

import hashlib
import json
import os
import random
import re
import shutil
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor

import cover
import rust
import shadow
from fast.rewrite import library, rewrite
from shadow import HERE, ROOT, S, W

sys.path.append(str(ROOT / "tools"))

GEN, LEAN, KNOWN = ROOT / "lean/Sylvanite/Gen", ROOT / "lean/Cosim", ROOT / "vectors/cases.txt"
EDGES = [0, 1, 2, 3, 7, 8, 31, 32, 63, 64, 65, 127, 128, 255, 256] + [(2**k + d) % 2**64 for k in (15, 16, 31, 32, 63, 64) for d in (-1, 0, 1)]
camel = lambda s: "".join(w.capitalize() for w in re.split("[-_]", s))
WRAPPED = {GEN / camel(p.parent.name).replace("Core", "") / f"{camel(p.stem)}.lean": rf"(\b{p.stem}(?:\.|::))({'|'.join(shadow.wrapped(p))})"
           for p in HERE.glob("wrap/*/*.rs")}


def word(r, mode):
    return [r.getrandbits(64), r.choice(EDGES), r.randrange(20), r.getrandbits(r.randrange(1, 65))][mode if mode < 4 else r.randrange(4)]


def translate():
    """Translates the copy, checks that it agrees with Gen, and writes the rest to lean/Cosim. Returns the module of each definition."""
    from extract import other_text
    if subprocess.run(ROOT / "tools/translate.sh", stdout=subprocess.DEVNULL, env=dict(os.environ, SYLV_ROOT=S)).returncode:
        sys.exit("cosim: refused: the cases do not translate")
    if bad := other_text(S):
        sys.exit("cosim: refused: " + "\n".join(bad))
    new = S / "lean/Sylvanite/Gen"
    # Charon lists a provided method (such as ne) in every impl once any code calls it, so the cases can add some.
    items = lambda t: [" ".join(c.split()) for c in re.split(r"\n\n(?=/-- |mutual|end )", t) if not c.startswith("/-- Trait implementation")]
    for p in GEN.rglob("*.lean"):
        q = new / p.relative_to(GEN)
        a, b = items(p.read_text()), items(q.read_text()) if q.exists() else []
        if p in WRAPPED:
            a, b = ([" ".join(c.split()) for c in x] for x in (a, b))
        if (a != b if p not in WRAPPED else [c for c in a[1:] if c not in b and re.sub(WRAPPED[p], r"\1real_\2", c) not in b]):
            sys.exit(f"cosim: refused: {p.relative_to(ROOT)} is not the translation of the copy: run tools/translate.sh")
    # rustc has no counters in derived methods. Those that do more than return their argument must be called by name.
    code = [c for p in new.rglob("*.lean") for c in items(p.read_text())]
    for c in code * ("COSIM_ONLY" not in os.environ):
        m = re.search(r"def\s+(\S+\.Insts\.Core(?!Fmt|CmpEq)\w+\.\w+)", c)
        if m and not re.search(r":= do\s+ok self\s*$", c) and sum(m[1] in x for x in code) < 2:
            sys.exit(f"cosim: refused: no case calls {m[1]}")
    # What runs is the text of Gen, with the wrapped files and the cases from the copy.
    shutil.rmtree(LEAN, ignore_errors=True)
    owner = {}
    for p in new.rglob("*.lean"):
        at = p.relative_to(new)
        t = (GEN / at if (GEN / at).exists() and GEN / at not in WRAPPED else p).read_text()
        (LEAN / at).parent.mkdir(parents=True, exist_ok=True)
        (LEAN / at).write_text(t.replace("import Sylvanite.Gen.", "import Cosim."))
        owner |= {re.search(r"^namespace (\S+)", t, re.M)[1] + "." + d: ".".join(("Cosim", *at.with_suffix("").parts)) for d in re.findall(r"\bdef\s+(\S+)", t)}
    return owner


def packages():
    lean = ROOT / "lean"
    listed = [p for f in ("lake-manifest.json", ".lake/package-overrides.json") if (lean / f).exists() for p in json.loads((lean / f).read_text())["packages"]]
    return {p["name"]: lean / p.get("dir", ".lake/packages/" + p["name"]) for p in listed}


def link(bits):
    """Compiles the C that Lean wrote for Cosim.Main and all that it imports, the Aeneas library and Mathlib included."""
    lean = ROOT / "lean"
    dirs = packages() | {"sylvanite": lean}
    source = {}
    for pkg, d in dirs.items():
        for p in (ir := d / ".lake/build/ir").rglob("*.c"):
            source["_".join(x.replace("_", "__") for x in (pkg, *p.relative_to(ir).with_suffix("").parts))] = p
    todo, text = ["sylvanite_Cosim_Main"], {}
    while todo:
        if (m := todo.pop()) in source and m not in text:
            text[m] = source[m].read_bytes()
            todo += [x.decode() for x in set(re.findall(rb"initialize_(\w+)\(", text[m]))]
    # The library reads the width of usize from this constant, once.
    if text["sylvanite_Cosim_Main"].count(b"\nlean_initialize();") != 1:
        sys.exit("cosim: no place to set the width of usize")
    text["sylvanite_Cosim_Main"] = text["sylvanite_Cosim_Main"].replace(
        b"\nlean_initialize();", b"\nlean_initialize();\n{ extern lean_object* l_System_Platform_numBits; l_System_Platform_numBits = lean_box(%d); }" % bits)
    # The library converts between List and ListN, a list with its length, at every access. Here a ListN is held as its List
    # (from_to_inverse, to_from_inverse), and the functions that would read it otherwise stop the program.
    t = re.sub(rb"(ListN_(?:to|from)List(?:Impl)?___redArg\(lean_object\* (\w+)\)\{)", rb"\1 lean_inc(\2); return \2;", text["aeneas_Aeneas_Data_ListN"])
    text["aeneas_Aeneas_Data_ListN"] = re.sub(rb"(ListN_(?:beq|decEq|toListLoop|fromListLoop)___redArg\(.*\)\{)", rb'\1 lean_internal_panic("ListN");', t)
    (obj := ROOT / "target/cosim-objects").mkdir(exist_ok=True)

    def one(m):
        o = obj / (hashlib.sha256(text[m]).hexdigest()[:32] + ".o")
        if not o.exists():
            opt = "-O2" if re.match("sylvanite|aeneas_Aeneas_(Std|Data)", m) else "-O0"
            subprocess.run(["leanc", "-c", opt, "-DNDEBUG", "-w", "-xc", "-", "-o", f"{o}.{m}"], input=text[m], cwd=lean, check=True)
            os.rename(f"{o}.{m}", o)
        return str(o)

    with ThreadPoolExecutor(os.cpu_count()) as pool:
        (W / "objects").write_text("\n".join(pool.map(one, sorted(text))))
    subprocess.run(["leanc", f"@{W}/objects", "-o", W / f"real{bits}"], cwd=lean, check=True)
    return W / f"real{bits}"


def fast_copy(bits):
    """A Lake project with the translation over the fast library; returns the command that builds it and the program."""
    F = W / f"fast{bits}"
    # Aeneas replaces Lean's do notation, and the proofs are about the terms that its elaborator makes.
    want = {F / "Aeneas.lean": "import Aeneas.Do\n", F / "Aeneas/Std.lean": library(bits), F / "Aeneas/Cont.lean": (HERE / "fast/Cont.lean").read_text(),
            F / "Aeneas/Do.lean": (packages()["aeneas"] / "Aeneas/Do/Elab.lean").read_text().replace("Mathlib.Control.Monad.Cont", "Aeneas.Cont"),
            F / "lean-toolchain": (ROOT / "lean/lean-toolchain").read_text(),
            F / "lakefile.toml": 'name = "fast"\n' + "".join(f'[[lean_lib]]\nname = "{n}"\n' for n in ("Aeneas", "Sylvanite", "Cosim"))
            + '[[lean_exe]]\nname = "main"\nroot = "Cosim.Main"\n'}
    for d in ("Sylvanite/TCB/Model", "Cosim"):
        for p in (ROOT / "lean" / d).rglob("*.lean"):
            want[F / p.relative_to(ROOT / "lean")] = rewrite(p.read_text())
    for p, t in want.items():
        if not p.exists() or p.read_text() != t:
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(t)
    return ["lake", "-d", F, "build", "main"], f"{F}/.lake/build/bin/main"


def run_lean(cases, owner, inputs, fast, bits):
    mine = {k: "{}.{}.{}".format(*cases[k]).replace("::", ".") for k, _ in inputs}
    (LEAN / "Main.lean").write_text("".join(f"import {m}\n" for m in sorted({owner[n] for n in mine.values()}))
        + "import Cosim.Shipped\nopen Aeneas Aeneas.Std sylvanite_core.Shipped\nabbrev Out := Result (alloc.vec.Vec U64)\n"
        + ("""def words (f : Std.Array U64 16#usize → Out) (x : List Nat) : Out := f ⟨(x.map fun n => ⟨.ofNat n⟩).toArray⟩
def bytes (f : Slice U8 → Out) (x : List Nat) : Out := f ⟨(x.map fun n => ⟨.ofNat n⟩).toArray⟩
def read : Out → Option (List Nat)
  | .ok r => some (r.a.toList.map (·.v.toNat))
  | _ => none
""" if fast else """def words (f : Std.Array U64 16#usize → Out) (x : List Nat) : Out :=
  let x : List U64 := x.map fun n => ⟨BitVec.ofNat 64 n⟩
  if h : x.length = (16#usize).val then f (Std.Array.from x h) else default
def bytes (f : Slice U8 → Out) (x : List Nat) : Out :=
  let x : List U8 := x.map fun n => ⟨BitVec.ofNat 8 n⟩
  if h : x.length ≤ Usize.max then f (Slice.from x h) else default
def read (r : Out) : Option (List Nat) :=
  match r.match with
  | .ok r => some (r.val.map (·.val))
  | _ => none
""") + "def cases : List (List Nat → Out) := [" + ", ".join(
            f"{'bytes' if cases[k][4] == 'bytes' else 'words'} {mine[k]}" if k in mine else "default" for k in range(len(cases))) + "]\n"
        + """partial def main : IO Unit := do
  let l := (← (← IO.getStdin).getLine).trimAscii.toString
  if l.isEmpty then return
  let v := (l.splitOn " ").map String.toNat!
  match read (cases[v.head!]! v.tail) with
  | some r => IO.println r
  | none => IO.println "panic"
  main
""")
    build, exe = fast_copy(bits) if fast else ([ROOT / "tools/lk", "build", "Cosim.Main:c"], None)
    b = subprocess.run(build, capture_output=True, text=True, cwd=ROOT / "lean")
    if b.returncode:
        sys.exit("\n".join(l[:300] for l in b.stdout.split("\n") if l.startswith(("error", "✖")))[:5000] or b.stderr[-2000:])
    return rust.spread(exe or link(bits), inputs)


def compare(piece, cases, inputs, want, got):
    bad = 0
    for k in sorted({k for k, _ in inputs}):
        rows = [(x, want[k, tuple(x)], g) for (c, x), g in zip(inputs, got) if c == k]
        diff = [t for t in rows if t[1] != t[2]]
        returned = sum(t[2] != "panic" for t in rows)
        fault = "DIFFERS" if diff else "never returns" if not returned else ""
        bad += bool(fault)
        print("{} {}::{}::{}: {} runs, {} return, {} differ {}".format(piece, *cases[k][:3], len(rows), returned, len(diff), fault))
        if diff:
            print("  input {}\n  rust {:.300}\n  lean {:.300}".format(*diff[0]))
    return bad


def choose(cases, pattern):
    inputs = []
    # The longest runs start first.
    for k, (c, m, n, runs, kind) in sorted(enumerate(cases), key=lambda x: (not x[1][2].startswith("fast_"), x[1][4] != "counted")):
        r = random.Random(n)
        if not re.search(pattern, f"{c}::{m}::{n}"):
            continue
        if kind == "bytes":
            inputs += [(k, list(bytes.fromhex(l))) for l in (HERE / f"corpus/{c[10:]}-{n}.hex").read_text().split("\n")[:-1]]
        else:
            inputs += [(k, [i if kind and j == 0 else word(r, i % 6) for j in range(16)]) for i in range(runs)]
        if not inputs or inputs[-1][0] != k:
            sys.exit(f"cosim: {c}::{m}::{n} has no input")
    return inputs or sys.exit(f"cosim: no case matches {pattern}")


def known(pattern, write):
    """Compares a hash of what each case returns on a 64-bit machine with vectors/cases.txt."""
    cases, _ = shadow.build()
    inputs = choose(cases, pattern)
    out = rust.native(cases, inputs, 4 * os.cpu_count())
    got = {"::".join(cases[k][:3]): hashlib.sha256(repr([o for (c, _), o in zip(inputs, out) if c == k]).encode()).hexdigest()[:32] for k in {k for k, _ in inputs}}
    if write:
        return KNOWN.write_text("".join(f"{h} {n}\n" for n, h in sorted(got.items()))) and 0
    want = {n: h for h, n in map(str.split, KNOWN.read_text().splitlines()) if re.search(pattern, n)}
    if bad := sorted(n for n in got.keys() | want.keys() if got.get(n) != want.get(n)):
        sys.exit(f"cosim: refused: other results than in vectors/cases.txt: {' '.join(bad)}")
    print(f"{len(got)} cases, {len(inputs)} runs")


def selftest():
    """A changed constant in the translation must show, in the library and in a reduction. So must a theorem named with another file."""
    if cover.proved("Proof/Impl/Pack.lean:read_digest") or not cover.proved("Proof/Impl/ProtoKeys.lean:read_digest"): sys.exit("cosim: selftest: a planted fault was not seen")
    cases, _ = shadow.build()
    inputs = choose(cases, "core::cosim::hash::permutation|reduce::cosim::small::samplers")
    want = dict(zip(((k, tuple(x)) for k, x in inputs), rust.wasm(cases, inputs)))
    owner = translate()
    (p := LEAN / "Keccak.lean").write_text(p.read_text().replace("32898#u64", "32899#u64", 1))
    (p := LEAN / "Reduce/Draw.lean").write_text(p.read_text().replace("<<< 64#i32", "<<< 63#i32", 1))
    for fast in (False, True):
        if compare("planted", cases, inputs, want, run_lean(cases, owner, inputs, fast, 32)) != 2:
            sys.exit("cosim: selftest: a planted fault was not seen")


def main():
    if sys.argv[1:2] == ["known"]:
        return known("", True) if sys.argv[2:] == ["write"] else known("|".join(sys.argv[2:]), False)
    if sys.argv[1:] == ["selftest"]:
        return selftest()
    every = ["cover", "real64", "real32", "fast64", "fast32"]
    pattern = "|".join(a for a in sys.argv[1:] if a not in every)
    pieces = [a for a in sys.argv[1:] if a in every] or (["real64", "fast64"] if pattern else every)
    cases, left = shadow.build()
    inputs = choose(cases, pattern)
    part, parts = map(int, os.environ.get("COSIM_PART", "0/1").split("/"))
    bad, owner = 0, None
    for piece in pieces:
        start, bits = time.time(), 32 if piece.endswith("32") else 64
        fast = piece.startswith("fast")
        rows = [(k, x) for k, x in inputs if fast == cases[k][2].startswith("fast_")]
        if piece == "cover":
            for proofs in (False, True):
                crates = {n.replace("-", "_"): d for d, n in shadow.crates() if (d in shadow.shipped()) != proofs}
                only = [d for d in crates.values() if d == os.environ.get("COSIM_ONLY", d)]
                if only:
                    rust.counted(cases, [(k, x) for k, x in rows if cases[k][0] in crates])
                    bad += cover.check(left, only)
        elif rows := rows[part::parts]:
            want = dict(zip(((k, tuple(x)) for k, x in rows), (rust.wasm if bits == 32 else rust.native)(cases, rows)))
            owner = owner or translate()
            bad += compare(piece, cases, rows, want, run_lean(cases, owner, rows, fast, bits))
        print(f"cosim: {piece} took {time.time() - start:.0f} s", file=sys.stderr)
    sys.exit(f"cosim: refused: {bad} faults" if bad else 0)


main()
