#!/usr/bin/env python3
"""run.py MODULE [ARGUMENTS...]  compiles a Lean module that defines main, with all that it imports, and runs it.

The module and its imports are built on a copy of Aeneas's library that is made for speed: slices, vectors and arrays
are Lean arrays, Result is a plain type, words are computed in C, and all proofs are left out (edits.txt, Fast.lean and
fast.h). Faster forms also stand for 11 of the hand-written models in Rust/Std/Models.lean. So a run tests the generated
text and the other hand-written models, and not the library's own models. ../fast-run.sh compares this copy with Rust,
on the cases of the crates model-test and chain-model-test. Modules are looked up in the folders of FAST_FIRST (split by colons), in
lean/ties/test, in lean/ties, in lean and in lean of note 000014. FAST_EDITS may name more files of edits. AENEAS names the library's folder,
PACKAGES the folder of Mathlib and its packages (built, with their C files), FAST_WORK the work folder, and JOBS the
count of jobs. A run that has no end after FAST_SECONDS seconds (default 12 hours) is stopped, with exit code 124.
FAST_UNDER may name a command to put before the program, and the limit then stops that command alone."""
import hashlib
import os
import re
import subprocess
import sys
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path

HERE = Path(__file__).resolve().parent
TIES = HERE.parent.parent
AENEAS = Path(os.environ.get("AENEAS", TIES.parents[3] / "tools/aeneas/library"))
PACKAGES = Path(os.environ.get("PACKAGES", TIES.parent / ".lake/packages"))
WORK = Path(os.environ.get("FAST_WORK", TIES / ".lake/fast")).resolve()
JOBS = int(os.environ.get("JOBS", os.cpu_count()))
SECONDS = int(os.environ.get("FAST_SECONDS", 43200))
FOLDERS = [Path(x) for x in os.environ.get("FAST_FIRST", "").split(":") if x] + [HERE.parent, TIES, TIES.parent, TIES.parents[2] / "000014-standards/lean", AENEAS]
OPTIONS = ["-Ddebug.proofAsSorry=true", "-Ddebug.byAsSorry=true", "-Dwarn.sorry=false", "-DmaxHeartbeats=0", "-Dlinter.all=false", "--tstack=1000000"]
PARTS = [".c", ".ir", ".ir.sig", ".olean.server", ".olean.private", ".olean"]
KEYWORD = r"(?:def|abbrev)"
LEFT_OUT = re.compile(r"(example\b|#guard|#assert|#eval|#print|#check|#reduce|set_option .* in\n(example|#))")


def read_edits():
    edits, module, last = {}, None, None
    for path in [HERE / "edits.txt"] + [Path(x) for x in os.environ.get("FAST_EDITS", "").split(":") if x]:
        for line in path.read_text().splitlines():
            if line.startswith("== "):
                module = edits.setdefault(line[3:], [])
            elif line.startswith("-- "):
                last = [*line[3:].split(" ", 1), ""]
                module.append(last)
            elif not line.startswith("#"):
                last[2] += line + "\n"
    return edits


def bare(block):
    """A declaration without its attributes."""
    block = re.sub(r"^\w*scalar\w*(\s+|$)", "", block)
    return re.sub(r'^@\[(?:"[^"]*"|\[[^\]]*\]|[^\]"\[])*\]', "", block).strip()


def blocks(text):
    """The declarations of a file without comments, each with the attributes before it."""
    text = re.sub(r'"(?:\\.|[^"\\])*"|\'"\'|--[^\n]*|/-(?:[^-/]|-(?!/)|/(?!-)|/-(?:[^-]|-(?!/))*-/)*-/', lambda m: m[0] if m[0][0] in "\"'" else "", text)
    out = []
    for part in re.split(r"\n(?=[^\s|})⟩])(?!partial_fixpoint|termination_by|decreasing_by|where\b)", text):
        if out and out[-1].strip() and re.fullmatch(r"|(attribute|set_option|open|#guard_msgs).* in|private|noncomputable|unsafe|partial", bare(out[-1])):
            out[-1] += "\n" + part
        else:
            out.append(part)
    return out


def marked(block, attribute):
    if re.match(r"(\w*scalar\w*\s+)?@\[", block):
        return block.replace("@[", f"@[{attribute}, ", 1)
    return re.sub(rf"^(\w*scalar\w*\s+)?", rf"\g<0>@[{attribute}] ", block, count=1)


def head(block, name):
    """The text from the name of a definition to the start of its body."""
    start = re.search(rf"{KEYWORD} {re.escape(name)}(?=\s)", block).end()
    depth = 0
    for i in range(start, len(block)):
        depth += (block[i] in "([{⟨") - (block[i] in ")]}⟩")
        if depth == 0 and block.startswith(":=", i):
            return block[start:i]


def edited(module, text):
    if module.startswith("Aeneas"):
        text = re.sub(r"(?ms)^namespace (\w*Tests?)\n.*?^end \1$", "", text)
    text = re.sub(r"(?m)^ +#assert .*$", "", text)
    parts = [b for b in blocks(text) if not LEFT_OUT.match(b)]
    parts = [b for b in parts if not re.match(r"import Aeneas\S*\.Tests?\b", b)]
    if re.match(r"Aeneas[.]Std|Rust|Refine", module):
        parts = [re.sub(r":=\s*(by\s+)?rfl\s*$", ":= sorry", b) if bare(b).startswith(("theorem", "lemma")) else b for b in parts]
    for kind, what, body in EDITS.get(module, []):
        if kind == "text":
            old, new = what.replace("\\n", "\n").split(" ==> ")
            assert any(old in b for b in parts), (module, old)
            parts = [b if re.search(r"\btheorem\b", b) else b.replace(old, new) for b in parts]
            continue
        for name in [what] if kind == "whole" else what.split():
            pattern = re.escape(name) if kind == "whole" else KEYWORD + " " + (r"\S+" if name == "*" else re.escape(name)) + r"(?=\s|\.\{)"
            found = [i for i, b in enumerate(parts) if re.match(pattern, bare(b))]
            assert found, (module, kind, name)
            for i in found if name == "*" else found[:1]:
                if kind == "whole":
                    parts[i] = body
                elif kind in ("fast", "special"):
                    fast = f"@[{'inline' if kind == 'fast' else 'specialize'}] unsafe def {name}.fast{head(parts[i], name)}:=\n{body}"
                    plain = marked(parts[i].replace("abbrev", "def", 1), "reducible") if bare(parts[i]).startswith("abbrev") else parts[i]
                    late = f"{plain}\nattribute [implemented_by {name}.fast] {name}"  # a fixpoint sets the attribute itself
                    parts[i] = fast + (late if kind == "special" else marked(plain, f"implemented_by {name}.fast"))
                elif "⦃" not in parts[i] and "inline" not in parts[i].split(":=")[0] and (name != "*" or "abbrev" not in parts[i].split(":=")[0]):
                    parts[i] = marked(parts[i], "inline" if kind == "inline" else "macro_inline")
    if module.startswith("Rust.") and ".Funs" in module:  # short functions that call no loop are inlined
        short = lambda b: re.match(r"def ", b) and ":= do\n" in b and b.split(":= do\n")[1].strip().count("\n") < 9 and not re.search("loop|fixpoint|alloc[.]", b)
        parts = [marked(b, "inline") if short(b) else b for b in parts]
    text = "\n".join(parts).replace("@[defeq] ", "").replace("@[rust_loop_body]", "@[rust_loop_body, inline]")
    return "import Aeneas.Fast\n" * (module == "Aeneas.Std.Primitives") + text + "\n"


def load(module):
    if module in SOURCE:
        return
    path = HERE / "Fast.lean" if module == "Aeneas.Fast" else next((p for f in FOLDERS if (p := f / (module.replace(".", "/") + ".lean")).exists()), None)
    if path:
        SOURCE[module] = edited(module, path.read_text())
        names = re.findall(r"(?m)^(?:public )?(?:meta )?import (\S+)", SOURCE[module])
        for x in names:
            load(x)
        IMPORTS[module] = [x for x in names if x in SOURCE]
        KEY[module] = hashlib.sha256((TOOLS + module + SOURCE[module] + "".join(KEY[x] for x in IMPORTS[module])).encode()).hexdigest()[:24]


def call(command, what, **more):
    done = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, **more)
    if done.returncode:
        raise SystemExit(f"failed: {what}\n" + "\n".join(x for x in done.stdout.splitlines() if "warning" not in x)[:3000])
    return done.stdout


def elaborate(module):
    kept, place = WORK / "lean" / KEY[module], TREE / module.replace(".", "/")
    place.parent.mkdir(parents=True, exist_ok=True)
    if not kept.with_suffix(".olean").exists():
        source, tag = place.with_suffix(".lean"), f".{os.getpid()}"
        source.write_text(SOURCE[module])
        command = ["lean", *OPTIONS, "-R", TREE, "-o", f"{kept}{tag}.olean", "-c", f"{kept}{tag}.c", source]
        if subprocess.run(command, capture_output=True, env=ENV).returncode:  # some proofs inside definitions fix values
            call([x for x in command if "byAsSorry" not in str(x)], module, env=ENV)
        for end in PARTS:
            if os.path.exists(f"{kept}{tag}{end}"):
                os.replace(f"{kept}{tag}{end}", f"{kept}{end}")
    for end in PARTS:
        if os.path.exists(f"{kept}{end}"):
            os.symlink(f"{kept}{end}", f"{place}{end}")


def elaborate_all():
    done, running, failed = set(), {}, []
    with ThreadPoolExecutor(JOBS) as pool:
        while len(done) < len(SOURCE):
            for m in SOURCE:
                if m not in done and m not in running.values() and set(IMPORTS[m]) <= done:
                    running[pool.submit(elaborate, m)] = m
            if not running:
                break
            for job in wait(running, return_when=FIRST_COMPLETED).done:
                m = running.pop(job)
                if job.exception():
                    failed.append(str(job.exception()))
                    IMPORTS[m] = [None]
                else:
                    done.add(m)
    if failed:
        sys.exit("\n".join(failed))


REACH = """open Lean Lean.IR
#eval show CoreM Unit from do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut todo := #[`main]
  while todo.size > 0 do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some i := env.getModuleIdxFor? n | throwError "no module of {n}"
    let m := env.header.moduleNames[i.toNat]!
    if m.getRoot ∈ [`Init, `Std, `Lean, `Lake] then continue
    let some d := findEnvDecl env n | throwError "no code of {n}"
    IO.println s!"reached {i.toNat} {m} {getSymbolStem env n}"
    todo := todo ++ collectUsedDecls env [d]
"""
START = re.compile(r"(?ms)^LEAN_EXPORT lean_object\* (\w*initialize_\w+)\(uint8_t builtin\) \{\n(.*?)^\}\n")


def compiled(module, symbols):
    """The object of a module. Its start-up code sets only the constants that main reaches."""
    path = WORK / "lean" / f"{KEY[module]}.c" if module in KEY else next(PACKAGES.glob(f"*/.lake/build/ir/{module.replace('.', '/')}.c"))
    kept, names = [], []

    def cut(m):
        names.append(m[1])
        lines = m[2].split("\n")
        for i, line in enumerate(lines):
            if (x := re.fullmatch(r"(\w+) = _init_\w+\(\);", line)) and x[1] in symbols:
                kept.extend([line] + [y for y in lines[i + 1 : i + 2] if y.startswith("lean_mark_persistent")])
        return ""

    start = "start_" + module.replace(".", "_")
    text = START.sub(cut, path.read_text())
    text = re.sub(r'lean_cstr_to_nat\("(\d+)"\)', lambda m: f"lean_box({m[1]}ULL)" if int(m[1]) < 2**63 else m[0], text)
    if module == TOP:
        text = text.replace("lean_object* run_main(", f"lean_object* {names[-1]}(uint8_t);\nlean_object* run_main(", 1)
    text = (HERE / "fast.h").read_text() + text + f"\nvoid {start}(void) {{\n" + "\n".join(kept) + "\n}\n"
    out = WORK / "c" / hashlib.sha256((TOOLS + text).encode()).hexdigest()[:24]
    if not out.with_suffix(".o").exists():
        source = TREE / f"{out.name}.c"
        source.write_text(text)
        call(["leanc", "-O2", "-DNDEBUG", "-w", "-march=native", "-std=c11", "-D_GNU_SOURCE", "-ffunction-sections", "-c", "-o", source.with_suffix(".o"), source], f"cc {module}")
        os.replace(source.with_suffix(".o"), out.with_suffix(".o"))
    return str(out.with_suffix(".o")), start, names[-1]


sys.setrecursionlimit(100000)
RELEASE = call(["lean", "--print-prefix"], "lean", cwd=TIES).strip()  # the project's toolchain
os.environ["PATH"] = RELEASE + "/bin:" + os.environ["PATH"]
# What is kept in the work folder is named after its texts and after what makes it: this file, the toolchain and the packages.
TOOLS = "".join([Path(__file__).read_text(), RELEASE, str(PACKAGES.resolve()), *(p.read_text() for p in TIES.parent.glob("lake-manifest.json"))])
TOP, EDITS, SOURCE, IMPORTS, KEY = sys.argv[1], read_edits(), {}, {}, {}
load(TOP)
program = WORK / "bin" / f"{TOP}-{KEY[TOP]}-{hashlib.sha256((HERE / 'fast.h').read_bytes()).hexdigest()[:8]}"
if not program.exists():
    TREE = WORK / f"tree-{os.getpid()}"
    for folder in ("lean", "c", "bin", TREE.name):
        (WORK / folder).mkdir(parents=True, exist_ok=True)
    ENV = dict(os.environ, LEAN_PATH=":".join([str(TREE)] + [f"{p}/.lake/build/lib/lean" for p in sorted(PACKAGES.iterdir()) if p.name != "aeneas"]))
    try:
        elaborate_all()
        (TREE / "Reach.lean").write_text(f"import Lean\nimport {TOP}\n{REACH}")
        rows = re.findall(r"reached (\d+) (\S+) (\S+)", call(["lean", "Reach.lean"], "reach", cwd=TREE, env=ENV))
        modules = [m for _, m in sorted({(int(i), m) for i, m, _ in rows})]
        with ThreadPoolExecutor(JOBS) as pool:
            objects = list(pool.map(compiled, modules, [{s for _, _, s in rows}] * len(modules)))
        glue = "#include <lean/lean.h>\nvoid lean_initialize(void);\n" + "".join(f"void {s}(void);\n" for _, s, _ in objects)
        glue += f"lean_object* {objects[-1][2]}(uint8_t b) {{\nlean_initialize();\n" + "".join(f"{s}();\n" for _, s, _ in objects) + "return lean_io_result_mk_ok(lean_box(0));\n}\n"
        (TREE / "glue.c").write_text(glue)
        call(["leanc", "-O2", "-Wl,--gc-sections", "-o", program, TREE / "glue.c", *(o for o, _, _ in objects)], "link")
    finally:
        subprocess.run(["rm", "-rf", TREE], check=False)
try:
    line = [*os.environ.get("FAST_UNDER", "").split(), program, *sys.argv[2:]]
    sys.exit(subprocess.run(line, env=dict(os.environ, LEAN_STACK_SIZE_KB="4000000"), timeout=SECONDS).returncode)
except subprocess.TimeoutExpired:
    print(f"no end in {SECONDS} seconds")
    sys.exit(124)
