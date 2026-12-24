"""extract.py: the first half of the translation. It refuses Rust that Charon could read differently from the compilers that
build the library, or that Aeneas is known to translate wrongly, runs the two tools on the crates of tools/verified-crates and leaves
their output in target/raw. translate.py rearranges it, and raw.py checks the result against it, term by term.
"""

import functools
import hashlib
import inspect
import os
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

TOOLS = Path(__file__).resolve().parent
ROOT = Path(os.environ.get("SYLV_ROOT", TOOLS.parent)).resolve()  # tools/cosim and tools/mutate translate copies of the tree
BIN = Path(os.environ.get("SYLV_TC", Path.home() / ".cache/sylvanite")) / "bin"  # made by tools/setup.sh
PINS = tomllib.loads((TOOLS / "pins.toml").read_text())
GEN, MODEL = ROOT / "lean/Sylvanite/Gen", ROOT / "lean/Sylvanite/TCB/Model"
CT = ROOT / "code/ct"
CHARON = ["rustc", "--preset=aeneas", "--sysroot", "default", "--abort-on-error"]
AENEAS = ["-dest", ".", "-backend", "lean", "-split-files", "-filter-trait-methods", "-no-progress-bar", "-abort-on-error",
          "-warnings-as-errors", "-max-recdepth", "16384", "-emit-json"]
SKIP = "// aeneas: skip"
# Systems on which the checks run no tests. same_source shows that the program is the same there.
SYSTEMS = """x86_64-apple-darwin aarch64-apple-darwin aarch64-apple-ios x86_64-pc-windows-msvc x86_64-pc-windows-gnu aarch64-pc-windows-msvc
    x86_64-linux-android aarch64-linux-android x86_64-unknown-linux-musl aarch64-unknown-linux-musl x86_64-unknown-freebsd aarch64-unknown-none wasm32-wasip1""".split()
PROFILE = {"opt-level", "lto", "codegen-units", "panic", "debug", "overflow-checks", "debug-assertions"}
TESTS = "\n#[cfg(test)]\nmod tests {"


def camel(s):
    return "".join(w[:1].upper() + w[1:] for w in re.split(r"[^A-Za-z0-9]+", s))


class Crate:
    def __init__(self, path, before):
        self.path, self.name = path, path.name
        self.ns = "sylvanite_" + self.name.replace("-", "_")
        self.files = sorted((path / "src").rglob("*.rs"))
        self.root = {"core": "Sylvanite.Gen"}.get(self.name, "Sylvanite.Gen." + camel(self.name))
        self.cargo = tomllib.loads((path / "Cargo.toml").read_text())
        self.direct = [c for c in before if "sylvanite-" + c.name in self.cargo.get("dependencies", {})]
        self.deps = [c for c in before if c in self.direct or any(c in d.deps for d in self.direct)]

    def rust_path(self, p):
        parts = list(p.relative_to(self.path / "src").with_suffix("").parts)
        if parts[-1] in ("mod", "lib"):
            parts.pop()
        return parts

    def short(self, name):
        return re.sub(rf"^(_root_\.)?{self.ns}\.|^_root_\.", "", name).replace("«", "").replace("»", "")

    def rustc_args(self, lib):
        """The crate, against the libraries in the directory lib."""
        return [f"--crate-name={self.ns}", "--edition=2024", "-Awarnings", "-L", lib, "src/lib.rs"] + [
            a for n in ["sylvanite_ct"] + [c.ns for c in self.direct] for a in ("--extern", f"{n}={lib}/lib{n}.{'rlib' if os.path.exists(f'{lib}/libsylvanite_ct.rlib') else 'rmeta'}")]


def crates():
    out = []
    for name in (ROOT / "tools/verified-crates").read_text().split():
        out.append(Crate(ROOT / "code" / name, out))
    return out


def refuse(why):
    sys.exit(f"translate: refused: {why}")


@functools.cache
def subset():
    """tools/subset.rs, compiled: rustc's own lexer and parser."""
    exe = TOOLS.parent / "target/subset" / hashlib.sha256((TOOLS / "subset.rs").read_bytes() + PINS["rust"]["commit"].encode()).hexdigest()[:16]
    if not exe.exists():
        exe.parent.mkdir(parents=True, exist_ok=True)
        lib = subprocess.run(["rustc", "--print=sysroot"], cwd=TOOLS, capture_output=True, check=True, text=True).stdout.strip() + "/lib"
        with tempfile.TemporaryDirectory(dir=exe.parent) as new:
            subprocess.run(["rustc", "--edition=2024", "-Cprefer-dynamic", f"-Clink-arg=-Wl,-rpath,{lib}", "subset.rs", "--out-dir", new], cwd=TOOLS, check=True)
            os.rename(f"{new}/subset", exe)
    return exe


def only_code(path):
    """The file with spaces for comments and _ for strings and characters, as rustc reads it."""
    r = subprocess.run([subset(), "code", path], stdout=subprocess.PIPE, text=True)
    return refuse(f"rustc's lexer refuses {path}") if r.returncode else r.stdout


# Result types that allow a coercion, which a closure would not expect.
COERCES = r"[&*!]|\b(dyn|fn|impl|Box|Rc|Arc|Pin|[A-Z])\b(?![\]>])"


def closing(code, i):
    """The place of the brace that closes the one at i."""
    depth = 0
    for j in range(i, len(code)):
        depth += (code[j] == "{") - (code[j] == "}")
        if depth == 0:
            return j
    refuse("unbalanced braces")


def without_dispatch(text):
    """An expanded crate without layout, and with each call avx2(move |a| {..}, a) or avx512 replaced by the closure's body."""
    with tempfile.NamedTemporaryFile("w") as f:
        print(text, end="", file=f, flush=True)
        text = "".join(t if c == t else f"\0{ord(t)}" for c, t in zip(only_code(f.name), text, strict=True) if not c.isspace())
    while m := re.search(r"::sylvanite_ct::cpu::avx(2|512)\(#\[inline\(always\)\]move\|(\w+|\(\))\|\{", text):
        end = closing(text, m.end() - 1)
        text = text[:m.start()] + text[m.end() - 1:end + 1] + text[end + 1:].removeprefix(f",{m[2]})")
    return re.sub(r",([)}\]])", r"\1", text)


def steps(mir):
    """For each function of a MIR dump with a name of its own: its result type, and its calls, operators, casts and constants in order."""
    step = r"= (.*\)) -> [\[u]|= ([A-Z]\w*)\(| as ([^;\n]*\));|(?<!raw )(?<!\*)const ([^,;)\n]*)"
    fns = re.findall(r"^fn (.*?)\(.*\) -> (.*) \{\n((?:.*\n)*?)\}", mir, re.M)
    names = [f for f, *_ in fns]
    return {f: (r, re.findall(step, re.sub(r"\b(move|copy) _\d+|::\{closure#0\}", "", body))) for f, r, body in fns if names.count(f) == 1}


def lint_workspace():
    """The tree gives Cargo no other flags, workspace or toolchain than those of the checks, and rustc is the pinned one."""
    top = tomllib.loads((ROOT / "Cargo.toml").read_text())
    if (set(top) - {"workspace", "profile"} or set(top["workspace"]) != {"resolver", "members", "package", "dependencies"}
            or top["workspace"]["members"] != ["code/*"] or any(set(p) - PROFILE for p in top.get("profile", {}).values())):
        refuse("Cargo.toml has other keys than expected")
    for d, ds, fs in os.walk(ROOT):
        ds[:] = [x for x in ds if x not in (".git", ".lake", "target", "node_modules")]
        for x in {".cargo", "rust-toolchain", "rust-toolchain.toml"} & {*ds, *fs} - {"rust-toolchain.toml" * (Path(d) == ROOT)}:
            refuse(f"{d}/{x} changes how Cargo builds")
    chain = tomllib.loads((ROOT / "rust-toolchain.toml").read_text())
    version = subprocess.run(["rustc", "-vV"], cwd=ROOT, capture_output=True, text=True, check=True).stdout
    if ((ROOT / "code/Cargo.toml").exists() or set(chain) != {"toolchain"} or set(chain["toolchain"]) - {"channel", "profile", "components", "targets"}
            or f"commit-hash: {PINS['rust']['commit']}\n" not in version):
        refuse("code/Cargo.toml, or another rustc than that of tools/pins.toml")


def lint_models():
    """The lines of a model that are not indented have these forms. Raw.lean checks that the compiled file declares
    names of code/ct only and changes nothing else in the files that import it."""
    for path in sorted(MODEL.rglob("*.lean")):
        for line in re.findall(r"^\S.*", path.read_text(), re.M):
            if not re.match(r"import Aeneas$|open Aeneas Aeneas\.Std Result$|/-! .* -/$|(def|@\[step\] theorem) sylvanite_ct\.\w+ ", line):
                refuse(f"{path.relative_to(ROOT)}: not allowed in a model: {line}")


def lint(crate):
    at = crate.path.relative_to(ROOT)
    lint_workspace()
    # Cargo must build what Charon reads.
    cargo, top = crate.cargo, tomllib.loads((ROOT / "Cargo.toml").read_text())
    names = ["ct"] * ("sylvanite-ct" in cargo.get("dependencies", {})) + [c.name for c in crate.direct]
    if (set(cargo) - {"package", "dependencies", "dev-dependencies"} or cargo["package"]["name"] != "sylvanite-" + crate.name
            or cargo.get("dependencies", {}) != {"sylvanite-" + n: {"workspace": True} for n in names}
            or set(cargo["package"]) - {"name", "description", "version", "edition", "rust-version", "license", "publish"} or (crate.path / "build.rs").exists()
            or cargo["package"]["edition"] != {"workspace": True} or top["workspace"]["package"]["edition"] != "2024"
            or any(top["workspace"]["dependencies"].get("sylvanite-" + n) != {"path": "code/" + n, "version": top["workspace"]["package"]["version"]} for n in names + [crate.name])):
        refuse(f"{at} must be a plain library named sylvanite-{crate.name}, listed in the workspace's dependencies, "
               "that depends only on code/ct and on crates before it in tools/verified-crates")
    models = set(re.findall(r"^def sylvanite_ct\.(\w+)", "".join(p.read_text() for p in MODEL.rglob("*.lean")), re.M))
    for path in crate.files:
        if not re.fullmatch(r"[a-z0-9_/]+\.rs", str(path.relative_to(crate.path)), re.A):
            refuse(f"{at}: a file name has other characters than a-z, 0-9 and _")
    files = [str(p.relative_to(ROOT)) for p in sorted(crate.files, key=lambda p: p != crate.path / "src/lib.rs")]
    if subprocess.run([subset(), "lint", " ".join(models), *files], cwd=ROOT).returncode:
        refuse(f"{at} is outside the subset of Rust that tools/subset.rs allows")


def sysroot(target):
    """Flags for a target whose core and alloc are checked from the source that comes with rustc, once per machine."""
    root = BIN.parent / "sysroots" / hashlib.sha256((PINS["rust"]["commit"] + inspect.getsource(sysroot)).encode()).hexdigest()[:16] / target
    if not root.exists():
        root.parent.mkdir(parents=True, exist_ok=True)
        new = tempfile.mkdtemp(dir=root.parent)
        src = subprocess.run(["rustc", "--print=sysroot"], cwd=ROOT, capture_output=True, check=True, text=True).stdout.strip() + "/lib/rustlib/src/rust/library"
        for name, file in (("core", f"{src}/core/src/lib.rs"), ("compiler_builtins", "-"), ("alloc", f"{src}/alloc/src/lib.rs")):
            subprocess.run(["rustc", f"--target={target}", f"--sysroot={new}", "--crate-type=rlib", "--emit=metadata", "--edition=2024", "-Awarnings",
                            "-Zforce-unstable-if-unmarked", f"--crate-name={name}", file, "--out-dir", f"{new}/lib/rustlib/{target}/lib"], cwd=ROOT, check=True,
                           input=b"#![feature(compiler_builtins)] #![compiler_builtins] #![no_std]")
        try:
            os.rename(new, root)
        except OSError:  # another run made it first
            shutil.rmtree(new)
    return [f"--target={target}", f"--sysroot={root}", "--emit=metadata"]


def build(rustc, crates, lib, plain=True):
    """Compiles code/ct and these crates into the directory lib; plain: without the choice of vector instructions."""
    os.makedirs(lib, exist_ok=True)
    subprocess.run([*rustc, "--crate-type=rlib", "--crate-name=sylvanite_ct", "--edition=2024", *["--cfg=sylvanite_plain"] * plain, "src/lib.rs", "--out-dir", lib],
                   cwd=CT, check=True)
    for c in crates:
        subprocess.run([*rustc, "--crate-type=rlib", "-Copt-level=0", *c.rustc_args(lib), "--out-dir", lib], cwd=c.path, check=True)


def same_source(rustc, crate, work):
    """After macro expansion, the crate is the same text for Charon's compiler and for every target of the library.
    Its MIR and the constants inside its types are the same too, so nothing that rustc evaluates depends on the target. The one exception is the
    overflow check of a shift of a usize, which Charon drops and Aeneas's shift makes for either width. On x86-64 the text
    differs by the calls that the macros of code/ct/src/cpu.rs add, and each closure has the steps of the plain body."""
    show = lambda cc, lib: (
        subprocess.run([*cc, "--crate-type=lib", *how, *crate.rustc_args(lib)], cwd=crate.path, stdout=subprocess.PIPE, check=True, text=True).stdout
        for how in (["-Zunpretty=expanded"], ["-Zunpretty=mir", "-Zmir-opt-level=0", "-Copt-level=0", "-Cpanic=abort", "-Coverflow-checks=on", "-Cdebug-assertions=off"]))
    def one(i, cc):
        cc = ["rustc", *sysroot(cc)] if isinstance(cc, str) else cc
        build([a for a in cc if a != "-O"], crate.deps, f"{work}/lib{i}")
        # tools/subset.rs is built on the library's compiler, so it leaves out the first setting.
        consts = i and subprocess.run([subset(), "consts", *cc[1:], "--crate-type=lib", *crate.rustc_args(f"{work}/lib{i}")],
                                      cwd=crate.path, stdout=subprocess.PIPE, check=True, text=True).stdout
        return *show([a for a in cc if a != "--emit=metadata"], f"{work}/lib{i}"), consts
    settings = [[rustc], ["rustc", "--target=x86_64-unknown-linux-gnu", "-O", "-Cpanic=abort", "-Ctarget-cpu=x86-64-v4", "--cfg=sylvanite_unchecked_target"],
                ["rustc", "--target=x86_64-unknown-linux-gnu", "-O", "-Ctarget-cpu=x86-64-v3"], ["rustc", "--target=aarch64-unknown-linux-gnu", "-O"],
                ["rustc", "--target=wasm32-unknown-unknown", "-O", "-Ctarget-feature=+simd128"], *SYSTEMS]
    with ThreadPoolExecutor(4) as pool:
        shown = list(pool.map(one, range(len(settings)), settings))
    text, plain = shown[1][0], steps(shown[1][1])
    seen = {(text, re.sub(r"const (32|64)(_\w+\);\n +assert\(move _\d+, \"attempt to shift)", r"\2", mir)) for text, mir, _ in shown}
    cc = ["rustc", "--target=x86_64-unknown-linux-gnu", "--cfg=sylvanite_wide"]
    build(cc, crate.deps, f"{work}/x86", plain=False)
    ships, ships_mir = show(cc, f"{work}/x86")
    closures = {f[:-13]: s for f, s in steps(ships_mir).items() if f.endswith("::{closure#0}")}
    if without_dispatch(ships) != without_dispatch(text) or closures and len(re.findall(r"^fn .*closure#", ships_mir, re.M)) != len(closures) or len(closures) != ships.count("::cpu::avx") or any(plain.get(f) != s or re.search(COERCES, s[0]) for f, s in closures.items()):
        refuse(f"{crate.name} is another program with the choice of vector instructions")
    read = subprocess.run([rustc, "--crate-type=lib", "--emit=dep-info=-", *crate.rustc_args(f"{work}/lib0")],
                          cwd=crate.path, capture_output=True, check=True, text=True).stdout
    if "env-dep" in read or {crate.path / f for f in re.findall(r"^(.+):$", read, re.M)} - set(crate.files):
        refuse(f"{crate.name} reads the environment or a file that is not src/**/*.rs")
    if len(seen) != 1 or len({consts for *_, consts in shown[1:]}) != 1:
        refuse(f"{crate.name} depends on the target or on compiler flags")


def run_tools(crate, work):
    """Runs the tools in the directory work, and copies their output to target."""
    charon, aeneas, rustc = BIN / "charon", BIN / "aeneas", BIN / "charon-rustc"
    if not aeneas.exists():
        subprocess.run(TOOLS / "setup.sh", check=True)
    opts = []
    for s in [crate.rust_path(p) for p in crate.files if p.read_text().startswith(SKIP)]:
        print(f"translate: skipping {crate.name}::{'::'.join(s)}, except for what other modules use", file=sys.stderr)
        # The module is not explored, but its items are translated when something else refers to them.
        opts += ["--opaque", "crate::" + "::".join(s), "--include", "crate::" + "::".join(s) + "::_"]
    # The output of earlier runs is kept by the hash of their inputs; check.sh does not use it.
    inputs = [p for c in crate.deps + [crate] for p in c.files] + sorted((CT / "src").rglob("*.rs"))
    key = hashlib.sha256(repr([(p.relative_to(ROOT), p.read_bytes()) for p in inputs] + [
        [PINS["charon"], PINS["aeneas"]], crate.ns, [c.ns for c in crate.direct], (ROOT / "rust-toolchain.toml").read_text(),
        (TOOLS / "extract.py").read_bytes(), (TOOLS / "subset.rs").read_bytes()]).encode()).hexdigest()
    cache = [TOOLS / "lk", "translation"]
    if subprocess.run([*cache, "get", key, work]).returncode:
        with tempfile.TemporaryDirectory() as libs:
            same_source(rustc, crate, libs)
            subprocess.run([charon, *CHARON, *opts, "--dest-file", f"{work}/crate.llbc", "--", "--crate-type=lib",
                            "-Zallow-features=", *crate.rustc_args(f"{libs}/lib0")], cwd=crate.path, check=True)
        r = subprocess.run([aeneas, "crate.llbc", *AENEAS], cwd=work, capture_output=True, text=True)
        if r.returncode or re.search(r"\[.{0,6}Error", r.stdout + r.stderr):
            sys.stderr.write(re.sub(r"(Called from|Re-raised at) .*\n", "", r.stdout + r.stderr)[-6000:])
            refuse(f"Aeneas failed on {crate.name}")
        subprocess.run([*cache, "put", key, work], check=True)
    (ROOT / "target/llbc").mkdir(parents=True, exist_ok=True)
    shutil.copy(f"{work}/crate.llbc", ROOT / f"target/llbc/{crate.name}.llbc")
    shutil.rmtree(ROOT / f"target/raw/{crate.name}", ignore_errors=True)
    shutil.copytree(work, ROOT / f"target/raw/{crate.name}")


HEAD = r"""-- Generated [^\n]*
(import (Aeneas|Sylvanite\.(Gen|TCB\.Model)(\.\w+)+)
)+open Aeneas Aeneas\.Std Result ControlFlow Error
attribute \[-instance\] optionCoe
(set_option (linter\.|max)\w+ \w+
)+
namespace \w+

(variable( \[[\w.]+\])+

)?"""


def other_text(root):
    """The places where the files of Gen under root are not Aeneas's text, for the checks that read the text. Four changes pass: shorter
    comments, names in the layers of translate.py, ok around a name, and the proof argument of toStr. The files of the classes and instances are not compared."""
    def items(text):
        text = re.sub(r"\nend \w+\s*\Z| \(by rw \[U32\.max_eq\]; decide \+kernel\)", "", text)
        text = re.sub(r"\(ok ([\w.]+)\)", r"\1", re.sub(r"\btoStr\s+", "toStr ", text))
        text = re.sub(r"(?<![\w.])(sylvanite_core\.)?(keccak|sponge|Perm|Hasher|HashState)\.[\w.«»]+", "_", text)
        head, *rest = re.split("^(?=/-- )", text, flags=re.M)
        return head, {c.strip() for c in rest}
    gen, bad, have = root / "lean/Sylvanite/Gen", [], set()
    raw = [root / "target/raw" / c / f for c in (root / "tools/verified-crates").read_text().split() for f in ("Types.lean", "Funs.lean")]
    want = set().union(*(items(re.sub(r"\n +(Source|Visibility|Name pattern): .*?(?= -/|\n)", "", p.read_text()))[1] for p in raw))
    for p in sorted(gen.rglob("*.lean")):
        head, rest = items(p.read_text())
        bad += [f"{p}: the header"] * (not re.fullmatch(HEAD, head, re.A))
        if str(p.relative_to(gen)) not in ("Shipped.lean", "T/Perm.lean", "T/Hasher.lean"):
            have |= rest
    # Gen leaves out the copies of items of other crates.
    copy = lambda c: re.search(r"\b(def|structure|inductive)\s+(\S+)", c.partition("-/")[2])[2].startswith("sylvanite_")
    return [f"{x}: not Aeneas's text" for x in bad + sorted(c.partition("\n")[0] for c in have - want | {c for c in want - have if not copy(c)})]


if __name__ == "__main__":
    lint_models()
    for crate in crates():
        lint(crate)
    for crate in crates():
        with tempfile.TemporaryDirectory() as work:
            run_tools(crate, work)
