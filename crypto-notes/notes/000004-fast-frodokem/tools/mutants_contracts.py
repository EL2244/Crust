"""The kind contracts of tools/mutants.py: changes to the Verus text that lean/Gen/Verus.lean prints.

    tools/mutants.py contracts COUNT [--only REGEX]      after tools/verus.sh and a build of lean/

COUNT is for each contract and each spec function under the contracts. The changed crate is printed in
Lean again, and lean/Proof/Verus/, Solution.lean and the calls of lean/Witness/VerusCalls.lean are run on
it. The verdict is killed if one fails, and refused if the script does not print the text. The kind of a change to a contract ends with its part.
"""
import os, re, shutil, subprocess, sys
from mutants import NOTE, close, link_built, plain, run, rust_sites, verus_sites

LEAN = NOTE / "lean"
MODULES = """Gen/Verus Spec/Contracts Challenge Proof/Verus/Basic Proof/Verus/Aes Proof/Verus/Keccak
Proof/Verus/Products Proof/Verus/X86 Proof/Verus/ArmKeccak Proof/Verus/ArmProducts Solution
Witness/Verus Witness/VerusCalls""".split()
FILES = "aes/spec sha3/spec sha3/mod frodo/spec/mod frodo/spec/generate frodo/spec/kernels frodo/kernel".split()
PRINTED = set(re.findall(r"^(?:def|abbrev) (\w+)", (LEAN / "Gen/Verus.lean").read_text(), re.M))
NAMES = {"old": "final", "final": "old", "is_as": "is_sa", "first": "n", "stride": "n", "blocks": "stride",
         "rate_in": "rate_out", "rate_out": "rate_in", "count": "first", "keccak_p": "theta"}


def sites(raw, arch):
    yield from (s for s in verus_sites(raw, arch) if s[2].partition("@")[2] in PRINTED)
    text = plain(raw)
    yield from ((m.start(2), m.end(2), "number@" + m[1], str(int(m[2], 0) + 1))
                for m in re.finditer(r"const (\w+): \w+ = (\w+);", text) if m[1] in PRINTED)
    for m in re.finditer(r"external_body\)\)\]\n#\[[^\n]*verus_spec\(\n(.*?)^\)\)\].*?\bfn (\w+)", text, re.M | re.S):
        for part in re.finditer(r"\b(requires|ensures)\b(.*?)(?=\bensures\b|\Z)", m[1], re.S):
            a, b, tag = m.start(1) + part.start(2), m.start(1) + part.end(2), f"/{part[1]}@{m[2]}"
            body = re.sub(r"#\[trigger\]", " " * 10, "{".ljust(a) + text[a:b])
            yield from ((x, y, op + tag, new) for x, y, op, new in rust_sites(body, arch) if op != "delete")
            yield from ((n.start(), n.end(), "name" + tag, NAMES[n[0]]) for n in re.finditer(r"\w+", body) if n[0] in NAMES)
            while text[a:b].strip():
                end = close(text, a)
                yield a, end - 1, "delete" + tag, " true"
                a = end


def prepare(folder):
    shutil.copytree(NOTE / "code", folder / "code", ignore=shutil.ignore_patterns("target"))
    shutil.copytree(LEAN, folder / "lean", ignore=shutil.ignore_patterns(".lake"))
    link_built(folder / "lib")
    assert folder.name != "0" or not prove(folder), "the proofs fail before any change"


def judge(folder, name):
    verus = [os.path.join(os.environ.get("VERUS_BIN", ""), "verus"), "--crate-type=lib", "--crate-name=fastfrodo",
             "--edition=2024", "-Ctarget-cpu=x86-64-v3", "src/lib.rs", "--no-verify", "--log=vir",
             "--log=vir-option=no_span", f"--log-dir={folder}",
             f"--extern=zeroize={next(NOTE.glob('code/target/verus/debug/deps/libzeroize-*.rlib'))}"]
    if run(verus, folder / "code", None)[0]:
        return "invalid", ""
    if run([sys.executable, "tools/verus_to_lean.py", folder / "crate.vir"], folder / "lean", None)[0]:
        return "refused", ""
    if (folder / "lean/Gen/Verus.lean").read_text() == (LEAN / "Gen/Verus.lean").read_text():
        return "same", ""
    error = prove(folder)
    return ("killed", error) if error else ("survived", "")


def prove(folder):
    """The place of the first error."""
    for module in MODULES:
        built = folder / f"lib/{module}.olean"
        built.unlink(missing_ok=True)
        lean = ["env", f"LEAN_PATH={folder}/lib", "lean", "-j1", "-DautoImplicit=false", "-DmaxErrors=1", "-o", built, module + ".lean"]
        if module == "Witness/Verus":  # for its definitions; its known answers are slow
            lean[3:3] = ["-Ddebug.proofAsSorry=true", "-Ddebug.byAsSorry=true"]
        code, out = run(lean, folder / "lean", 600)
        if code:
            return (re.findall(r"^(\S+:\d+):\d+: error", out, re.M) or [module])[0]


SPECS = {"contracts": ([f"code/src/{f}.rs" for f in FILES],
                       sites, prepare, judge)}
