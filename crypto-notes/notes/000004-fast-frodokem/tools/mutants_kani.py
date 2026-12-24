"""The kind kani of tools/mutants.py: changes to the wrappers of the routines, against the Kani harnesses.

    tools/mutants.py kani COUNT [--only REGEX]

COUNT is for each item. Besides changed operators, numbers and conditions and deleted statements, a conjunct of a check is dropped, a routine
is replaced by another of the file, and neighbouring symbols, or arguments of a call, change places. The
assembly, the clearing of registers and the setting of MXCSR, which Kani does not model, are left out.
"""
import os, re, shutil
from mutants import NOTE, plain, run, rust_sites, rust_text

ITEM = re.compile(r"^ *(?:pub\S* )?(?:const |unsafe )*(?:fn|static|const|macro_rules!|mod) (\w+)|^(aes_product)!", re.M)
LEFT_OUT = re.compile(r"scratch_registers|STEADY|asm!|carry!")
HARNESS = {"aes_product": "::aes_", "RHO": "::sponge2_", "select": "::the_choice", "choose": "::the_choice"}


def sites(raw, _):
    archs = ["x86_64"] if "att_syntax" in raw else ["aarch64"] if "carry!(" in raw else ["x86_64", "aarch64"]
    found = set()
    for arch in archs:
        text = rust_text(raw, arch)
        new = list(rust_sites(raw, arch))
        for m in re.finditer(r"\brequire\((.*)\);", text):
            at = m.start(1)
            for part in m[1].split(" && "):
                new.append((at, at + len(part), "conjunct", "true"))
                at += len(part) + 4
        for pattern in (r"(?<=raw::)\$?\w+(?=[(:])", r"(?<= k::)\w+(?=\()", r"(?<=[ :])aes_[as]{2}_\w+(?=[,\n])"):
            calls = list(re.finditer(pattern, text))
            names = sorted({m[0] for m in calls})
            new += [(m.start(), m.end(), "routine", names[(names.index(m[0]) + step) % len(names)])
                    for m in calls for step in (1, -1)]
        for pattern, source in ((r"=\s+(fastfrodo_\w+)", text), (r'(?<!\(kani\), )link_name = "(\w+)', raw[:len(text.rstrip())])):
            symbols = list(re.finditer(pattern, source))
            new += [(m.start(1), n.end(1), "symbol", n[1] + raw[m.end(1):n.start(1)] + m[1])
                    for m, n in zip(symbols, symbols[1:])]
        for call in re.finditer(r"\b(?:raw|k)::[$\w]+[(:] ?([^;\n]*)|let \([\w, ]+\) = \(([^;]*)\);", text):
            g = 1 if call[1] else 2
            for m in re.finditer(r"(?=(?<![\w.])([\w.]+(?:\(\))?(?: as \w+)?), ([\w.]+(?:\(\))?(?: as \w+)?)[,)]?)", call[g]):
                a = call.start(g) + m.start(1)
                new.append((a, call.start(g) + m.end(2), "swap", f"{m[2]}, {m[1]}"))
        for a, b, op, other in new:
            line = raw[raw.rfind("\n", 0, a) + 1:raw.find("\n", a)]
            item = [m[1] or m[2] for m in ITEM.finditer(plain(raw), 0, b)][-1:]
            if raw[a:b] != other and not LEFT_OUT.search(line) and item and item[0] not in ("begin", "drop"):
                found.add((a, b, f"{op}@{item[0]}", other))
    return found


def prepare(folder):
    shutil.copytree(NOTE / "code", folder / "code", ignore=shutil.ignore_patterns("target"))
    (folder / "tools").mkdir()
    shutil.copy(NOTE / "tools/kani.sh", folder / "tools")
    os.environ["JOBS"] = "1"
    os.environ.pop("CARGO_TARGET_DIR", None)
    for arch in ("x86-64", "aarch64"):
        code, _ = run(["bash", "tools/kani.sh", arch, "--harness", "::sample_passes"], folder, 1800)
        assert code == 0, "a harness fails before any change"


def judge(folder, name):
    """The harness of the changed function if it has one, and else those of its module."""
    old, text = (NOTE / name).read_text(), (folder / name).read_text()
    at = next(i for i, (a, b) in enumerate(zip(old, text + "\0")) if a != b)
    item = [m[1] or m[2] for m in ITEM.finditer(plain(old), 0, at)][-1]
    archs = ["aarch64"] if "aarch64" in name else ["x86-64"] if re.search("x86|avx", name) else ["x86-64", "aarch64"]
    own = f"{item}_passes_the_extents"
    proofs = {arch: (NOTE / f"code/src/kernels/frodo/{arch.replace('-', '_')}/kani_proofs.rs").read_text() for arch in archs}
    archs = [arch for arch in archs if f"fn {own}" in proofs[arch]] or archs
    harness = ("keccak::kani_proofs::" if "keccak/" in name else f"::{own}" if f"fn {own}" in proofs[archs[0]]
               else HARNESS.get(item, "frodo::"))
    for arch in archs:
        code, out = run(["bash", "tools/kani.sh", arch, "--fail-fast", "--harness", harness], folder, 1800)
        if re.search(r"^error", out, re.M):
            return "invalid", ""
        if code:
            return "killed", (re.findall(r"Failed Checks: (.*)", out) or ["cover"])[0][:80]
    return "survived", ""


SPECS = {"kani": (["code/src/kernels/frodo/*64.rs", "code/src/keccak/*64.rs", "code/src/keccak/x1_avx512.rs",
                   "code/src/keccak/mod.rs", "code/src/frodo/kernel.rs"], sites, prepare, judge)}
