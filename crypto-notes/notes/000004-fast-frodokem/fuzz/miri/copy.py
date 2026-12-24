#!/usr/bin/env python3
"""copy.py FOLDER: copies code/ and fuzz/ to FOLDER, without assembly, and builds the routines as native.so.
routines.rs stands between. The blocks that Kani leaves out are left out, and detection reports an Ice Lake
with all features, or the AT_HWCAP that it is given.
"""
import pathlib, platform, re, shutil, subprocess, sys

HERE = pathlib.Path(__file__).resolve().parent
KANI = [(r"not\(kani\)", "any()"), (r'(cfg\(|cfg_attr\(|"x86_64", )kani(?![^\n]*\n[^\n]*mod kani)', r"\1all()")]
NO_ASSEMBLY = [(r"core::arch::global_asm!\(.*?\n +\);", "")]
NO_PADS = [(r"crate::kernels::carry!\(.*?\);", "")]
CHANGES = {
    "kernels/mod.rs": KANI,
    "kernels/scrub.rs": KANI + [(r"use crate::kernels::kani_model::cleared as zero_below_sp;", "fn zero_below_sp(_: usize) {}")],
    "kernels/frodo/x86_64.rs": KANI + NO_ASSEMBLY,
    "kernels/frodo/aarch64.rs": KANI[:1] + NO_PADS,
    "keccak/x86_64.rs": NO_ASSEMBLY,
    "keccak/x1_avx512.rs": NO_ASSEMBLY,
    "keccak/aarch64.rs": KANI + NO_PADS,
    "cpu/x86_64.rs": [
        (r"(fn detected\(\) -> Features \{).*?\n\}", r"\1 features() }"),
        (r"(fn read\(\) -> Self \{).*?\n    \}",
         r"\1 Self { intel: true, signature: 0x606a0, leaf1_ecx: !0, leaf7_ebx: !0, leaf7_ecx: !0, xcr0: !0 } }"),
    ],
    "cpu/aarch64.rs": [
        (r"(fn read_and_set\(\) -> bool \{).*?\n    \}", r"\1 false }"),
        (r"(fn clear\(\) \{).*?\n    \}", r"\1}"),
        (r'#\[target_feature\(enable = "dit"\)\]', ""),
        (r"getauxval\(AT_HWCAP2\)", "AT_HWCAP2 | !0"),
    ],
    "lib.rs": [(r"\nmod sha3;", "\nmod routines;\nmod sha3;")],
}

out = pathlib.Path(sys.argv[1])
for folder in ("code", "fuzz"):
    shutil.copytree(HERE.parent.parent / folder, out / folder, dirs_exist_ok=True,
                    ignore=shutil.ignore_patterns("target", "out", "corpus", "artifacts", "tests"))
shutil.copy(HERE / "routines.rs", out / "code/src")
for name, changes in CHANGES.items():
    path = out / "code/src" / name
    text = path.read_text()
    for pattern, new in changes:
        text, count = re.subn(pattern, new, text, flags=re.S)
        assert count, (name, pattern)
    path.write_text(text)

arch = platform.machine()
files = sorted(out.glob(f"code/src/*/asm/{arch}/*.s"))
names = ["fastfrodo_" + ("frodo_" if "frodo/asm" in str(f) else "") + f.stem for f in files]
jump = "jmp" if arch == "x86_64" else "b"
(out / "native.s").write_text("".join(f".globl native_{n}\nnative_{n}: {jump} {n}\n" for n in names))
flags = [] if arch == "x86_64" else ["-march=armv8.2-a+crypto+dotprod"]
subprocess.run(["cc", "-shared", "-Wa,--noexecstack", *flags, out / "native.s", *files, "-o", out / "native.so"], check=True)
