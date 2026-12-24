#!/usr/bin/env python3
"""plant.py build|run: faults in copies of the crate for x86-64 (out/plant), which taint.sh steptaint has to report.

  branch     a branch on a byte behind an argument, at the entry of every routine: each routine has to be named in some configuration
  rust       a branch on a random byte beside a test that is declassified
  mode       MXCSR is not set
  left       the sampler leaves a secret 4096 bytes down the stack, two AVX-512 routines leave secrets in k3 and zmm31:
             the crate clears them, and nothing is reported
  stack      as left, and the stack is not cleared at the end of an operation
  registers  as left, and the masks and vector registers 16 to 31 are not cleared
"""
import os, pathlib, re, shutil, subprocess, sys, tomllib
from concurrent.futures import ThreadPoolExecutor

here, (step,) = pathlib.Path(__file__).resolve().parent, sys.argv[1:]
note = lambda fault: here / f"out/plant/{fault}/notes/note"
# The argument and the offset of a byte that depends on an input
WHERE = {"sample|keccak": (0, 0), "sponge2": (0, 200), "": (1, 0)}


def change(file, old, new):
    text, n = re.subn(old, new, file.read_text(), flags=re.M)
    assert n, (file, old)
    file.write_text(text)


def enter(file, code):
    change(file, r"^(fastfrodo_\w+:.*)$", lambda m: m[1] + "\n" + code)


def build(fault):
    top, src = note(fault), note(fault) / "code/src"
    shutil.rmtree(top / "code", ignore_errors=True)
    shutil.copytree(here / "../../code", top / "code", ignore=shutil.ignore_patterns("target"))
    shutil.copytree(here, top / "bench/ct", ignore=shutil.ignore_patterns("out", "results"), dirs_exist_ok=True)
    shutil.copy(here / "../../rust-toolchain.toml", top)
    if not (top / "../../tools").exists():
        (top / "../../tools").symlink_to((here / "../../../../tools").resolve())
    if fault == "branch":
        for file in src.glob("*/asm/x86_64/*.s"):
            i, at = next(w for name, w in WHERE.items() if re.search(name, file.name))
            enter(file, f"testb $1, {at}(%{('rdi', 'rsi')[i]})\njz 77f\nnop\n77:")
    if fault == "rust":
        change(src / "rng.rs", r"^    if dest.len\(\) >= ZERO_CHECK_MIN_LEN && all_zero", "    if dest[3] & 1 == 1 { core::hint::black_box(0); }\n" + r"\g<0>")
    if fault == "mode":
        change(src / "kernels/frodo/x86_64.rs", "STEADY: u32 = 0x1fbf", "STEADY: u32 = 0x1f80")
    if fault in ("left", "stack", "registers"):
        enter(src / "frodo/asm/x86_64/sample.s", "mov (%rdi), %rax\nmov %rax, -4096(%rsp)")
        enter(src / "frodo/asm/x86_64/sponge2.s", "vmovdqu64 200(%rdi), %zmm15\nvptestmq %zmm15, %zmm15, %k3")
        change(src / "keccak/asm/x86_64/sha3_keccak_f1600_x1_avx512.s", r"^\s*ret$", "vmovdqu64 (%rdi), %zmm31\nret")
    if fault == "stack":
        change(src / "frodo/mod.rs", r"else \{ 12 \* 1024 \}", "else { 0 }")
    if fault == "registers":
        change(src / "kernels/scrub.rs", r"imp::zero_extended_vector_registers\(t\);", "let _ = t;")
    subprocess.run(["bash", top / "bench/ct/build.sh", "x86_64"], cwd=top, check=True, capture_output=True)


def run(job):
    fault, configuration, only = job
    lib = note(fault) / "bench/ct/out/x86_64/0/whole.so"
    return subprocess.run(["bash", here / "taint.sh", "steptaint", configuration], capture_output=True, text=True,
                          env={**os.environ, "LIB": lib, "ONLY": only, "WORKERS": "1", "STEPTAINT_HELD": "1"}).stdout


if step == "build":
    list(map(build, ("branch", "rust", "mode", "left", "stack", "registers")))
    sys.exit()
WANT = {"rust": "a branch too many|\n +branch: ", "mode": "MXCSR: ", "left": "PASS", "stack": "stack [1-9]", "registers": r"held .*, f+\] \[0, 0, 0, ff"}
every, one = "aesni vaes clx icx spr gnr zen4", "spr"
jobs = [("branch", c, " 640-.* (generate|decapsulate-with)") for c in every.split()] + [(f, one, " 640-AES " + ("en" if f == "rust" else "de") + "capsulate-with") for f in WANT]
missing = {k["symbol"] for k in tomllib.load(open(here / "../../lean/kernels.toml", "rb"))["kernel"] if k["arch"] == "x86_64"}
bad = False
with ThreadPoolExecutor(int(os.environ.get("WORKERS", 4))) as pool:
    for (fault, configuration, _), text in zip(jobs, pool.map(run, jobs)):
        if fault == "branch":
            named = sorted(set(re.findall(r"^ +branch: (fastfrodo_\w+)", text, re.M)))
            missing -= set(named)
            print(fault, configuration, *(n.removeprefix("fastfrodo_") for n in named))
        else:
            first = text if fault == "left" else text.split("\n==")[0]
            found = re.search(WANT[fault], first) and ("FAIL" in text) != (fault == "left")
            bad |= not found
            print(fault, configuration, "as expected" if found else "NOT as expected")
print("FAIL" if bad or missing else "PASS", *sorted(missing))
sys.exit(bool(bad or missing))
