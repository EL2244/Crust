#!/usr/bin/env python3
"""lower.py CODE TARGET OUT: clang's LLVM IR of c/, linked, after promotion of locals.  The machines are given bodies that call functions of other names."""
import glob, os, re, subprocess, sys, tempfile, shutil
code, target, out = sys.argv[1:4]
t = tempfile.mkdtemp()
fields = ["neon384", "neon521", "sve384", "sve521", "words384"] if target.startswith("aarch64") else ["mulx384", "mulx521", "avx2384", "avx2521", "ifma384", "ifma521", "ifma128384", "ifma128521"]
open(f"{t}/machines.c", "w").write('#include "machine.h"\n' + "".join(f"machine fastp_run_{f}, machine_{f};\nint fastp_run_{f}(const uint64_t *p, uint64_t *m, const uint64_t *t, const uint8_t *a, const uint8_t *b, uint8_t *o) "
    f"{{ return machine_{f}(p, m, t, a, b, o); }}\n" for f in fields))
parts = []
for f in sorted(glob.glob(f"{code}/c/*.c")) + [f"{t}/machines.c"]:
    parts.append(f"{t}/{os.path.basename(f)}.bc")
    subprocess.run(["clang-18", f"--target={target}", *["-moutline-atomics"] * target.startswith("aarch64"), "-std=c99", "-O2", "-Xclang", "-disable-llvm-passes", "-fno-discard-value-names", f"-I{code}/c", f"-I{code}/asm", "-c", "-emit-llvm", f, "-o", parts[-1]], check=True)
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + "/../Rust")
import refuse
for p in parts: refuse.library(subprocess.run(["llvm-dis-18", p, "-o", "-"], capture_output=True, text=True, check=True).stdout)
subprocess.run(["llvm-link-18", "-o", f"{t}/a.bc"] + parts, check=True)
keep = os.environ.get("KEEP") or "fastp_init,fastp_prepare_key,fastp_prepare_peer,fastp_cpu,fastp_public_key,fastp_ecdh,fastp_sign,fastp_verify,fastp_verify_prepared,fastp_ecdh_prepared"
subprocess.run(["opt-18", "-S", f"--internalize-public-api-list={keep}", "-passes=internalize,always-inline,function(lower-expect,sroa,dce),globaldce,strip-dead-prototypes", f"{t}/a.bc", "-o", f"{t}/b.ll"], check=True)
strip = bool(os.environ.get("STRIP"))
text = open(f"{t}/b.ll").read()
for n in set(re.findall(r"!srcloc (!\d+)", text)): text = re.sub(f"(?m)^{n} = .*", f"{n} = !{{i64 0}}", text)      # places in the source move with its comments
with open(out, "w") as f:
    for l in text.splitlines(True):
        if not re.match(r";|source_filename|$" + r"|!|attributes| *call void @llvm\.lifetime" * strip, l):
            f.write(l if l[0] == "@" else re.sub(r" +; preds = .*" + r"|(, ![a-z.]+ !\d+| #\d+)+(?=( \{)?$)" * strip, "", l))
shutil.rmtree(t)
