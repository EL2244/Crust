#!/usr/bin/env python3
"""Verification times for typical signatures, and with AVX-512 enabled (Appendix J)."""

import re
import subprocess
import sys
import tempfile

sys.path += ["..", "../faest"]
import crt
import machine

HASH, FAEST = "g++ -O3 hashsig.cpp", "gcc -O3 ../faest/bench.c"
AVX2, AVX512 = "-mavx2 -mbmi2", "-march=skylake-avx512"
CONTROL = "-march=skylake"  # the same as AVX512, without those instructions
SHRINCS, SLH_DSA, EM = "bench 45 5 16 35 0 10 81920 0", "bench 63 7 16 35 0 14 57344 0", "em 17 8 105 0.3"
AES = "aes 17 8 108 0.3"
CASES = [
    ("SHRINCS, worst case", f"{HASH} {AVX2}", SHRINCS),
    ("SHRINCS, worst case, AVX-512", f"{HASH} {AVX512}", SHRINCS),
    ("SHRINCS, typical", f"{HASH} {AVX2} -DTYPICAL", SHRINCS),
    ("SLH-DSA-SHA2-128s, typical", f"{HASH} {AVX2} -DTYPICAL", SLH_DSA),
    ("FAEST-EM-128f", f"{FAEST} {AVX2} -maes -mpclmul -mbmi -mtune=skylake", EM),
    ("FAEST-EM-128f, AVX-512", f"{FAEST} {AVX512}", EM),
    ("SHRINCS, worst case, control", f"{HASH} {CONTROL}", SHRINCS),
    ("FAEST-EM-128f, control", f"{FAEST} {CONTROL}", EM),
    ("FAEST-128f", f"{FAEST} {AVX2} -maes -mpclmul -mbmi -mtune=skylake", AES),
]

print(*machine.describe(*dict.fromkeys(build for _, build, _ in CASES)), "", sep="\n")
ms = []
with tempfile.TemporaryDirectory() as tmp:
    crt.write(17, 8, tmp)
    for name, build, args in CASES:
        subprocess.check_call([*build.split(), "-o", f"{tmp}/bench"])
        runs = [
            subprocess.check_output([f"{tmp}/bench", *args.split()], text=True, cwd=tmp) for _ in range(40)
        ]
        # Each run signs another message, so for typical signatures we take the median run.
        times = sorted(float(re.search(r'verify(?:=|_ms": ?)([\d.]+)', r)[1]) for r in runs)
        best = times[len(times) // 2 if "TYPICAL" in build else 0]
        print(f"{name:30} {best:.3f} ms")
        ms.append(best)

print(f"\nTime saved by AVX-512: SHRINCS {1 - ms[1] / ms[6]:.0%}, FAEST-EM-128f {1 - ms[5] / ms[7]:.0%}")
print(f"FAEST-EM-128f divided by SLH-DSA-SHA2-128s, typical: {ms[4] / ms[3]:.1f}")
print(f"FAEST-EM-128f and FAEST-128f divided by SHRINCS, typical: {ms[4] / ms[2]:.1f}, {ms[8] / ms[2]:.1f}")
