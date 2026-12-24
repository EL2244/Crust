#!/usr/bin/env python3
"""Build bench.c and time FAEST, NAEST and our variant (Chapter 16). Takes about 15 minutes."""

import json
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.append(str(Path(__file__).resolve().parent.parent))
import crt
import machine
from params import STANDARD, sign_ms, size, tries

BUILDS = {
    "optimized": "-O3 -maes -mpclmul -mavx2 -mbmi -mbmi2 -mtune=skylake",
    "portable": "-O3 -fno-tree-vectorize -DPORTABLE",
}
ROUNDS = 250  # sets are timed in turn, many times over, to filter out other load on the machine
PUBLISHED_MS = {
    "FAEST-128s": (2.172, 1.679),
    "FAEST-128f": (0.352, 0.239),  # sign, verify: specification, Table 9.1
    "FAEST-EM-128s": (1.532, 1.176),
    "FAEST-EM-128f": (0.307, 0.190),
}
PUBLISHED_MCYCLES = {
    "FAEST-128s": (10.6, 8.1),
    "FAEST-128f": (1.7, 1.2),
    "FAEST-EM-128s": (7.5, 5.7),
    "FAEST-EM-128f": (1.5, 0.9),
}
SETS = [
    *STANDARD.values(),
    ("em", 14, 15, 94),
    ("em", 11, 16, 98),
    *[(f"{name}-{p[0]}", *p[1:]) for name in ("naest2", "naest3", "variant") for p in STANDARD.values()],
]

print(*machine.describe(*(f"gcc {flags} bench.c" for flags in BUILDS.values())), "", sep="\n")
with tempfile.TemporaryDirectory() as tmp:

    def run(build, *args):
        return json.loads(subprocess.check_output([f"{tmp}/{build}", *map(str, args)], cwd=tmp))

    for build, flags in BUILDS.items():
        subprocess.check_call(
            ["gcc", *flags.split(), Path(__file__).with_name("bench.c"), "-o", f"{tmp}/{build}"]
        )
    for p in SETS:
        crt.write(*p[1:3], tmp)
    best = {}
    jobs = [(build, p) for p in SETS for build in BUILDS] * ROUNDS
    for job, new in zip(jobs, ThreadPoolExecutor(4).map(lambda job: run(job[0], *job[1], 0.25), jobs)):
        best[job] = {k: min(v, best.get(job, new)[k]) for k, v in new.items()}

    print(
        "Signing times are expected values. 'observed_tries' is the mean over complete, verified signatures.\n"
    )
    print(
        "relation,tau,grinding_bits,t_open,bytes,sign_ms,verify_ms,portable_sign_ms,portable_verify_ms,"
        "portable_block_s,predicted_tries,observed_tries,signatures"
    )
    for p in SETS:
        work = tries(*p[1:])
        n = 400 if work < 1e5 else 150 if work < 1e6 else 30
        full = run("optimized", *p, 0, n)
        assert full["bytes"] == size(*p)
        times = [f"{t:.2f}" for b in BUILDS for t in (sign_ms(best[b, p], *p[1:]), best[b, p]["verify_ms"])]
        times.append(f"{4000 * best['portable', p]['verify_ms'] / size(*p):.1f}")
        print(*p, full["bytes"], *times, round(work), full["mean_tries"], n, sep=",", flush=True)

print("\nOur times divided by the designers' times on a Core Ultra 9 285H (up to 5.4 GHz)")
for name, p in STANDARD.items():
    t, (sign, verify) = best["optimized", p], PUBLISHED_MS[name]
    print(f"{name}: sign {sign_ms(t, *p[1:]) / sign:.2f}, verify {t['verify_ms'] / verify:.2f}")

ghz = machine.clock()[-1]
print(f"\nMillions of cycles to sign and verify, ours at {ghz:.2f} GHz and the designers'")
for name, p in STANDARD.items():
    t, (sign, verify) = best["optimized", p], PUBLISHED_MCYCLES[name]
    print(f"{name}: sign {sign_ms(t, *p[1:]) * ghz:.1f}, {sign}; verify {t['verify_ms'] * ghz:.1f}, {verify}")

print("\nVerification times of our variant, divided by those of three-call NAEST")
for name, p in STANDARD.items():
    ours, theirs = (best["optimized", (f"{x}-{p[0]}", *p[1:])]["verify_ms"] for x in ("variant", "naest3"))
    print(f"{name}: {ours / theirs:.3f}")
