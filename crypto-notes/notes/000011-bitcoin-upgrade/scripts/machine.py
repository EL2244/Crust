#!/usr/bin/env python3
"""Describe the machine that a timing ran on. Arguments are build commands to list with it."""

import re
import subprocess
import sys
import tempfile
from pathlib import Path

FEATURES = ["aes", "pclmulqdq", "avx2", "bmi2", "avx512f", "sha_ni", "vaes"]
# Dependent register additions run at one per cycle, so their rate is the clock of our own core.
CLOCK = r"""
#include <stdio.h>
#include <time.h>
int main(void) {
  for (int sample = 0; sample < 40; sample++) {
    unsigned long x = 0, y = 1;
    struct timespec a, b;
    clock_gettime(CLOCK_MONOTONIC, &a);
    for (int i = 0; i < 100000; i++) __asm__ volatile(".rept 1000\n add %1, %0\n .endr" : "+r"(x) : "r"(y));
    clock_gettime(CLOCK_MONOTONIC, &b);
    printf("%f\n", 1e8 / (1e9 * (b.tv_sec - a.tv_sec) + (b.tv_nsec - a.tv_nsec)));
  }
}
"""


def clock():
    """Forty measurements of the clock rate in GHz, in rising order."""
    with tempfile.TemporaryDirectory() as tmp:
        subprocess.run(["gcc", "-O2", "-xc", "-", "-o", f"{tmp}/clock"], input=CLOCK, text=True, check=True)
        return sorted(map(float, subprocess.check_output(f"{tmp}/clock").split()))


def describe(*builds):
    info = Path("/proc/cpuinfo").read_text()
    field = lambda name: re.search(rf"(?m)^{name}\s*: (.*)", info)[1]
    flags, ghz = field("flags").split(), clock()
    return [
        f"CPU: {field('model name')}, family {field('cpu family')}, model {field('model')}, "
        f"stepping {field('stepping')}",
        f"Clock, measured on one core: median {ghz[20]:.2f} GHz, highest {ghz[-1]:.2f} GHz",
        "Instruction sets: " + ", ".join(f if f in flags else f"no {f}" for f in FEATURES),
        "Compiler: " + subprocess.check_output(["gcc", "--version"], text=True).splitlines()[0],
        *(f"Build: {b}" for b in builds),
    ]


if __name__ == "__main__":
    print(*describe(*sys.argv[1:]), sep="\n")
