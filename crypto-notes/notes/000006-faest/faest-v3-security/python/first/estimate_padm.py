"""Estimates by sampling the probability that a last challenge is admissible.

The estimates and the derived parameters are compared with the paper's table tab:params.
"""

import ctypes
import math
import sys
from pathlib import Path

sys.path.append(str(Path(__file__).resolve().parents[1] / "bounds"))

import paper
from crt_tables import degrees
from faest import PARAMS, lib

SAMPLES = 20_000_000
lib.mc.argtypes = [ctypes.c_int] * 3
lib.mc.argtypes += [ctypes.c_long, ctypes.c_uint64, ctypes.POINTER(ctypes.c_long)]

table = {}
for seed, (name, (lam, _, ell, tau, grind, t_open, n_mult, size)) in enumerate(PARAMS.items(), 1):
    d, k, tau1 = degrees(lam, tau, grind)
    histogram = (ctypes.c_long * 2000)()
    lib.mc(tau, tau1, k, SAMPLES, seed, histogram)
    p_open = sum(histogram[: t_open + 1]) / SAMPLES
    error = math.sqrt(p_open * (1 - p_open) / SAMPLES)
    p_adm = p_open / 2**grind
    failure = 2**32 * math.log2(1 - (p_open - 5 * error) / 2**grind)
    print(
        f"{name:8} p_open {p_open:.5f} +- {error:.5f}, log2 p_adm {math.log2(p_adm):.2f}, "
        f"{1 / p_adm:.0f} tries on average, log2 of the failure probability below {failure:.3g}",
        flush=True,
    )
    leaves = sum(2**x for x in d)
    sizes = "+".join(f"{d.count(x)}{{\\times}}{x}" for x in sorted(set(d), reverse=True))
    derived = tau, sizes, leaves, (leaves - 1).bit_length(), ell + 10 * max(d), n_mult, size
    table[name] = [*map(str, derived), f"{p_open:.4f}", f"{math.log2(p_adm):.2f}"]
paper.compare("tab:params", table, paper.by_set("checks.tex", "tab:params"))
