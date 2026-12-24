"""Builds _steered_hints.c, runs it, and reads the stored grid of steered_hints.py."""
import os
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
from math import sqrt
from pathlib import Path

HERE, KEYS, FOLDER = Path(__file__).resolve().parent, 12, tempfile.TemporaryDirectory()
# Rows of w, weight of a challenge and hints from FIPS 204. The filter is Rime's (specs/rime.md, section 7), which sums 127 lags, read over all 255, and
# at ML-DSA-87 it is 1.5 times this, near (60 / 49)^2. SPREAD is the deviation of c t0 for a uniform t0 of 13 bits, sqrt(tau / 12) 2^13.
FORMATS = {"65": dict(ROWS=6, TAU=49, OMEGA=55, FILTER=4096, SPREAD="16554"), "87": dict(ROWS=8, TAU=60, OMEGA=75, FILTER=6144, SPREAD="(16554*1.10657)")}


@lru_cache(None)
def program(fmt):
    path = FOLDER.name + "/hints" + fmt
    flags = ["-D%s=%s" % x for x in FORMATS[fmt].items()]
    subprocess.run(["cc", "-O3", "-march=native", "-ffp-contract=off", *flags, "-o", path, str(HERE / "_steered_hints.c"), "-lm"], check=True)
    return path


def rate(attempts, log2_shifts, flips, five, row, stretch, parts, seed, fmt="65"):
    """(chance that the hints fit, its error over attempts, mean hints, mean hints on the first row), on twelve keys."""
    each, path = attempts // KEYS, program(fmt)
    one = lambda key: subprocess.run([path, *map(str, (key, each, log2_shifts, flips, five, row, stretch, parts, seed))], capture_output=True, text=True, check=True).stdout.split()
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        total, squares, hints, first = (sum(map(float, column)) / (each * KEYS) for column in zip(*pool.map(one, range(KEYS))))
    return total, sqrt((squares - total * total) / (each * KEYS)), hints, first


def stored():
    """{(format, residuals that add up or 0, five, row): (rate, error)} from _steered_hints.txt."""
    rows = [line.split() for line in (HERE / "_steered_hints.txt").read_text().splitlines() if not line.startswith("#")]
    return {(r[0], int(r[1]), int(r[2]), int(r[3])): (float(r[5]), float(r[6])) for r in rows}
