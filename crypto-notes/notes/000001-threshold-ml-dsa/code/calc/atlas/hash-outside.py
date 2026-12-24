"""Numbers for proofs/atlas-estimates.md: from how many signers on flat Moraine is shorter than any aggregate whose verifier hashes.

Run:  python3 hash-outside.py              prints the figures and checks each of them
      python3 hash-outside.py --controls   takes the fast parameter set, a 40-byte hash input, six more bits of entropy
                                           and the measured rows of the registered form; each check must then fail

An aggregate whose verifier calls SHAKE as an oracle carries 6,140 bits for each counted signer at one call each, 759 bytes
at 2^64 calls a signer, and 750 bytes at 2^64 quantum calls in all (ideas/walls/aggregation-bounds.md). The size of flat Moraine at
category 1, with no digest and the small parameter set, comes from the count in aggregate/flat-small.py, for each number of
signers in the class that specs/moraine-flat.md, section 1, assigns, and we set it beside the measured rows
of benchmarks/designs. At category 3 we take the measured sizes of the flat form with a digest, and the size at 683
signers as an upper bound for fewer, since a proof of that class is no longer for fewer signers.
"""
import contextlib
import io
import os
import runpy
import sys
from math import ceil

CONTROLS = "--controls" in sys.argv
HERE = os.path.dirname(os.path.abspath(__file__))
with contextlib.redirect_stdout(io.StringIO()):
    whole = runpy.run_path(os.path.join(HERE, "..", "aggregate", "flat-small.py"))["whole"]

PROFILE = "fast" if CONTROLS else "small"
FLOORS = {"one call a signer": 6140 / 8, "2^64 calls a signer": 759, "2^64 quantum calls": 750}
LEAST = 40 if CONTROLS else 750
LOW = {17: 59499, 67: 75552, 171: 81949, 683: 93642}      # benchmarks/designs/moraine-flat.md, no digest, small set
HIGH = {17: 151336, 67: 190565, 171: 201138, 683: 232050}  # benchmarks/designs/agg-flat-digest.md, category 3
if CONTROLS:
    HIGH = {17: 246000, 67: 299200, 171: 312600, 683: 356000}  # the registered form at category 3
CATEGORY_3 = HIGH[683]
SIGNATURE_BITS, HIGH_BITS = 25590 + (6 if CONTROLS else 0), 6144  # entropy of a signature; the shown w1
failed, count = [], 0


def check(name, holds):
    global count
    count += 1
    print("ok  " if holds else "FAIL", name)
    if not holds:
        failed.append(name)


def flat(signers):
    """Bytes of flat Moraine: one proof up to 1,024 signers, and proofs side by side beyond."""
    full, rest = divmod(signers, 1024)
    size = full * whole(10, PROFILE, False, 1024)["bytes"]
    return size + (whole(next(n for n in (6, 8, 10) if rest <= 2**n), PROFILE, False, rest)["bytes"] if rest else 0)


sizes = {s: flat(s) for s in range(1, 4097)}
print("flat Moraine, kB at 43, 64, 65, 110, 171, 256, 257, 683, 1024 signers:",
      ", ".join(f"{sizes[s] / 1e3:.1f}" for s in (43, 64, 65, 110, 171, 256, 257, 683, 1024)))
crossing = {name: 1 + max(s for s in sizes if sizes[s] >= floor * s) for name, floor in FLOORS.items()}
for name, floor in FLOORS.items():
    print(f"{name}: {floor:.1f} bytes, {floor * 683 / 1e3:.0f} kB at 683; above flat Moraine from {crossing[name]} signers on,"
          f" above {CATEGORY_3 / 1e3:.1f} kB from {ceil(CATEGORY_3 / floor)} on")
print("measured at category 1, kB:", ", ".join(f"{LOW[s] / 1e3:.1f} at {s}" for s in sorted(LOW)))
print("measured at category 3, with a digest, kB:", ", ".join(f"{HIGH[s] / 1e3:.1f} at {s}" for s in sorted(HIGH)))
side_by_side = {k: k * sizes[ceil(683 / k)] for k in range(1, 17)}
most = max(k for k in side_by_side if side_by_side[k] < LEAST * 683) if side_by_side[1] < LEAST * 683 else 0
print("683 signers in k proofs side by side, kB:", ", ".join(f"{k}: {side_by_side[k] / 1e3:.0f}" for k in (1, 2, 4, 6, 7, 16)))
print(f"most proofs under the least floor: {most}")
print(f"bytes a signer: {sizes[683] / 683:.0f} at 683, {sizes[1024] / 1024:.0f} at 1,024")
print(f"bits that an inner proof keeps beside the shown w1: {SIGNATURE_BITS - HIGH_BITS}")
fixed = 1 - sizes[683] / 683 / (HIGH_BITS / 8)
print(f"share of the digits of w1 that a changed signer must fix to pass flat Moraine at 683, with a free proof: {fixed:.3f}")

check("each floor passes flat Moraine between 100 and 110 signers, and stays above it up to 4,096", all(100 <= s <= 110 for s in crossing.values()))
check("the count meets the measured sizes at 17, 67, 171 and 683 signers within 1%", all(abs(sizes[s] / LOW[s] - 1) < 0.01 for s in LOW))
check("category 3 has 191, 201 and 232 kB at 67, 171 and 683 signers", [round(HIGH[s] / 1e3) for s in (67, 171, 683)] == [191, 201, 232])
check("the floors pass the size at 683 from 303, 306 and 310 signers", [ceil(CATEGORY_3 / floor) for floor in FLOORS.values()] == [303, 306, 310])
check("the least floor gives over 500 kB at 683 signers", LEAST * 683 > 500e3)
check("four proofs side by side have 328 kB", round(side_by_side[4] / 1e3) == 328)
check("six proofs stay under the least floor, and seven do not", most == 6)
check("flat Moraine takes 137 bytes a signer at 683", round(sizes[683] / 683) == 137)
check("an inner proof keeps 19,446 bits a signer", SIGNATURE_BITS - HIGH_BITS == 19446)
check("a changed signer must fix 82% of the digits", round(fixed, 2) == 0.82)
print(f"\n{count - len(failed)} of {count} checks hold")
sys.exit(0 if len(failed) == (count if CONTROLS else 0) else 1)
