"""Proofs between a request and its release, for the slowest wallet.

One host makes every proof, by the steps of Sections A.5, A.8 and A.9.5. Every
mask needs 15 signatures, and the inputs are old. Each proof is charged as the
slowest step that the prototype timed. The ML-DSA circuits add to every step what
they add to Pay.
"""
import os
from math import ceil

TIMES = os.path.join(os.path.dirname(os.path.abspath(__file__)), "prototype", "times")


def slowest(part, wanted):
    with open(os.path.join(TIMES, part + ".out")) as f:
        rows = [line.split("\t") for line in f]
    return max(float(ms) for key, ms in rows if wanted(key)) / 1000


STEP = slowest("sync", lambda k: k in [f"small.step.{s}.ms" for s in ("flat", "mg", "tail", "arr")])
EXTRA = slowest("mldsa", lambda k: k == "mldsa_f_pay_ap") - slowest("wallet", lambda k: k == "pay_new")
STEP_ML = max(STEP + EXTRA, slowest("mldsa", lambda k: k.startswith("mldsa_f") and k.endswith("_step")))
SIGNERS = 15
UNION = 2       # a plain join, and Pick above it


def ready(c):
    return min(c, 16) + 1


def anchored(c):
    """The earlier cells, two in a proof, and Pay."""
    return ceil((c - 1) / 2) + 1


def mixes(masks):
    """Co steps that merge parts four at a time."""
    return 0 if masks == 1 else ceil(masks / 4) + mixes(ceil(masks / 4))


def preimage(c, masks):
    """SigF checks four signatures and has no child. Each Co checks one, and
    walks six cells in the same proof."""
    if c == masks == 1:
        return ready(c) + 1 + (SIGNERS - 5) + UNION + anchored(c)  # Pay checks the last
    part = 1 + max(SIGNERS - 4, ceil(c / 6))
    unions = masks                  # of the parts, and of the bundle fact with the cache
    return ready(c) + masks * part + unions * UNION + mixes(masks) + anchored(c)


def mldsa(c, masks):
    """ml and mlw for each signature. Each Co imports two, and the first chain
    starts on the cache."""
    if c == masks == 1:
        return ready(c) + 2 * SIGNERS + (SIGNERS - 1) // 2 + anchored(c)
    part = 2 * SIGNERS + max(ceil(SIGNERS / 2), ceil(c / 6))
    return ready(c) + masks * part + (masks - 1) * UNION + mixes(masks) + anchored(c)


print(f"Proofs, and seconds at {STEP:.3f} s each, or {STEP_ML:.3f} s with the ML-DSA circuits")
for c, masks in ((1, 1), (1, 3), (60, 16)):
    a, b = preimage(c, masks), mldsa(c, masks)
    print(f"  {c} cell(s), {masks} mask(s): preimage-proof signature {a}, {a * STEP:.1f} s;"
          f" ML-DSA-87 {b}, {b * STEP_ML:.1f} s")
