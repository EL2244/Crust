"""Attacks on the policy for shared proofs (Appendix F), in two small models, at 50,000 cells per second."""
import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent.parent))
from measured import measured as M

BLOCK, LOAD, PLACES = 75, 50_000, 4096
FEES = LOAD * BLOCK                   # fees of one block, in cells


def keeping(share, drawn, pulled, rng, payments=200_000):
    """A miner's aggregator is drawn with probability drawn, and others pull only a part of its proofs. What they
    lack waits for that miner's block, and is drawn again after any other block. Returns the miner's share of fees."""
    won = 0
    for _ in range(payments):
        while True:
            kept, mine = rng.random() < drawn and rng.random() >= pulled, rng.random() < share
            if mine or not kept:
                won += mine
                break
    return won / payments


rng = random.Random(1)
print("Keeping: share of the fees for a miner with 30% of the work")
for pulled in (0, 0.25, 0.5, 1):
    print(f"  its aggregator, others pull {pulled:.0%} of its proofs: {keeping(0.3, 0.3, pulled, rng):.1%}"
          f" (formula {0.3 / (1 - 0.21 * (1 - pulled)):.1%})")

cost = [t / 512 / 1e3 for t in M["close_512x1024_ms"]]
full = FEES / 4096
print(f"One transaction at a time: fees that use up the places and the time for regrouping ({full:.0f} full proofs per block)")
for cores in (0, 4, 16, 32):
    print(f"  {cores} cores: " + " to ".join(f"{(PLACES - full + cores * BLOCK / c) / FEES:.2%}" for c in reversed(cost)))
