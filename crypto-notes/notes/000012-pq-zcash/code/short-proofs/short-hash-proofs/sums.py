"""The sums over heuristic steps (Appendix F.1) and the break-even counts of payments."""
import os, sys
from math import log2, sqrt

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "shared", "tachyon-sizes"))
import tachyon_sizes as tachyon


def bits(steps, on_blake3=0, second_shape=False, history=False):
    """log2 of the number of calls, 2^128 x, at which the sum a x^2 + b x reaches 1."""
    steps += second_shape
    a = (steps - on_blake3) / 2 + on_blake3 * 5 / 6 + 1 / 2 + history
    b = steps / 16 + history / 4096
    return 128 + log2((sqrt(b * b + 4 * a) - b) / (2 * a))


print("Bits: as in the table; with the second shape; with the history proof; with both")
for name, steps, on_blake3 in [
    ("two steps", 2, 0),
    ("three steps", 3, 0),
    ("three steps, one a batch proof", 3, 1),
    ("four steps, one a batch proof", 4, 1),
    ("five steps, one a batch proof", 5, 1),
]:
    row = [bits(steps, on_blake3, s, h) for h in (False, True) for s in (False, True)]
    print(f"  {name:40}" + "".join(f"{x:8.2f}" for x in row))

print("Least n from which P + body n is below Tachyon's block, with two new notes; the same with three")
for name, proof, body in [
    ("recursive design, plain proof", 59_800, 352),
    ("recursive design, commit-first, middle", 28_800, 352),
    ("recursive design, shortest terminal", 14_600, 352),
    ("tower design, top proof", 95_100, 348),
    ("tower design, terminal", 17_700, 348),
    ("ranked merges, wrap", 62_400, 348),
    ("ranked merges, terminal", 18_400, 348),
    ("cycle, seal", 59_600, 348),
    ("cycle, terminal", 14_200, 348),
]:
    row = [tachyon.draws_level(proof, body, actions) for actions in (3, 4)]
    print(f"  {name:40}" + "".join(f"{n:8}" for n in row))
