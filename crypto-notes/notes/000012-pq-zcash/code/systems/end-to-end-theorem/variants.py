"""The further figures of Appendices C and D. Uses bound.py, and bits.py of ledger-theorem-no-oracle (the companion)."""
import contextlib
import io
import sys
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.append(str(Path(__file__).resolve().parent.parent / "ledger-theorem-no-oracle"))
import bits as companion

with contextlib.redirect_stdout(io.StringIO()):
    from bound import SETS, bits, kappa_long, kappa_short

for name in SETS:
    print(f"{name}-bit set, bound reaches 1: long block proof {bits(name, kappa_long, 1)}; "
          f"short {bits(name, kappa_short, 1)}")

SETS[112] = [(n, errors, b, [size + 1 for size in digests]) for n, errors, b, digests in SETS[112]]
print("112-bit set, digests one byte longer, short block proof, undo cost 8:", bits(112, kappa_short, undo=8))

# Unlimited grinding and 64-byte digests leave only the block proof's error and the time-T terms.
SETS[124] = [(n, errors, [200] * 4, [64] * 4) for n, errors, _, _ in SETS[124]]
print(f"ceiling with 32-byte values: long block proof {bits(124, kappa_long)}; short {bits(124, kappa_short)}")

for label, types in (("supply integrity and spend authority", "ck"), ("supply integrity alone", "c")):
    widths = [min(w for w in range(30, 65)
                  if companion.tot(x, companion.SET[x], companion.DL[x], "L", types=types, w=8 * w) <= 0.5)
              for x in companion.SET]
    print(f"least width in bytes, companion bound, {label}:", *widths)


def wider(x, key_grinding, key_digests):
    """The companion bound at time 2^x for the wider variant, given the 124-bit set's round errors."""
    T = 2.0 ** x

    def work(size):
        return 2.0 ** companion.W(8 * size, 1, "L")

    cell, key = companion.cell(18), companion.key(27, 8, 20)
    total = T * 2.0 ** -132 + 5 * T * T * 2.0 ** -272  # the block proof's assumed error
    total += T / work(34) + 2.25 * T * T * 2.0 ** -512  # nullifiers; identifiers
    total += (key["l"] + 2) * 2.0 ** 100 * T * 2.0 ** -256  # seeds and salts of 2^100 keys and approvals
    total += T * T * 2.0 ** (-8 * key_digests[0] - 2)  # a simulated first digest that is not fresh
    worst = 0
    for proof, replays, grinding, digests in ((cell, 3 * (cell["l"] + 1), (22, 15, 16, 20), (60, 61, 61, 60)),
                                              (key, key["l"] + 3, key_grinding, key_digests)):
        total += T / work(digests[0]) + T / work(digests[3])
        for i in range(4):
            total += T / work(digests[i])
            collisions = 1 / work(digests[i]) + (i == 0) * replays / work(64)
            worst = max(worst, 2.0 ** -grinding[i] * T * (2.0 ** proof["e"][i] + T * collisions))
    return total + worst


for grinding, digests in (((14, 12, 14, 12), (62, 64, 64, 64)), ((16, 11, 13, 12), (61, 62, 62, 62))):
    x = max(n for n in range(1200, 1350) if wider(n / 10, grinding, digests) <= 0.5) / 10
    print(f"wider variant, key proof grinding {grinding}: stubs {242 + 2 * sum(digests)} bytes; {x} bits")
