"""Further figures of Sections 5 and 7: smaller success probabilities, the cap on spends, the ceiling of
the format, and the bytes of a payment with its share of the aggregate."""

import re
import sys
from pathlib import Path

from bits import DC, DL, SET, lam

SYSTEMS = Path(__file__).resolve().parent.parent
sys.path.append(str(SYSTEMS / "end-to-end-theorem"))
from long_block import size

TARGETS = (100, 112, 120)
DAY, YEAR, BLOCK_SECONDS = 86400, 365.25 * 86400, 75


def read(path, pattern):
    return float(re.search(pattern, (SYSTEMS / path).read_text(), re.M).group(1))


print("Level sets, log2 T at which the bound reaches 2^-e")
for e in (1, 20, 21, 22, 31):
    print(f"  e = {e}:", *(lam(SET[x], DL[x], "L", s0=2.0**-e) for x in TARGETS))
print("Guessing the victim among U keys, level set 112: U times the bound reaches 1/2 at")
for u in (19, 20, 21, 30):
    print(f"  U = 2^{u}:", lam(SET[112], DL[112], "L", s0=2.0 ** -(u + 1)))

print("Success bound, by the cap on spends")
for cap in (38, 39, 44, 46):
    lasts = [2**cap / rate for rate in (100, 50000)]
    print(
        f"  cap 2^{cap}:",
        *(lam(SET[x], DC[x], "C", cap=cap) for x in TARGETS),
        f"bits; lasts {lasts[0] / YEAR:.0f} years at 100 a second,"
        f" {lasts[1] / DAY:.0f} days or {lasts[1] / YEAR:.1f} years at 50,000",
    )

low, high = 120.0, 128.0
for _ in range(40):  # the terms common to all readings in Appendix C: T 2^-128 + (4 + 2.25 + 1) T^2 2^-256
    middle = (low + high) / 2
    if 2 ** (middle - 128) + 7.25 * 2 ** (2 * middle - 256) > 0.5:
        high = middle
    else:
        low = middle
print(f"The common terms alone reach 1/2 at log2 T = {low:.2f}")

ours = read("end-to-end-theorem/wallet_sizes.out", r"^112-bit set: on chain (\d+)")
cell = 2250  # a one-cell body, in Appendix E of the cell design
aggregate = size(1024, 1152) / 1024
merged = read("cell-design/traffic.out", r"block proofs ([\d.]+) MB a day") * 1e6 * BLOCK_SECONDS / DAY / 1024
print(
    f"Bytes a payment in blocks of 1,024: {ours:.0f} + {aggregate:.0f} = {ours + aggregate:.0f},"
    f" against {cell} + {merged:.0f} = {cell + merged:.0f} in the cell design,"
    f" or {100 * ((ours + aggregate) / (cell + merged) - 1):.0f}% more"
)
