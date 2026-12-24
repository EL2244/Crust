"""What builders and other nodes need, from the measured costs (Appendix F)."""
import sys
from math import exp
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent.parent))
from measured import measured as M

BLOCK, YEAR, REFRESH = 75, 365.25 * 86400, 5     # a builder closes a new template every 5 s
CELL, STRIPPED, SLOTS = (2300, 3200), 270, 4096   # one cell per payment: bytes on chain; slots of a shared proof
span = lambda f, unit="", d=0: f"{f(0):,.{d}f} to {f(1):,.{d}f}{unit}"


def batching(cells, i):
    """Core seconds per second for checking and batching."""
    batch = M["batch128_per_slot_ms"] if cells * BLOCK <= 4 * 128 else M["batch1024_per_slot_ms"]
    return cells * (M["check_wallet_among_ms"][i] + batch[i]) / 1e3


def closing(cells, i):
    """The same for closes, in the least class that holds a block, and for merges made in advance."""
    n = cells * BLOCK
    if n <= 16 * 1024:
        return M["close_16x1024_ms"][i] / 1e3 / REFRESH
    if n <= 512 * 1024:
        return M["close_512x1024_ms"][i] / 1e3 / REFRESH * n / (512 * 1024)
    early = cells / (16 * 1024) * M["merge16_ms"][i] / 1e3
    return early + (M["close_join256_ms"][i] + M["merge256_ms"][i]) / 1e3 / REFRESH


print("The plain flood, at one builder")
for name, cells in (("100", 100), ("5,000", 5000), ("50,000", 50_000)):
    print(f"  {name} per second: {cells * M['upload_bytes'] / 1e6:,.0f} MB per second, "
          + span(lambda i: batching(cells, i) + closing(cells, i), " cores", 1))
print("  four builders at 50,000:", span(lambda i: 4 * (batching(50_000, i) + closing(50_000, i)), " cores"))
print("  a second check of each proof alone adds", span(lambda i: 5000 * M["check_wallet_alone_ms"][i] / 1e3, " cores at 5,000,"),
      span(lambda i: 50_000 * M["check_wallet_alone_ms"][i] / 1e3, " at 50,000"))
close = [(M["close_join256_ms"][0] + last) / 1e3 for last in (0, M["merge256_ms"][0])]   # one part, without or with the last merge
print(f"  a close of {256 * 16 * 1024 / 1e6:.1f} million slots takes", span(lambda i: close[i], " s;", 1),
      "blocks mined before it ends:", span(lambda i: 100 * (1 - exp(-close[i] / BLOCK)), "%"))

# A shared proof is priced as a masked step: the size and time of a block proof. A place costs what a batch costs in the large close.
slot = 32 + M["block_proof_bytes"] / SLOTS
place = [t / 512 / 1e3 for t in M["close_512x1024_ms"]]
cells = 50_000
aggregators = lambda i: batching(cells, i) + cells / SLOTS * M["block_proof_ms"][i] / 1e3
builder = lambda i: cells * BLOCK / SLOTS * place[i] / REFRESH
print("Shared proofs")
print(f"  a slot takes {slot:.0f} bytes; a builder at 50,000 per second reads", span(lambda i: 50_000 * (CELL[i] + slot) / 1e6, " MB per second"))
print("  at 50,000 per second: aggregators", span(aggregators, " cores;"), "each builder", span(builder, ";"),
      "with four builders", span(lambda i: aggregators(i) + 4 * builder(i)))
print("  one place, or one proof regrouped:", span(lambda i: 1e3 * place[i], " ms"))

print("Nodes at 50,000 one-cell payments per second")
print("  full node reads", span(lambda i: 50_000 * (CELL[i] + slot) / 1e6, " MB per second,"), "keeps",
      span(lambda i: 1152 * BLOCK * 50_000 * CELL[i] / 1e12, " TB of blocks at depth 1,152"))
print(f"  entry nodes take in {50_000 * M['upload_bytes'] / 1e9:.1f} GB per second, and send",
      span(lambda i: 50_000 * M["upload_bytes"] / (0.75, 2 / 3)[i] / 1e9, " GB if a quarter to a third of the draws fail", 1))
print("  an archive keeps", span(lambda i: 50_000 * YEAR * CELL[i] / 1e15, " PB per year;", 1),
      f"nullifiers grow by {50_000 * YEAR * 64 / 1e12:.0f} TB")
for rate in (100, 5000, 50_000):
    print(f"  a wallet that scans all envelopes at {rate:,} per second reads",
          span(lambda i: rate * (CELL[i] - STRIPPED) / 1e6, " MB per second,", 1),
          span(lambda i: rate * (CELL[i] - STRIPPED) * 86400 / 1e9, " GB per day"))
