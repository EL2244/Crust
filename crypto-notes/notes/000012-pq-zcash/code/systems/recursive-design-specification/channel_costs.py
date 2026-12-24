"""What copied tags and a long sleep cost the channel wallet, on the model of daily reads.

The tables, their sizes and the price of a private lookup are those of channel_wallet_reads.py.
"""

import os
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../wallets/file-keeping-wallet"))
from channel_wallet_reads import EP, FILL, G, HEADERS, Y, history, lists, pow2, rd, tables

RATES = (1, 12, 100)  # payments per second
BODIES, SYNCS = 2**21, 3  # bytes that a block allows for bodies; syncs per day
SERVICE_PROOF, SERVICE_READS, LIST = 133000, 4096, 8 * 32


def row(name, f, unit=1e6, digits=0):
    print(f"{name:66}", " / ".join(f"{f(r) / unit:.{digits}f}" for r in RATES))


def in_clear(epoch_bytes):
    """A day of fetching the open epoch's table at each sync, and the closed one once."""
    return (SYNCS * sum(FILL) / len(FILL) + EP) * epoch_bytes


def repeats(r):
    records, size = tables(r, 1, 30, 12, 1)["repeats"][:2]
    return records * size


def asleep(r, notes):
    """A year asleep, apart from the reads of absence."""
    return Y * (sum(rd(k, t, G[k], 1)[0] for k, t in tables(r, 1, 30, notes, 1).items()) + (HEADERS + lists(r)) / EP)


print("At", RATES, "payments per second")
row("17 copies of a first tag per sync, MB per day", lambda r: in_clear(repeats(r)))
print(f"  the same, with every block full of repeats, GB per day: {in_clear(4096 * BODIES) / 1e9:.0f}")

for notes in (8, 12):
    row(
        f"A year asleep with {notes} notes: reads of absence, % of all bytes",
        lambda r: 100 * Y * history(r, pow2(notes)) / (Y * history(r, pow2(notes)) + asleep(r, notes)),
        1,
        1,
    )
cost = Y * LIST + -(-8 * Y // SERVICE_READS) * SERVICE_PROOF
row(
    "  saved by the service for 8 notes, net of its lists and proof, %",
    lambda r: 100 * (Y * history(r, 8) - cost) / (Y * history(r, 8) + asleep(r, 8)),
    1,
    1,
)

waits = [8 + (-(h + 1)) % 8 for h in range(8)]
print(
    f"Blocks from a first contact to an anchor, 8 deep on the grid of 8, that covers it: {min(waits)} to {max(waits)}"
)
print(f"Notes that fit a post, at three words each: {2**14 // 3}")
