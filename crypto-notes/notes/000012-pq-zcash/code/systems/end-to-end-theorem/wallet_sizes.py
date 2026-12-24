"""Bytes per cell on chain, the wallet's upload, and the calls of h that check a slot."""
import contextlib
import io
import sys

sys.dont_write_bytecode = True
with contextlib.redirect_stdout(io.StringIO()):
    from bound import SETS

CELL_DESIGN = 2250  # a one-cell body with a 512-byte memo
SHORT_STUBS = {100: 316, 112: 350, 120: 380, 124: 388}
COLUMNS = {100: (14, 23, 18), 112: (16, 25, 19), 120: (17, 26, 19), 124: (18, 27, 19)}  # cell t, key t, key r


def on_chain(stubs, nullifier=32):
    return CELL_DESIGN + 96 - 16 + 2 * (nullifier - 32) + stubs


def blocks(size):
    return size // 136 + 1


def body(rows, depths, messages, ports):
    """Bytes and calls for one body: salted columns, paths of 64-byte nodes, messages, ports, digests."""
    leaf, t = 32 + 2 * rows + 8, len(depths)
    size = t * leaf + 64 * sum(depths) + sum(messages) + 64 * ports + 4 * (32 + 8)
    calls = t * blocks(leaf) + sum(depths) + blocks(64 * (t + ports)) + sum(blocks(64 + m) for m in messages) + 4
    return size, calls


for name, (cell, key) in SETS.items():
    t_cell, t_key, r = COLUMNS[name]
    stubs = sum(cell[3]) + 2 * sum(key[3])
    c = body(576, [17 - node.bit_length() for node in range(t_cell, 2 * t_cell)],
             (8 * (512 + 93), 16 * 511, 6 * 768), 6)
    k = body(92, [8] * t_key, (8 * (160 + r), 16 * 319, 6 * 288), 1)
    print(f"{name}-bit set: on chain {on_chain(stubs)} bytes, or {on_chain(SHORT_STUBS[name])} with short digests, "
          f"{on_chain(stubs) / CELL_DESIGN - 1:.0%} over the cell design; "
          f"bodies and stubs {(c[0] + 2 * k[0] + stubs) / 1e3:.0f} kB; calls in a slot {c[1] + 2 * k[1] + 2}")
print(f"wider variant: on chain {on_chain(750, 34)} bytes")
