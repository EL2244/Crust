#!/usr/bin/env python3
"""The load from which a block of ours, without memos, is shorter than Tachyon's.

Each row takes the bytes of our block proof and of one payment from the page that it names."""

import sys

sys.dont_write_bytecode = True
import tachyon_sizes as tachyon

ROWS = (  # page, variant, block proof, payment
    ("short-proofs/commit-first-block-proof", "28 kB", 28_000, 352),
    ("short-proofs/commit-first-block-proof", "31 kB", 31_000, 352),
    ("short-proofs/commit-first-block-proof", "seal", 59_853, 352),
    ("short-proofs/shorter-proofs-priced", "48.8 kB", 48_800, 352),
    ("short-proofs/shorter-proofs-priced", "100.75 kB", 100_750, 352),
)

print("Payments per block, against Tachyon's payment with two new notes and with three")
for page, variant, proof, payment in ROWS:
    print(f"  {page + ', ' + variant:62}", *(f"{tachyon.draws_level(proof, payment, a):5}" for a in (3, 4)))

print("keys/either-order-signing: a 95.5 kB proof against Tachyon's proof, txids, keys and signatures")
for a in (4, 2):
    kept = tachyon.TXID + a * (tachyon.POINT + tachyon.SIGNATURE)
    print(f"  {a} actions: {(95_500 - tachyon.BLOCK_PROOF - tachyon.STAMP) / kept:.0f}")

print("Tachyon's proofs and txids, in kB, for payments of four actions")
for n in (910, 1_024, 1_820, 1_821, 7_500, 8_192):
    print(f"  {n:,}: {(tachyon.block(n, 4) - n * tachyon.body(4)) / 1e3:.0f}")
