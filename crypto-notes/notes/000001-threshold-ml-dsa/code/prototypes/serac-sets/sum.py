#!/usr/bin/env python3
"""Sums up rows of serac's benchmark, read from standard input: one line for each cell. TIMES=yes adds processor time."""
import json
import os
import sys

cells = {}
for line in sys.stdin:
    row = json.loads(line)
    s = row["setting"]
    cells.setdefault((s["t"], s["n"], s["f"]), {})[row["what"]] = row
times = os.environ.get("TIMES") == "yes"
print("T of N, f | signatures | kB sent (least and most over keys); received; sent by a helper; sent per attempt | rounds | attempts, cores, nonces, kits"
      " | test, format | kB of a nonce | first signature, kB sent | key generation, kB sent; received, rounds" + " | ms of a party" * times)
for (t, n, f), rows in cells.items():
    v = lambda what, scale=1e3: rows[what]["value"] / scale if what in rows else float("nan")
    a, c, y, k, passed = (v(what, 1) for what in ("attempts-used", "cores-used", "nonces-used", "kits-used", "tests-passed"))
    sent = rows["bytes-later"]
    print(f"{t} of {n}, {f} | {sent['runs']} | {v('bytes-later'):.1f} ({sent['low'] / 1e3:.1f} to {sent['high'] / 1e3:.1f}); {v('in-bytes-later'):.1f};"
          f" {v('bytes-later-helper'):.1f}; {v('bytes-later') / a:.2f} | {v('rounds-online', 1):.2f} | {a:.2f}, {c:.2f}, {y:.3f}, {k:.2f}"
          f" | {passed / y:.3f}, {1 / passed:.3f} | {v('bytes-nonce'):.1f} | {v('bytes-first'):.0f}"
          f" | {v('bytes-key-batch'):.1f}; {v('in-bytes-key-batch'):.1f}, {v('rounds-key-batch', 1):.0f}".replace("nan", "-")
          + f" | {v('cpu-party', 1):.0f}" * times)
