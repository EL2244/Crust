"""What products by carries take off a later signature of unaided Moulin at 17 of 25 (ideas/test-hidden/preprocessing-ladder.md, "ML-DSA's own ring").

Run: python3 engine_carries_saving.py   (under a minute)
The counts are those of engine_carries_recount.py, which prints both totals to three digits. This script prints their difference before rounding, on the ring and on modules.
Bytes are those that one party sends, in batches of 32 on the standard key, with repeats of failed sessions and attempts. The saving on one batch is set beside the rows
bytes-batch of benchmarks/rows/moulin-unaided.jsonl, which the crate measured on the ring. Round 3 has the same fields on modules, so the count gives both forms one saving,
and only that on the ring is measured. Control: one more bit in each digit of a carry misses these rows.
"""
import json
import sys
from importlib import import_module
from pathlib import Path

import _carries_count as K

M, O = import_module("_carries_moulin"), import_module("_carries_others")
ROWS = Path(__file__).resolve().parents[3] / "benchmarks" / "rows" / "moulin-unaided.jsonl"
rows = {r["id"].split("#")[1]: r["value"] for r in map(json.loads, ROWS.read_text().splitlines())}
name = "bytes-batch-t17-n25-f16-batch32-key-standard"
measured = rows[name] - rows[name + "-products-carries"]
ring = lambda: [M.cell(17, 25, "small", how) for how in (K.old, K.new)]
batch = lambda a, b: a["runs"][32][0] - b["runs"][32][0]

a, b = ring()
for label, (x, y) in (("ring", (a, b)), ("modules", [O.moulin_modules(17, 25, new) for new in (False, True)])):
    print("later signature, %s: %.1f kB without carries, %.1f kB with them, %.1f kB less" % (label, x["one"][0] / 1e3, y["one"][0] / 1e3, (x["one"][0] - y["one"][0]) / 1e3))
share = (a["one"][0] - b["one"][0]) / batch(a, b)
print("a batch of 32 on the ring: %.1f kB less by the count and %.1f kB as measured; by the count a signature takes %.4f of a batch, which scales the measured saving to %.1f kB" % (batch(a, b) / 1e3, measured / 1e3, share, share * measured / 1e3))
near = lambda x: abs(x / measured - 1) < 0.001
good = near(batch(a, b))
print("ok  " if good else "FAIL", "the count meets the measured saving within 0.1%")
K.PLANT["digit"] = 11
planted = batch(*ring())
print("ok  " if not near(planted) else "FAIL", "control: with one more bit in each digit the count reads %.1f kB and misses it" % (planted / 1e3))
sys.exit(0 if good and not near(planted) else 1)
