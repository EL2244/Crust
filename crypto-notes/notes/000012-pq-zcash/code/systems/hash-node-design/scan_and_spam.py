"""Costs in notes/systems/hash-node-design.md that follow from measured times: the scan
(Section BS.4 and Appendix C), remaking a block proof and spam (Appendix D), and the slots
of a suffix tree after a wrong padding (Section E.3).
"""

import re
from contextlib import redirect_stdout
from io import StringIO
from math import ceil
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
with redirect_stdout(StringIO()):
    L = run_path(str(HERE / "loads.py"))
BLOCK, DAY, YEAR, E, SMALL, body = (L[k] for k in ("BLOCK", "DAY", "YEAR", "E", "SMALL", "body"))


def times(name):
    """Lines of the form key, tab, milliseconds."""
    rows = (line.split("\t") for line in (HERE / "prototype/times" / name).read_text().splitlines())
    return {r[0]: float(r[1]) for r in rows if len(r) == 2 and re.fullmatch(r"[\d.]+", r[1])}


kem = (HERE / "../../delivery/lwe-diversified-addresses/time.out").read_text()
trial = float(re.search(r"l34, avx2: Dec, valid median ([\d.]+) us", kem)[1]) * 1e-6
scan = times("blocks.out")["scan_per_cell"] * 1e-3
print("The scan, for one account and one ciphertext per payment")
for name, t in (("decryption with L34", trial), ("the prototype's whole scan", scan)):
    print(
        f"  {name}, {t * 1e6:.0f} us: at 100 per second {100 * DAY * t / 60:.0f} core-minutes a day,"
        f" {100 * YEAR * t / 3600:.0f} core-hours a year, {1000 * YEAR * t / 3600:.0f} in ten years;"
        f" at 50,000 per second {50_000 * t:.1f} cores"
    )

t = times("tower.out")
last = t["dn_step"] + t["top_step"] + t["seal_step"]
print("Remaking a block proof, in seconds")
for versions in (7_500, 15_000):
    slices = ceil(versions / 2048)
    assert slices <= 8  # so one step merges the slices
    print(
        f"  {versions:,} versions, {slices} slices: one core {(slices * t['wc_step'] + t['wm_step'] + last) / 1e3:.1f},"
        f" one core per slice {(t['wc_step'] + t['wm_step'] + last) / 1e3:.1f}"
    )

print("Spam by transactions of 60 cells, at depth 28")
payment, big = (body() + SMALL.obj) / (4 + 3 * 4), (body(60) + SMALL.obj) / 240
print(f"  bytes per fee unit: a payment on the highest default rung {payment:,.0f}, 60 cells {big:,.0f},")
print(f"  so eviction draws the payment {payment / big:.1f} times as readily")
proof = times("wallet.out")["cells60"] / 1e3
spare, whole = (SMALL.cap() - 4 * 100 * BLOCK) // 240 + 1, ceil(SMALL.cap() / 240)
print(
    f"  one proof {proof:.1f} s; {spare} per block take {spare * proof / BLOCK:.0f} cores,"
    f" {whole} take {whole * proof / BLOCK:.0f}"
)

print("Slots of a suffix tree whose number has its top bits set")
slots, end = 2 * E, E + 190
for levels in (1, 2):
    start = slots - slots // 2**levels
    print(f"  {levels} bits: from slot {start:,} of {slots:,}, so at most {max(0, end - start + 1)} blocks")
