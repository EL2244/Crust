"""Sets the output of the patched crate beside the counts of calc/variants/sets_yedoma_costs.py, at the engine's sizes for ML-DSA-65.

Run:  python3 table.py 44 | 87 | 87-least | 65 | 65-early  FILE...      (about a minute)
The files hold rows of the benchmark, all with one number of attempts at once, or lines of the example keys. Counts stand in brackets.
"""
import json
import re
import sys
from math import sqrt
from pathlib import Path

build, files = sys.argv[1], sys.argv[2:]
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "calc" / "variants"))
from _sets_profile import TODAY
from _sets_yedoma import plain87
from _sets_yedoma_costs import Cost, Par, Slots

BUILDS = {"44": lambda: Par(44), "87": lambda: Par(87), "87-least": plain87, "65": lambda: Par(65), "65-early": lambda: Par(65, stages=("wF", "K"))}
P = BUILDS[build]()
C = Cost(P, TODAY)
cells, keys, at_once = {}, [], 1
for line in (line for name in files for line in open(name)):
    if line.startswith('{"design"'):
        row = json.loads(line)
        at_once = row["setting"]["at-once"]
        cells.setdefault((row["setting"]["slots"] > 1, row["setting"]["n"], row["setting"]["f"], row["setting"]["slots"]), {})[row["what"]] = row
    elif line.startswith("keys "):
        keys.append(line.strip())

attempts, kept = C.wave(at_once)[:2]
beside = lambda got, count, digits=1: f"{got:.{digits}f} ({count:.{digits}f})"
gap = lambda got, count: 100 * (got / count - 1)
gaps, sums = [], [0, 0, 0]
if cells:
    print(f"holders, slots | signatures | kB sent; received, at {attempts:.3f} attempts | the same as run | rounds after the message, as run | rounds of a batch | attempts; kept parts for a signature")
for (_, n, f, slots), r in sorted(cells.items()):
    batch, v = r["bytes-attempt"]["setting"]["batch"], lambda what: r[what]["value"]
    count = Slots(P, TODAY, n, f, slots, K=batch).later(at_once) if slots > 1 else C.row(n, f, K=batch, k=at_once)
    sent, received, signed = v("bytes-attempt") * attempts / 1e3, v("in-bytes-attempt") * attempts / 1e3, r["attempts-used"]["runs"]
    gaps += [gap(sent, count["up"]), gap(received, count["down"])]
    sums = [sums[0] + signed, sums[1] + signed * v("attempts-used"), sums[2] + signed * v("kept-used")]
    print(f"{n}, {slots} | {signed} | {beside(sent, count['up'])}; {beside(received, count['down'])} | {v('bytes-later') / 1e3:.1f}; {v('in-bytes-later') / 1e3:.1f} | "
          f"{beside(v('rounds-online'), count['rounds'])} | {beside(v('rounds-offline'), count['ahead'], 0)} | {v('attempts-used'):.2f}; {v('kept-used'):.2f}")
if cells:
    error = sqrt(attempts * (attempts - at_once) / sums[0])
    print(f"all: {sums[0]} signatures, attempts {beside(sums[1] / sums[0], attempts, 3)} with a standard error of {error:.3f}, kept parts {beside(sums[2] / sums[0], kept, 3)}; "
          f"bytes lie {min(gaps):+.1f}% to {max(gaps):+.1f}% from the counts")
gaps = []
if keys:
    print("holders, slots | key generation: kB sent | received | rounds | failed runs | counts of the coefficients")
for line in keys:
    n, f, slots, sent, received, rounds, failed = map(int, re.match(r"keys (\d+) (\d+) (\d+): sent (\d+), received (\d+), rounds (\d+), failed (\d+)", line).groups())
    count = Slots(P, TODAY, n, f, slots).keygen() if slots > 1 else C.keygen(n, f)[0]
    gaps.append(gap(sent / 1e3, count))
    print(f"{n}, {slots} | {beside(sent / 1e3, count)} | {received / 1e3:.1f} | {rounds} | {failed} | {line.partition('counts ')[2]}")
if keys:
    print(f"all: bytes sent lie {min(gaps):+.1f}% to {max(gaps):+.1f}% from the counts")
