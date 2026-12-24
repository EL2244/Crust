"""Graupel in three to four rounds: sessions of k attempts at once, in batches of k blocks, beside all but one corrupt.

Run: python3 at_once.py   (seconds)
Serves the comparisons near three rounds in proofs/frazil.md, ideas/test-hidden/frazil.md and ideas/across/small-groups.md.
A batch of k blocks holds 7k attempts, and a request names any unused attempts of its batch (specs/graupel.md, section 12.3), so it serves seven sessions of k.
Bytes follow Table 9 there, with no requests and no framing. Attempts for a signature (typed in costs.py, tested by attempts_finer.py) and the size of a lock come from costs.py,
and the core-seconds of a block from the stored row of the evaluator on eight threads. Five and 25 signers take the attempts of the next larger size in that table, so their prices err high.
A later signature finds the next batch ready, so rounds are those after the message. The last line prices a whole batch.
Controls: on one block the count returns the stored prices of costs.out and, with requests, the bytes received in the stored rows of the crate. Four at once on one block miss 3.2 rounds."""
import json
import sys
from pathlib import Path

HERE, bad, G = Path(__file__).resolve().parent, [], {}
exec((HERE / "costs.py").read_text().split("\nfor name, table, gate in")[0], G)
rows = {r["id"]: r["value"] for name in ("graupel", "graupel-fhe") for r in map(json.loads, (HERE.parents[2] / f"benchmarks/rows/{name}.jsonl").open())}
BLOCK = rows["graupel-fhe#cpu-block-threads8-kernel-avx512"] / 1e3
attempts = lambda t: G["STOCK"][min(k for k in G["STOCK"] if k >= t)]
ahead = lambda t, a: (64 + 48) * t + a * (64 * t + 2688)      # received for a batch of a attempts
after = lambda t: 48 * t + 5                                   # received for an attempt in a session


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name)
    bad.extend([] if holds else [name])


def batch(t, sets):
    """Per signature, for a batch that is spent in sessions of these sizes: kB sent, kB received, rounds, blocks."""
    a, miss = sum(sets), 1 - 1 / attempts(t)
    signed = sum(1 - miss**s for s in sets)
    sent = G["COIN"] + 64 + a * G["FIX"] + sum(G["online"](t, s, 1) for s in sets)
    back = ahead(t, a) + a * after(t)
    return sent / signed / 1e3, back / signed / 1e3, 3 * len(sets) / signed, a / 7 / signed


for k, sets in ((1, [1] * 7), (2, [2, 2, 2, 1]), (3, [3, 3, 1])):
    x = batch(17, sets)
    line = f"  {k}: {x[0]:.1f} kB, {x[2]:.2f} rounds, {x[3]:.3f} blocks a signature"
    check(f"control: one block in sessions of {sets} at 17 signers returns the stored line{line}", line + "\n" in (HERE / "costs.out").read_text())
row = lambda what: rows[f"graupel#{what}-t17-n25-f16-block7-threads8"]
x = 7 * row("in-bytes-offline") * row("accept"), row("in-bytes-online") * row("accept")
check(f"control: the crate received {x[0]:,.0f} B for a block and {x[1]:.0f} B for an attempt at 17 signers, the count with requests of 82 and 65 B",
      abs(x[0] / (ahead(17, 7) + 65 + 17) - 1) < 1e-4 and abs(x[1] / (after(17) + 65) - 1) < 1e-4)
x = batch(17, [4, 3])
check(f"control: one block in sessions of four and three takes {x[2]:.2f} rounds, over 3.2, for {x[0]:.1f} kB", x[2] > 3.25)
print(f"a block of seven attempts takes {BLOCK:.1f} core-seconds, so an attempt takes {BLOCK / 7:.1f}")
print("signers | k = 2, 3, 4: kB sent; received, rounds, core-seconds in blocks")
for t in (2, 3, 5, 7, 17, 25, 67):
    print(f"   {t} | " + " | ".join(f"{x[0]:.1f}; {x[1]:.1f}, {x[2]:.2f}, {x[3] * BLOCK:.0f}" for x in (batch(t, [k] * 7) for k in (2, 3, 4))))
x = batch(17, [4] * 7)
print(f"a batch of four blocks at 17 signers: {4 / x[3]:.1f} signatures, {4 * BLOCK:.0f} core-seconds, {(G['COIN'] + 64 + 28 * G['FIX']) / 1e3:.0f} kB sent before the first message")
sys.exit(bool(bad))
