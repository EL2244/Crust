#!/usr/bin/env python3
"""The terms on the key in Lean's bounds on Gyre on a log, at the count of reads that Lean proves for their solvers.

Run: python3 gyre_log_reads.py
Pages: lean/GUIDE-moulin.md (Gyre on a log), lean/Gyre/Async/GUIDE.md, proofs/gyre-async.md (section 8), security/margins.md and ideas/methods/formal-methods.md.
Gyre.Async.Solvers.Lazily allows a solver 2^54 reads for each action, and HashedSeeded.Lazily 2^48. A term with L copies, work t and price 2^p has the plateau L t / 2^p
(security/margins.md, the work of the reductions). Prices are those of margins/tables.out. All figures are base-2 logarithms.
An attempt has three rounds of frames of its own: step 12 shows, and step 13 goes to the kings and back. A frame from an honest member takes a send and an arrival, and one
from a corrupt member takes one action. The steps that a session runs once for all its attempts are left out, so the counts of actions are low.
The program fails if a page gives the count of reads and does not name the form at the masks' width.
"""
import re
import sys
from math import log2
from pathlib import Path

CALC = Path(__file__).resolve().parents[1]
NOTE = CALC.parents[1]
table = (CALC / "margins/tables.out").read_text().splitlines()
price = lambda name, i: float(next(x for x in table if x.startswith(f"| {name} |") and x.count("|") > 7).split("|")[i])
KEY, KEY_SIEVE, MASKS, MASKS_SIEVE = price("ML-DSA-65, MLWE", 7), price("ML-DSA-65, MLWE", 8), price("Gyre's masks", 6), price("Gyre's masks", 7)
TRIES = -log2(float(re.search(r'"accept": ([\d.]+)', (CALC / "gyre/circuit.out").read_text())[1]))
n = 64 + TRIES
RUNS = {"9 honest beside 8 corrupt": 3 * 9 * (2 * 8 + 8), "17 honest": 3 * 17 * 2 * 16, "25 honest": 3 * 25 * 2 * 24}
print(f"prices: key {KEY}, {KEY_SIEVE} with a quantum sieve; masks {MASKS}, {MASKS_SIEVE}; attempts at 2^64 signatures {n:.1f}")
print("run at 17 of 25 | actions, reads | gates a read | MLWE-65, masks' width, signer | with a quantum sieve | MLWE-65 and masks' width with a quantum sieve, at hashed digests | signatures at which MLWE-65 reaches 1")
for name, each in RUNS.items():
    a = n + log2(each)
    for gates in (log2(72), 20):
        t = a + 54 + gates
        print(f"{name} | {a:.1f}, {a + 54:.1f} | {gates:.1f} | {n + t - KEY:.1f}, {n + t - MASKS:.1f}, {t - KEY:.1f} | {n + t - KEY_SIEVE:.1f}, {n + t - MASKS_SIEVE:.1f}, {t - KEY_SIEVE:.1f}"
              f" | {n + t - 6 - KEY_SIEVE:.1f}, {n + t - 6 - MASKS_SIEVE:.1f} | {64 - (n + t - KEY) / 2:.1f}")
print(f"bits of an entry of 3,584 values of the session's field of degree 12: {log2(3584 * 12 * 23):.1f}")

plain = lambda text: re.sub(r"\$\x60|\x60\$|[{}\x60^ ]", "", text)
gives = lambda x: re.search(r"2(54|48)\+(4|2N)", plain(x))
untold = lambda x: gives(x) and "onLog" not in x
pages = [NOTE / "lean/GUIDE-moulin.md", NOTE / "lean/Gyre/Async/GUIDE.md", *NOTE.glob("proofs/gyre-async*.md"), *(NOTE / "lean/Gyre/Async").rglob("TOPS.txt")]
lines = [(p, x) for p in pages for x in p.read_text().splitlines()]
found = sorted({str(p.relative_to(NOTE)) for p, x in lines if untold(x)})
planted = untold("reads roughly $\x602^{54} + 2N_C\x60$ entries per action")
print(f"passages that give the count: {sum(bool(gives(x)) for _, x in lines)}; files where one does not name the form at the masks' width: {len(found)}", *found)
print(f"control, a planted passage is found: {bool(planted)}")
sys.exit(1 if found or not planted else 0)
