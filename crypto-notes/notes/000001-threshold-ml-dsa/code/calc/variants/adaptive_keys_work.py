"""The work of the draws at the start of Lemma K in proofs/pingo-adaptive-keys.md (section 2 and step 3), at 17 of 25.

Run: python3 adaptive_keys_work.py
Game (r) draws a set F among the n_f sets of at most f parties, and keeps it if all parties of F fail their key check.
It stops after 128 n_f draws. A check expands the pieces of one party and tests all its rests, so its price is taken as
one party's key generation, the rows cpu-party-keygen in benchmarks/rows/pingo.jsonl (one run each), at 3.8 GHz, the
highest clock of that processor. A party fails at the rate p, at most the union bound 0.06% in Table 3 of
proofs/pingo-keys.md. The empty set is always kept, so the mean number of draws is at most n_f.
"""
import json
from math import comb, log2
from pathlib import Path

N, F, CLOCK, RATE = 25, 8, 3.8e9, 0.0006
rows = map(json.loads, (Path(__file__).resolve().parents[3] / "benchmarks/rows/pingo.jsonl").read_text().splitlines())
seconds = [r["value"] / 1000 for r in rows if r["what"] == "cpu-party-keygen" and (r["setting"]["n"], r["setting"]["t"], r["setting"].get("keygen")) == (N, 17, "run")]
check = log2(max(seconds) * CLOCK)
sets = sum(comb(N, k) for k in range(F + 1))
size = sum(k * comb(N, k) for k in range(F + 1)) / sets
first = 1 + (F - 1) * RATE  # a draw goes on to a further party only if the first one failed
print(f"one key check: {len(seconds)} rows, {min(seconds) / 60:.0f} to {max(seconds) / 60:.0f} minutes of one core, at most 2^{check:.0f} cycles")
print(f"n_f = {sets:,} = 2^{log2(sets):.1f}; the cap on draws 2^{log2(128 * sets):.1f}; parties in a set: {size:.1f} in the mean, {F} at most")
print("log2 of the cycles | n_f draws | 128 n_f draws")
for name, checks in (("a draw stops at the first party that passes, in the mean", first), ("a draw checks all its parties, in the mean", size), (f"each draw makes {F} checks", F)):
    print(f"   {name}: {checks:.2f} checks | {log2(sets * checks) + check:.0f} | {log2(128 * sets * checks) + check:.0f}")
