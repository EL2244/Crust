"""Bytes of the two options of specs/gyre.md, B.9, by Tables B and C of proofs/gyre.md, section 10: the import of a stock key
(also for ideas/across/keys.md) and shared seeds.

Run: python3 options.py
The counts are those of engine.py, with no fault: bytes that one party sends to the coordinator, with what its caller hands out
to other callers counted once. Neither option has code or formats, so each new message takes the size of its nearest kin in
B.10: a gift to the holder is a gift to a newcomer, and the holder's keys are those of a point. The signature of the group in
step 5 of an import costs what any signature does, and is printed apart. The checks read benchmarks/rows/gyre.jsonl.
"""
import json
import sys
from math import ceil, comb
from pathlib import Path

HERE = Path(__file__).resolve().parent
source = (HERE / "engine.py").read_text()
exec(source[:source.index("\nB = 16")])
ROWS = {r["id"]: r["value"] for r in map(json.loads, (HERE.parents[2] / "benchmarks/rows/gyre.jsonl").read_text().splitlines())}
B, BITS, SPARES = 16, 4 * 2816, 8


def check(name, ok, control):
    print("pass" if ok else "FAIL", name, "| control", "PASSED" if control else "failed, as it must")
    if not ok or control:
        sys.exit(1)


def keygen(t, m, f):
    sent, rounds, _ = batch(m, f, 11544, 11544, 2, 11544, t - f)
    return sent + (m - 1) * TAG + opening(m, 16) + opening(m, 1536) + SIG + RECORD, rounds + 7


def member(t, m, f):
    """A batch of squares that open whole, the echo, the gift, the echo on the masked bits, the opening of t and the signed name."""
    sent, rounds, _ = batch(m, f, BITS + SPARES, BITS + SPARES, 1, BITS + SPARES, t - f)
    gift = CT + 64 + BITS * V + SIG
    return sent + (m - 1) * TAG + gift + (m - 1) * TAG + opening(m, 1536) + SIG + RECORD, gift, rounds + 9


def attempt(m, f, size, seeds=False):
    """One attempt before the message. On shared seeds a dealing has no rows, no mask and no sum."""
    values, plain = SETTINGS["short masks"][:2]
    sent, _, rows = batch(m, f, size * values, size * (values + plain), 10, size * (values + plain))
    return (sent - seeds * ((m - f - 2) * rows + (f + 1) * E) * V) / size


def signature(m, f, seeds):
    p, always, last = SETTINGS["short masks"][2:]
    return attempt(m, f, B, seeds) / p + (1 + (1 / p - 1) / B) * (m - 1) * TAG + sum(opening(m, x) for x in always) / p + last * V


near = lambda a, b: abs(a / b - 1) < 0.003
cells = [(3, 4, 1, 32), (7, 10, 3, 32), (17, 25, 8, 32), (67, 100, 33, 16)]
row = lambda what, t, n, f, size: ROWS[f"gyre#{what}-t{t}-n{n}-f{f}-batch{size}-at-once1"]
check("key generation meets four rows within 0.3%", all(near(keygen(t, n, f)[0], row("bytes-keygen", t, n, f, s)) for t, n, f, s in cells),
      any(near(member(t, n, f)[0], row("bytes-keygen", t, n, f, s)) for t, n, f, s in cells))
check("an attempt meets four rows within 0.3%", all(near(attempt(n, f, s), row("bytes-attempt", t, n, f, s)) for t, n, f, s in cells),
      any(near(attempt(n, f, s, True), row("bytes-attempt", t, n, f, s)) for t, n, f, s in cells))

print("Import of a stock key")
holder = RECORD + 32 + 1536 * V + SIG + 32      # its keys; rho and t; the signature on the masked bits; the bytes of the test message
each = 32 + 2592 + 33 + 32 + 1536 * V + 32      # the part of this that its caller hands to each other caller
print(f"the holder sends {(holder + BITS / 8) / 1e3:.1f} kB with its {BITS:,} masked bits as bits, or {(holder + BITS * V) / 1e3:.1f} kB as values of F_q;"
      f" {each / 1e3:.1f} kB of this go to each caller and count once")
for t, n, f, _ in cells:
    (sent, gift, rounds), (key, turns) = member(t, n, f), keygen(t, n, f)
    print(f"{t} of {n}: a member sends {sent / 1e3:.0f} kB in {rounds} rounds, {sent / key:.2f} times the {key / 1e3:.0f} kB of key generation in {turns};"
          f" the holder reads {2 * f + 1} to {n} gifts, {(2 * f + 1) * gift / 1e6:.2f} to {n * gift / 1e6:.2f} MB; the signature of step 5 {signature(n, f, False) / 1e6:.1f} MB")

print("Shared seeds: MB for a signature on short masks, one attempt at once, in batches of 16, with min(N, T + f) members and with T;"
      " kB from the busiest maker, once for each record; seeds of a party")
for t, n, f in [(3, 4, 1), (3, 5, 1), (4, 5, 1), (5, 5, 2), (5, 6, 2), (5, 7, 2), (7, 7, 3)]:
    m = min(n, t + f)
    dealt, seeded = signature(m, f, False), signature(m, f, True)
    once = comb(n - 1, f) * ((n - f - 1) * (CT + 64 + 64) + 64 + SIG)       # point 1 makes the seed of each set that leaves it out
    print(f"{t} of {n}, f = {f}: {dealt / 1e6:.2f} becomes {seeded / 1e6:.2f}, a factor {dealt / seeded:.2f};"
          f" {signature(t, f, False) / 1e6:.2f} becomes {signature(t, f, True) / 1e6:.2f}, {signature(t, f, False) / signature(t, f, True):.2f}; {once / 1e3:.0f} kB; {comb(n - 1, f)}")
