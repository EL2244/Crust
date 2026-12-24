"""Yedoma under the rules of proofs/resets-seeds.md: bytes and labels that gates add.

Run: python3 resets-seeds-costs-yedoma.py   (under a minute)
_resets-seeds-yedoma.jsonl lists, for a batch in the steady state and for key generation, the bytes that each party sends and each round
from 2 on that holds a list, a panel under M or a packed place, as counted on the programs of a build. An entry is the number of such
rounds, the senders of inputs, the senders of notes, 1 if a kept place is packed, the bytes of packed open places, and each panel with its bytes.
All preparers are guards. A round seals, widens its panels or sends its packed open places whole, by price. Bytes are for the busiest party. Plain rows come from exact_seeds_costs.py.
"""
import json
import runpy
import sys
from math import comb
from pathlib import Path

HERE, bad = Path(__file__).resolve().parent, []
sys.path.insert(0, str(HERE.parent / "variants"))
X = runpy.run_path(str(HERE.parent / "variants" / "exact_seeds_costs.py"), run_name="rows")
LABEL, (A, Y, _, _, E3) = X["SE"]["LABEL"], X["wave"](1)


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds: bad.append(name)


def price(run, M, k, fresh, tag=32, widen=True):
    """Added bytes sent and received, rounds with seals, and added labels. fresh: inputs and packed kept places read the digest."""
    up, down, sealed, labels, full = [0] * M, 0, 0, 0, (1 << M) - 1
    for times, (inputs, notes, kept, opened, panels) in run["open"]:
        lists = notes | (0 if fresh and not notes else inputs)
        def cost(wide, whole):
            must = lists | (full if (opened and not whole) or (kept and not fresh) else 0)
            who = must
            for s, _ in panels: who |= 0 if wide else s
            more = opened - opened // k if whole and must != full else 0
            return [tag * bin(who & ~(1 << j)).count("1") + more + sum(b for s, b in panels if wide and not s >> j & 1 and s & ~must) for j in range(M)], who
        best, who = min([cost(False, False)] + [cost(True, False), cost(False, True), cost(True, True)] * widen, key=lambda x: sum(x[0]))
        up = [u + times * b for u, b in zip(up, best)]
        down += times * tag * bool(lists); sealed += times * bool(who)
        labels += times * (fresh and bool(inputs & ~lists or (kept and who != full)))
    return max(s + u for s, u in zip(run["sent"], up)) - max(run["sent"]), down, sealed, labels


rows = [json.loads(x) for x in (HERE / "_resets-seeds-yedoma.jsonl").read_text().splitlines()]
plain = lambda r, **o: X["row"](r["M"], r["f"], slots=r["slots"], **o)
print("Controls")
for r in rows:
    p = plain(r, approve=r["slots"] > 1); ahead = max(r["batch"]["sent"]) / (r["attempts"] / A) / 1e3
    check("(%d, %d): the counted batch sends %.0f kB a signature, and the plain row %.0f before the message" % (r["M"], r["f"], ahead, p["up"] - p["post"]), abs(ahead / (p["up"] - p["post"]) - 1) < 0.08)
one = {"sent": [0] * 3, "open": [[1, [7, 0, 0, 0, []]], [1, [0, 0, 0, 0, [[3, 32]]]], [1, [0, 0, 0, 0, [[3, 900]]]]]}
check("by hand among three: a round of lists takes 64 bytes, a coin 32 and a long panel 64", price(one, 3, 1, False) == (160, 32, 2, 0) and price(one, 3, 1, True) == (96, 0, 1, 1))

print("\nTable 1. Preparers, f, slots | plain kB sent, rounds after the message | batch by bytes alone: sealed rounds, bytes a batch, a signature | with fresh places: sealed rounds, bytes a batch, a signature, labels, core-seconds a signature")
print("         | runs: bytes a signature for Top from all and for Low | all: kB sent by bytes alone, with fresh places, added share; rounds | seals alone, bytes a batch")
for r in rows:
    M, f, k = r["M"], r["f"], r["slots"]; s, keys = r["attempts"] / A, comb(M - 1, f)
    p, b, c = plain(r, approve=k > 1), price(r["batch"], M, k, False), price(r["batch"], M, k, True)
    q = plain(r) if k > 1 else p                                            # no round of approval, and Top whole, or packed under a seal
    gate = 1536 * 23 / 8 * (f + 1) / M
    top, low = min(1e3 * (q["up"] - p["up"]), 32 * (M - 1) * (A - 1)), (min(32 * (M - 1) * E3, (Y - E3) * gate) if k > 1 else 0)
    more = c[3] / s + (E3 if k > 1 else 0)                                  # a fresh Fetch on K and F takes a label of its own
    tot = [p["up"] + (x[0] / s + top + low) / 1e3 for x in (b, c)]
    print((M, f, k), "| %.0f, %.1f | %d, %d, %.0f | %d, %d, %.0f, %d, %.2g (plain %.2g) | %.0f, %.0f | %.1f, %.1f, %.1f%%, %.1f%%; %.1f | %d" % (
        p["up"], p["rounds"], b[2], b[0], b[0] / s, c[2], c[0], c[0] / s, c[3], more * keys * LABEL, p["secs"], top, low, *tot, *[100 * (x / p["up"] - 1) for x in tot], q["rounds"], price(r["batch"], M, k, False, widen=False)[0]))
print("\nA helper among 2f + 1 sends Top too: %.1f kB a signature, up to the load of an approver. Bytes received a batch: at most %d." % (768 * A / 1e3, max(price(r["batch"], r["M"], r["slots"], False)[1] for r in rows)))
print("Top on slots with no round of approval, bytes a signature, whole and under a seal:", {r["M"]: (round(1e3 * (plain(r)["up"] - plain(r, approve=True)["up"])), round(32 * (r["M"] - 1) * (A - 1))) for r in rows if r["slots"] > 1})
print("Top from f + 1 approvers under a seal of all 2f + 1, bytes a signature, a helper and what an approver adds:", {r["M"]: (round(32 * (r["f"] + 1) * A), round(32 * r["f"] * A)) for r in rows if r["slots"] == 1})
print("A sealed Fetch on the low part in place of fresh masks, bytes a signature (the second Fetch rides on a sealed Low):", {r["M"]: round(32 * (r["M"] - 1) * Y) for r in rows if r["slots"] > 1})
print("Marking the gate at Verdict in place of a sealed Low, bytes a signature:", {r["M"]: round((Y - E3) * 1536 * 23 / 8 * (r["f"] + 1) / r["M"]) for r in rows if r["slots"] > 1})
print("Tags of 24 bytes, by bytes alone, bytes a batch:", {(r["M"], r["slots"]): price(r["batch"], r["M"], r["slots"], False, 24)[0] for r in rows})

print("\nTable 2. Key generation: kB sent | by bytes alone: sealed rounds, bytes, share | with fresh places: sealed rounds, bytes, share, labels | MB of seeds in one print")
for r in rows:
    M, g = r["M"], r["keygen"]; b, c = price(g, M, r["slots"], False), price(g, M, r["slots"], True)
    print((M, r["f"], r["slots"]), "%.0f | %d, %d, %.1f%% | %d, %d, %.1f%%, %d | %.2g" % (max(g["sent"]) / 1e3, b[2], b[0], 100 * b[0] / max(g["sent"]), c[2], c[0], 100 * c[0] / max(g["sent"]), c[3], comb(M - 1, r["f"]) * 32 / 1e6))
print("\nTable 3. Slots with packed places left as they are and a fresh Fetch, for at most M - slots corrupt or hit parties: sealed rounds, bytes a batch, a signature | Low | kB sent, added share | key generation, bytes")
for r in (r for r in rows if r["slots"] > 1):
    M, k = r["M"], r["slots"]
    bare = lambda run: price({"sent": run["sent"], "open": [[t, [i, n, 0, 0, ps]] for t, (i, n, _, _, ps) in run["open"]]}, M, k, False)
    p, b, s, low = plain(r, approve=True), bare(r["batch"]), r["attempts"] / A, 32 * (M - 1) * E3
    print((M, r["f"], k), "%d, %d, %.0f | %.0f | %.1f, %.1f%% | %d" % (b[2], b[0], b[0] / s, low, p["up"] + (b[0] / s + low) / 1e3, (b[0] / s + low) / p["up"] / 10, bare(r["keygen"])[0]))
sys.exit(1 if bad else 0)
