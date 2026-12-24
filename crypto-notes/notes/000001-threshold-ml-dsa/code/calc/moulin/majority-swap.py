"""The plain swap of engines beside majority Moulin (ideas/test-hidden/moulin-majority-identify.md: the comparison after the commit point, the grey line of Figure 2, the price of replay).

Run: python3 majority-swap.py   (a few seconds)

_majority_swap.py defines the form and counts its messages. All parties are honest but in part 3, and no task or framing is counted. The controls hold the counts of values, squares
and products against the layout of the second program of unaided Moulin, the rounds that stay against the stored rows of its crate, the deal and the check against the meter of
majority Moulin's crate, and the whole batch against a ledger by the entries of Table 6 of specs/moulin-unaided-engine.md.
"""
import importlib
import json
import sys
from math import comb
from pathlib import Path

import mpmath  # noqa: F401  (the second program needs both)
import numpy  # noqa: F401

import costs
import _majority_model as model
import _majority_swap as swap
from _majority_model import HASH, STANDARD, TAG, Run, four_rounds, per, six_rounds, vp, vq
from _moulin import VOID
from counts import SIGNS

NOTE = Path(__file__).resolve().parents[3]
sys.path.insert(1, str(NOTE / "code" / "moulin" / "unaided" / "reference"))
layout = importlib.import_module("moulin.layout")

good = []
def check(text, ok): print(("pass: " if ok else "FAIL: ") + text); good.append(ok)
kb, mb = (lambda x: f"{x / 1e3:,.0f} kB"), (lambda x: f"{x / 1e6:,.2f} MB")
majority = lambda t, n, k, **more: Run(t, n, (t - 1) // 2, t, k, pack=False, **more).sent[0]

print("1. Controls")
for k in (4, 32):
    built = layout.build("batch", k)
    used = sum(int((g != layout.EMPTY).sum()) for g in built.grid.values()) + sum(len(at) for at in built.run_at.values())
    check(f"batch of {k}: {swap.values(k):,} random values counted, {used:,} slots in use in the second program's layout", used == swap.values(k))
    check(f"control, without later keys and copies: {swap.values(k, False):,} values miss that layout", used != swap.values(k, False))
    squares = sum(int(x.sum()) for x in built.opened)
    read = squares + len(built.twin_at) + len(built.copy_of) + sum(len(at) for name, at in built.run_at.items() if name[0] == "squares") + 3 * next(r.k for r in built.row_list if r.name == ("prod",))
    check(f"batch of {k}: {SIGNS * k:,} squares and {swap.products(k):,} products counted, {squares:,} and {read:,} in that layout", (squares, read) == (SIGNS * k, swap.products(k)))
stored = [json.loads(line) for line in (NOTE / "benchmarks" / "rows" / "moulin-unaided.jsonl").read_text().splitlines()]
for r in stored:
    s = r["setting"]
    if r["what"] == "bytes-batch" and s["t"] == 17 and s["key"] == "standard" and "products" not in s:
        t, k, c = 17, s["batch"], costs.HASHED
        up, key, mult, move, response = costs.engine(t, k, SIGNS * k)
        lattice = costs.add(costs.listed(t, 64 + 3 * c["toss"]), up, costs.echo(t, c["opening"]), key, mult, costs.final_check(t, c, move, response))[0]
        total = lattice + sum(swap.kept(t, k))
        check(f"batch of {k} at 17 signers: the rounds that stay and the lattice engine send {total:,.0f} bytes, the crate's row {r['value']:,.0f}", abs(total / r["value"] - 1) < 2e-4)
        check(f"control, without the loading: {total - swap.kept(t, k)[1]:,.0f} bytes miss this row", abs((total - swap.kept(t, k)[1]) / r["value"] - 1) > 2e-3)
metered = {tuple(x.split()[:4]): int(x.split()[4]) for x in Path(__file__).with_name("_majority_meter.txt").read_text().splitlines() if x[0] != "#"}
for t, n, k in ((3, 5, 4), (17, 25, 4), (17, 25, 32)):
    f, E = (t - 1) // 2, model.E
    own = sum(swap.engine(f, (model.SIGNS + model.MASKS) * k, model.OPENED[0] * k, model.PRODUCTS * k))
    parts = {}
    for kind, size in model.plain_batch(f, t, k):
        parts[kind] = parts.get(kind, 0) + size
    outputs = (t - f - 2) * (vp(per(6130 * k + 2816 + E, f + 1)) + vq(per(5632 * k + 2 * E, f + 1)))
    rest = sum(parts[x] for x in ("other", "rounding", "products")) + outputs + (f - 1) * vq(per(2 * E, f + 1)) + 2 * vq(2 * E) + TAG * (t - 1) + vp(5 * E)
    check(f"majority Moulin, {t} of {n}, batch of {k}: this engine on its counts gives {own + rest:,} bytes, the meter {metered['plain', str(t), str(n), str(k)]:,}",
          own + rest == metered["plain", str(t), str(n), str(k)])



def ledger(t, k):
    """Bytes of a batch by purpose, from values dealt, values opened and other bytes."""
    live, copies, (k1, k2) = k * (1 - VOID), 2816 * min(k, 12), model.folds(72329 * k + 8838)
    groups = {
        "later keys of MAC rows": (8835 + 3315 * k, 8835 + 3315 * k, 0),
        "other keys of MAC rows, cover rows, and rows and test for the loaded key":
            (3 * 258 * k + 4 * 429 * k + 128 * k + 9 * 982 + 3 + 2 * 2946, 3 * 2946 + (128 + 426) * k + 3 + 2946, 81 + 64 + 2 * TAG * (t - 1)),
        "copies of the key's mask": (copies, copies, 0),
        "signs": (62716 * k, 62716 * k, 0),
        "products, ties and loading": (2946 + (3 * 2816 + 1165 + 2816 + 256 + 1 + 120 + 768) * k, (5632 + 320 + 2 * 2816 + 256 + 611 + 234 + 2) * k + (121 + 768) * live + 2946, 0),
        "nonce and check": (2 * model.E * (2 + k1 + k2), model.E * (2 * k1 + 2 * k2 + 5), 64 + 2 * TAG * (t - 1)),
    }
    f = (t - 1) // 2
    return {name: 5.5 * (dealt * (f - 1) / (f + 1) + opened) + other for name, (dealt, opened, other) in groups.items()}


for t, k in ((3, 4), (17, 4), (17, 32)):
    a, b = swap.batch(t, k)[0], sum(ledger(t, k).values())
    check(f"the swap, {t} signers, batch of {k}: {a:,.0f} bytes by rounds, {b:,.0f} by the ledger", abs(a - b) < 60)

print("2. No fault, standard key: bytes sent by one signer")
for t, n in ((3, 5), (17, 25)):
    f = (t - 1) // 2
    ours = model.later(majority(t, n, 32), six_rounds(f, t, 1), STANDARD)
    print(f"{t} of {n}, majority Moulin: batch of 4 {mb(majority(t, n, 4))}, of 32 {mb(majority(t, n, 32))}; later signature {kb(ours)}, at {1 / STANDARD:.3f} attempts")
    for name, slots in (("the plain swap", True), ("the swap without the keys and copies that only slots need", False)):
        x, same = swap.later(t, slots), swap.later(t, slots, STANDARD / (1 - VOID))
        print(f"  {name}: batch of 4 {mb(swap.batch(t, 4, slots)[0])}, of 32 {mb(swap.batch(t, 32, slots)[0])}, in {swap.batch(t, 4)[1]} rounds; first signature {mb(swap.first(t, slots))};"
              f" later {kb(x)}, at {1 / swap.chance(t) / (1 - VOID):.3f} attempts; majority Moulin sends {100 * (1 - ours / x):.1f}% less, and {100 * (1 - ours / same):.1f}% less at equal chances")
    x = (majority(t, n, 32, helped=True) / 32 + four_rounds(t, 1)) / STANDARD
    print(f"  helped Moulin with no helper, which puts a cover and MACs on majority Moulin's batch: later {kb(x)}; majority Moulin sends {100 * (1 - ours / x):.1f}% less")
share, saved = 1 / swap.chance(17) / (1 - VOID) / 32, swap.later(17) - ours
split = {name: x * share for name, x in ledger(17, 32).items()}
print("a later signature of the plain swap at 17 of 25: " + "; ".join(f"{name} {x / 1e3:,.1f} kB" for name, x in split.items()) + f"; online {costs.online(1)[0] / swap.chance(17) / 1e3:.1f} kB")
macs, luck = sum(list(split.values())[:2]), swap.later(17) - swap.later(17, True, STANDARD / (1 - VOID))
print(f"of the saving of {saved / 1e3:.1f} kB, the first two groups are {100 * macs / saved:.0f}%, and without them majority Moulin sends {100 * (1 - ours / (swap.later(17) - macs)):.1f}% less;"
      f" the lower chance to sign is {luck / 1e3:.1f} kB")
for k in (4, 32):
    more = (HASH + TAG) * 16
    print(f"replay at 17 of 25 adds a hash of each run key and the echo of the commit point: {more:,} bytes, {100 * more / swap.batch(17, k)[0]:.3f}% of a batch of {k}")

print("3. Random draws of a set at 17 of 25, beside j cheaters: bytes until a first signature")
unit = lambda x: f"{x / 1e12:.2f} TB" if x > 1e12 else f"{x / 1e9:.1f} GB" if x > 1e9 else f"{x / 1e6:.1f} MB"
draws = [comb(25, 17) / comb(25 - j, 17) for j in range(9)]
print(f"the plain swap: {swap.batch(17, 4)[0] / 1e6:.3f} MB for each draw and {(swap.first(17) - swap.batch(17, 4)[0]) / 1e6:.3f} MB for the rest")
for name, slots in (("the plain swap", True), ("without the keys and copies of slots", False)):
    print(f"{name}, j = 0 to 8: " + ", ".join(unit(swap.search(d, 17, slots)) for d in draws))
print(f"at eight cheaters with no set drawn twice: {unit(swap.search((comb(25, 17) + 1) / 2))}; on majority Moulin's own batch of four, random draws: {unit(draws[8] * majority(17, 25, 4))}")
sys.exit(0 if all(good) else 1)
