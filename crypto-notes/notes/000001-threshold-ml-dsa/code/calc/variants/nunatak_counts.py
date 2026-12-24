"""The count of nunatak_costs.py against the crate, for the table of schedules in ideas/test-opened/nunatak.md.

Run: python3 nunatak_counts.py

Parts 1 to 3 read code/nunatak/runs/counts.txt, long runs on batches of 32: lengths, pass rates, and bytes for a signature with
the relayed part left out. The runs end with more attempts and nonces than they start with, and part 3 takes these off at the
price of a batch. Part 4 plays the rule of benches/rows.rs on coins and reads the stored rows, which hold first batches and
unused stock. Ideal in the chances: uniform views, and a uniform t0 for each of 4,000 keys.
"""
import json
import re
import sys
from math import sqrt
from pathlib import Path

import numpy as np

import _nunatak_bytes as nb
from _nunatak_bytes import FRAME, ITEM, L65, START

HERE = Path(__file__).resolve().parent
PARTIES = ("dealer", "first", "second")
held = []


def check(name, ok):
    held.append(bool(ok))
    print("ok  " if ok else "FAIL", name)


def report():
    out = []
    for words in map(str.split, (HERE.parents[1] / "nunatak/runs/counts.txt").read_text().replace(",", "").splitlines()):
        if words[:2] == ["at", "once"]:
            out.append(dict(width=int(words[2]), size=int(words[9]), plans=[], lengths=[], items=dict(skip=0)))
        elif words[:1] == ["plan"]:
            out[-1]["plans"].append([int(x) for x in words[1:]])
        elif words[:1] == ["item"]:
            out[-1]["lengths"].append((words[1], int(words[2]), int(words[3])))
            out[-1]["items"][words[1]] = int(words[3])
        elif words[:1] == ["frames"]:
            out[-1]["frames"] = [int(words[i]) for i in (4, 5, 7, 8)]
    return out


def table():
    """The rows of nunatak_costs.out: (batch, width) gives attempts, nonces, rounds, and kB from the dealer, E1 and E2."""
    out = {}
    for line in (HERE / "nunatak_costs.out").read_text().splitlines():
        if found := re.match(r"batches of (\d+)", line):
            size = int(found[1])
        elif found := re.match(r"  five steps, (\d+) at once(.*)", line):
            out[size, int(found[1])] = [float(x) for x in found[2].replace("|", "").split()[:6]]
    return out


def lengths_hold(run):
    msg, (f1, b1, f2, b2) = nb.signing(L65), run["frames"]
    plans = all([nb.plan(L65, f, o, run["size"])[k] for k in (*PARTIES, "relayed", "rounds")] == rest for f, o, *rest, _ in run["plans"])
    items = all(size == (START if kind == "start" else ITEM) + msg[kind] for kind, size, _ in run["lengths"])
    return plans, items and b1 + b2 == (f1 + f2) * FRAME + sum(size * times for _, size, times in run["lengths"])


def bench(width, stock, p1, p2, rng, size=16, messages=150):
    """One run of benches/rows.rs from a new key, on coins: bytes of the three parties, and attempts up to each release."""
    msg, sent, ready, free, attempts = nb.signing(L65), np.zeros(3), 0, 0, 0
    for i in range(messages):
        need, signed, closes = stock if i else width, False, False
        while not signed:
            sent[1:] += FRAME * (closes and ready < need)  # closes that go alone get an empty frame
            while ready < need:
                old = min(free, size)
                sent += PLANS[old]
                ready, free = ready + size, free - old
            opens = rng.random(width) < p1
            passes, opened = opens & (rng.random(width) < p2), opens.sum()
            signed, need = passes.any(), width
            upto = passes.argmax() + 1 if signed else width
            ready, free, closes, attempts = ready - width, free + width - opened, not opened, attempts + upto
            sent[1] += FRAME + width * (START + msg["start"]) + (width - opened) * (ITEM + msg["close"])
            sent[2] += FRAME + width * (ITEM + msg["answer"])
            if opened:
                tested = opens[:upto].sum()
                sent[1] += FRAME + opened * (ITEM + msg["open"])
                sent[2] += FRAME + (tested - signed) * (ITEM + msg["reject"]) + signed * (ITEM + msg["release"]) + (opened - tested) * (ITEM + msg["skip"])
    return [*sent, attempts]


def plays(width, stock, count):
    """For each play of four runs: kB from the dealer and from all three, for a signature and for an attempt up to the release."""
    d, e1, e2, attempts = np.array([bench(width, stock, p1, p2, rng) for _ in range(4 * count)]).reshape(count, 4, 4).sum(axis=1).T
    return np.array([d / 600, (d + e1 + e2) / 600, d / attempts, (d + e1 + e2) / attempts]) / 1e3


runs, rows = report(), table()
print("1. Lengths")
for run in runs:
    plans, frames = lengths_hold(run)
    check(f"{run['width']} at once: {sum(x[-1] for x in run['plans'])} batches on {len(run['plans'])} plans have the counted bytes and round trips", plans)
    check(f"{run['width']} at once: each kind of item has the counted bytes, in {run['frames'][0] + run['frames'][2]} frames of signing", frames)
nb.TAG -= 1
check("control: with vector tags of 26 bytes the items miss", not any(lengths_hold(run)[1] for run in runs))
nb.TAG, nb.DIGEST = nb.TAG + 1, 32
check("control: with digests of 32 bytes the batches miss", not any(lengths_hold(run)[0] for run in runs))
nb.DIGEST = 64

print("2. Chances")
rng = np.random.default_rng(2)
margin, ct0, gap = nb.windows(L65)[0], nb.products(L65, 40, 3).ravel(), 2 ** (23 - nb.TOP) - 1
lo, w1 = rng.integers(margin, nb.q - margin - gap, (200, ct0.size)), rng.integers(0, 16, (200, ct0.size))
seen, want = nb.counted(lo, lo + gap, w1, ct0, L65).sum(), 200 * nb.count_chance(ct0, L65, gap).sum()
check(f"the test of Window counts {seen} of {lo.size} coefficients as hints, and the formula {want:.0f}", abs(seen - want) < 3 * sqrt(want))
c = nb.chances(L65)
p1, p2 = c["early"] * c["early hints"], c["wide"]
print(f"at most 55 hints {c['early hints']:.5f} (standard error {c['early error']:.5f}); an attempt opens with {p1:.4f}, and an opened one passes with {p2:.4f}")
n = {k: sum(run["items"][k] for run in runs) for k in runs[0]["items"]}
for name, hits, tries, p in (("opened", n["open"], n["start"], p1), ("released among tested", n["release"], n["release"] + n["reject"], p2)):
    error = sqrt(p * (1 - p) / tries)
    check(f"{name}: {hits} of {tries}, {hits / tries:.4f} with error {error:.4f}", abs(hits / tries - p) < 3 * error)
check("control: the chance of the whole test, with no price for the missing bits, misses the opened share",
      abs(n["open"] / n["start"] - c["whole"] * c["whole hints"]) > 3 * sqrt(p1 * (1 - p1) / n["start"]))

print("3. One signature on batches of 32: attempts, rounds, and kB from the dealer, E1, E2 and all three")
for run in runs:
    made, size, (attempts, _, rounds, *counted) = run["items"]["release"], run["size"], rows[run["size"], run["width"]]
    sent = np.array([sum(x[2 + i] * x[-1] for x in run["plans"]) + (0, run["frames"][1], run["frames"][3])[i] for i in range(3)])
    old, new = (np.array([nb.plan(L65, f, size - f, size)[k] for k in PARTIES]) / size for f in (0, size))
    spare = size * sum(x[-1] for x in run["plans"]) - run["items"]["start"], sum(x[0] * x[-1] for x in run["plans"]) - run["items"]["open"]
    got, error = (sent - spare[0] * old - spare[1] * (new - old)) / made / 1e3, sqrt((1 - run["width"] / attempts) / made)
    show = lambda x: ", ".join(f"{y:.1f}" for y in (*x, sum(x)))
    print(f"{run['width']} at once, {made} signatures: {run['items']['start'] / made:.2f}, {run['frames'][0] / made:.2f}, {show(sent / made / 1e3)} as run, and {show(got)} "
          f"without {spare[0]} attempts and {spare[1]} nonces left over (error {100 * error:.1f}%, of the number of sets); counted {attempts:.2f}, {rounds:.2f}, {show(counted)}")
    check("  the bytes lie within three errors of the count", all(abs(g / x - 1) < 3 * error for g, x in zip(got, counted)))
    check("  control: the dealer's count for batches of 16 misses", abs(got[0] / rows[16, run["width"]][3] - 1) > 3 * error)

print("4. Four runs of 150 signatures on batches of 16: kB from the dealer and from all three, in 100 plays")
stored = {}
for row in map(json.loads, (HERE.parents[2] / "benchmarks/rows/nunatak.jsonl").read_text().splitlines()):
    if "parallel" in row["setting"]:
        stored[row["setting"]["parallel"], row["setting"].get("link", "") + row["what"]] = row["value"], row["setting"]["stock"]
PLANS = [np.array([nb.plan(L65, 16 - old, old, 16)[k] for k in PARTIES]) for old in range(17)]
for width in (1, 4, 6, 12):
    (accept, stock), steady = stored[width, "accept"], rows[16, width][3:]
    row = np.array([stored[width, "directbytes-later"][0], stored[width, "directall-bytes-later"][0]]) / 1e3
    played = plays(width, stock, 100)
    mean, spread = played.mean(axis=1), played.std(axis=1)
    print(f"{width} at once: {mean[0]:.1f} and {mean[1]:.1f} (spreads {spread[0]:.1f}, {spread[1]:.1f}), stored {row[0]:.1f} and {row[1]:.1f}, over many batches {steady[0]:.1f} and {sum(steady):.1f}; "
          f"for an attempt up to the release {mean[2]:.2f} and {mean[3]:.2f} ({spread[2]:.2f}, {spread[3]:.2f}), stored {row[0] * accept:.2f} and {row[1] * accept:.2f} at a pass rate of {accept:.3f}")
    check("  the stored rows lie within three spreads", all(abs(np.r_[row, row * accept] - mean) < 3 * spread))
    if width == 1:
        check("  control: with no stock the dealer's bytes for an attempt miss", abs(row[0] * accept - plays(1, 1, 20)[2].mean()) > 3 * spread[2])
print(f"{sum(held)} of {len(held)} checks hold")
sys.exit(0 if all(held) else 1)
