"""Totals for whole payments, the validator's times for single transactions, and the ledger's growth.

Sizes count the longest allowed co-path. The parts that a batch shares come from batch/sizes.out, and the times
from table_pass_times.out and batch/batch_times.out."""

import re
from math import comb, log2

from parameters import BATCH, CYCLES, SINGLE, batch_set, single_bytes

SIGNATURE = {"P1": 32 + 7856, "P2": 64 + 29792}  # key and signature, SLH-DSA-128s and -256s (FIPS 205)
KEY_CALLS = 287743  # hash calls for an SLH-DSA-128s key (ePrint 2024/367)
seeded = lambda name: 2 * SIGNATURE[name] + 2 * SINGLE[name]["nu"]  # two keys, signatures and nonces
ns_per_row = {
    what: float(ns) for what, ns in re.findall(r"(.*): .* s, (.*) ns per row", open("table_pass_times.out").read())
}

print("Single transactions, private cycle")
for name, s in SINGLE.items():
    blocks = -(-(2 * s["F"] + 7) // s["K"])
    for rows, d, A, D in CYCLES[:2]:
        total = single_bytes(s, d, A, D)[2]
        print(f"  {name}, 2^{rows} rows: unsigned {total}, signed {total + seeded(name)}", end=", ")
        print(
            f"table {2**rows * (2 * s['F'] + 7) / 1e9:.1f} GB, hint {A * s['K']}, sketch {A**3 * blocks * s['K'] / 1e6:.0f} MB"
        )
        if name == "P1":
            full, hinted = (
                n * ns_per_row[f"pass over the {x}, A = {A}"] / 1e9 for n, x in ((2**rows, "table"), (A**3, "sketch"))
            )
            print(f"    pass over the table {full:.2f} s, over the sketch {1e3 * hinted:.0f} ms")
print(
    f"  folds of a shared cycle at 2^32 rows: {2**32 * ns_per_row['folds of a shared cycle'] / 1e9:.0f} core-seconds",
    end=", ",
)
print(f"F_d {64**3 * 20 / 1e6:.1f} MB")


def shared_parts():
    """(rows, form, slots) -> bytes that a full unsigned batch with one tree per slot shares"""
    result = {}
    for part in open("batch/sizes.out").read().split("shape for 2^")[1:]:
        if "unsigned" in part.split("\n")[0]:
            for run in part.strip().split("\n\n")[1:]:
                form, n, trees = re.match(r"(\w+) session, (\d+) slots, (\d)", run).groups()
                last = re.findall(r"session (\d+) \+ table or proof (\d+)", run)[-1]
                if trees == "1":
                    result[int(part[:2]), form, int(n)] = sum(map(int, last))
    return result


print("Batches, per payment: unsigned with one tree, with two, signed on one tree, seeded")
shared = shared_parts()
for name, b in BATCH.items():
    for rows in (26, 32):
        for log_n in (10, 8, 6):
            p, n = batch_set(b, rows, log_n), 2**log_n
            depth = 14 - int(log2(p["t"]))
            # at P2: F_J, and at most t paths of that depth
            clear = shared[rows, "Clear", n] if name == "P1" else p["L"] * 2 ** p["top"] + p["t"] * depth * p["nu"]
            forms = [("clear", p["clear"] + clear // n)]
            if name == "P1":
                forms.append(("compressed", shared[rows, "Compressed", n] // n))
            for form, extra in forms:
                one, two = p["one"] + extra, p["two"] + extra
                print(
                    f"  {name}, 2^{rows} rows, {n} slots, {form}: {one}, {two}, {one + SIGNATURE[name]}, {two + seeded(name)}"
                )
print(f"  a signature on one tree adds {SIGNATURE['P1']}, the seeded variant {3776 + seeded('P1')}")
print(f"  calls for a lone note with its key: single {184320 + KEY_CALLS}, batch {116736 + KEY_CALLS}")

print("Eight notes spent one at a time in 16 releases")
for f in (0.2, 0.5):
    print(f"  each fails with probability {f}: fewer than 8 succeed with probability", end=" ")
    print(f"{sum(comb(16, i) * (1 - f) ** i * f ** (16 - i) for i in range(8)):.4f}")

print("Growth at P1")
print(f"  payments per second that fill 1,024 slots in 15 s: {1024 / 15:.0f}")
day = 100 * 86400
print(f"  at 100 per second: 2^26 rows in {2**26 / 2 / day:.1f} days, 2^32 in {2**32 / 2 / day:.0f}", end="; ")
print(f"18 GB of nullifiers in {18e9 / 64 / day:.0f} days")
print(f"  seeded batch wallet, 96 bytes a row: {192 * day / 1e9:.1f} GB a day, {96 * 2**32 / 1e9:.0f} GB at 2^32 rows")
print(f"  neighbors of a note: {48 * 2**10} bytes at 2^26 rows, {48 * 2**14} at 2^32")

print("The aggregator at P1, on one thread")
times = open("batch/batch_times.out").read().split("shape for 2^")[1]
passes = sorted(map(float, re.findall(r"pass over the table ([\d.]+)", times)))
median = passes[len(passes) // 2]
print(f"  pass: {passes[0]} to {passes[-1]} s at 2^26 rows, median {median}", end="; ")
print(f"at 2^32 rows {64 * median:.0f} core-seconds over {48 * 2**32 / 1e9:.0f} GB")
run = times.split("Compressed session, 1024 slots, 1")[1].split("\n\n")[0]
part = lambda name: float(re.findall(name + r" ([\d.]+)", run)[-1])
grinding = (2**28 + 2**26) * float(re.search(r"grinding: ([\d.]+)", times)[1]) / 1e9
parts = dict(
    trees=part("leaves"),
    table=median,
    sigma=part("messages") + part("aggregator"),
    checks=part("direct check") + part("of releases"),
    grinding=grinding,
)
print("  compressed batch of 1,024 at 2^26 rows, s:", ", ".join(f"{k} {v:.1f}" for k, v in parts.items()), end="; ")
print(f"in all {sum(parts.values()):.1f}")
