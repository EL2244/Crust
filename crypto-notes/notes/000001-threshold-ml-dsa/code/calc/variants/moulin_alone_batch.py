"""Totals for a batch in the form in which f + 1 to 2f named signers sign alone (proofs/frazil-alone.md, section 4, the paragraph on what the table leaves out).

Run:  python3 moulin_alone_batch.py      (a few seconds)

It runs the model of moulin_alone_costs.py on the cells of that file's table at 4.2 and 3.2 rounds, and multiplies by the signatures of a batch of about 36 attempts.
The coordinator keeps the two parts of Commit, as moulin_tables_costs.py counts them, and one sum of the deposits, since it adds those of all helpers of a panel.
A signer has one share for each deposited product. It can form those of kits and coins after the message, from whole values over all seeds. This time is rough. The model
takes 7 ns for a value and a seed on AES, with 5T + 4 or 4T + 4 values for a kit and 2T + 5 or 3T + 5 for a coin, in four rounds or three. The lists in section 1 of the
proof give 6T + 2 or 4T + 1 and 2T + 3, or less if keys and seeds that a signer knows read only the sets without it. The last part divides the work after the message in the
rows of code/frazil (benchmarks/rows/frazil.jsonl, three rounds) by the values that moulin_tables_costs.py counts there.
"""
import json
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
text = (HERE / "moulin_alone_costs.py").read_text().split('\nprint("1. Controls")')[0]
assert text.count("secs=secs, dep=") == 1
exec(text.replace("secs=secs, dep=", "secs=secs, tries=float(a), size=size, late=keys * tk * elems, unit=keys * tk, kits=float(kits), lists=float(lists), dep="))
COMMIT = rows(3, 1, 3, 1, 0)[0]["keep"]
stored = dict(re.findall(r"^   (\d.*?) \| (.*)$", (HERE / "moulin_alone_costs.out").read_text().split("\n4. ")[0].split("\n3. ")[1], re.M))

print("1. A batch: attempts, signatures | MB that a helper sends, in turns; with no turns | MB that the coordinator keeps, of it deposits, and of these for attempts"
      " | seconds for a signature to form kits and coins: the model; the lists, on all sets and with known values on fewer; all work")
seen, same = {}, []
for four, at in ((1, 4.2), (0, 3.2)):
    print(("Three", "Four")[four] + " rounds, at %.1f" % at)
    for name, M, f, T, slots in SIZES:
        x = best(alone(M, f, T, slots, four, ["3", "3s"]), at)
        n, fewer = x["size"] / x["tries"], (M - 1 - f) / (M - 1)
        listed = lambda part: x["unit"] * (x["kits"] * ((3 * T + 2 if four else T + 1) + part * 3 * T) + x["lists"] * (T + 3 + part * T))
        seen[four, name] = slots, n * x["helper"] / 1e3, x["size"] * COMMIT / 1e3 + n * x["dep"] / 1e3, n * x["dep"] / 1e3, x["late"]
        same.append(x["text"] == stored[name].split(" | ")[not four].split(", ")[four])
        print("   %s: %d, %.1f | %.2f; %.2f | %.2f, %.2f, %.2f | %.2g; %.2g, %.2g; %.2g"
              % (name, x["size"], n, n * x["helper"] / 1e3, n * x["fixed"] / 1e3, *seen[four, name][2:4], x["size"] * NONCE / 1e6, x["late"], listed(1), listed(fewer), x["secs"]))
check("the cells are those of moulin_alone_costs.out; control, a batch of 72 moves the first", all(same) and best(alone(3, 1, 2, 1, 1, ["3", "3s"], size=72), 4.2)["text"] != stored["2 of 3"].split(", ")[1])
span = lambda four, i, keep=lambda slots: True: tuple(g(v[i] for (a, _), v in seen.items() if a == four and keep(v[0])) for g in (min, max))
for four in (1, 0):
    print("   in %s rounds: with no slots a helper sends %.2f to %.2f MB; the coordinator keeps %.3f to %.3f MB, of it deposits %.2f to %.2f" % (("three", "four")[four], *span(four, 1, lambda s: s == 1), *span(four, 2), *span(four, 3)))
print("   Commit takes %.2f kB for an attempt at the coordinator, or %.2f MB for 36" % (COMMIT, 36 * COMMIT / 1e3))

print("\n2. The crate of the main file, which forms such values after the message: seconds for a signature; ns for a counted value and a seed")
runs, unit = {}, {}
for r in map(json.loads, (HERE / "../../../benchmarks/rows/frazil.jsonl").read_text().splitlines()):
    s = r["setting"]
    if s["rounds"] == 3 and s["circuits"] == "deep" and s["n"] >= 19 and "degree" not in s and s["streams"] in ("aes", "keccak"):
        runs.setdefault((s["t"], s["n"], s["f"], s["width"], s["streams"]), {})[r["what"]] = r["value"]
for (T, N, f, width, streams), g in sorted(runs.items()):
    values = g["bodies"] * (2 * T + f + 1) + g["lists"] * 3 * T + g["bodies"] / width * (f + 1)
    unit[T, N, streams] = g["cpu-party-online"] * 1e6 / (comb(N - 1, f) * values)
    print("   %d of %d, %s: %.3g; %.1f" % (T, N, streams, g["cpu-party-online"] / 1e3, unit[T, N, streams]))
rate = unit[17, 25, "aes"] / 7
print("   at the rate among 25, %.1f times the model's, 13 of 25 takes %.0f s in four rounds and %.0f in three; Keccak took %.1f times as long as AES at 13 of 19"
      % (rate, rate * seen[1, "13 of 25"][4], rate * seen[0, "13 of 25"][4], unit[13, 19, "keccak"] / unit[13, 19, "aes"]))
sys.exit(1 if bad else 0)
