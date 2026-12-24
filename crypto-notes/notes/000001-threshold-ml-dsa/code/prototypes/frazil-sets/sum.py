"""Sums up the rows of the benchmark, one line for each setting, beside the counts of model.py.

Run in code:  python3 prototypes/frazil-sets/sum.py FILE... [--counts FILE...]
Files of one setting on other seeds are pooled, and those after --counts give no times. Bytes at the mean put the counted attempts in place of those that the
runs met. z is the distance of the rate of the test from its aim, in deviations.
"""
import json
import sys
from math import sqrt

from model import counts

aims = {key: x for key, x, _ in counts()}
cells, timed = {}, True
for name in sys.argv[1:]:
    if name == "--counts":
        timed = False
        continue
    for line in open(name):
        if line.startswith('{"design"'):
            row = json.loads(line)
            s = row["setting"]
            if "phase" not in s and s["length"] > 3 and (timed or row["unit"] != "ms"):
                key = (s["set"], s["t"], s["n"], s["rounds"], s["streams"])
                total = cells.setdefault(key, {}).setdefault(row["what"], [0.0, 0])
                total[0] += row["value"] * row["runs"]
                total[1] += row["runs"]
                if timed and row["what"] == "bytes-attempt":
                    cells[key].setdefault("timed attempts", [0.0, 0])[1] += row["runs"]
print("set, T of N, rounds, streams | signatures | kB sent, received, after the message; at the mean (count) | test: passed of tested, rate (aim), z | format (count) | rounds; of a batch | ms of a party: a signature, an attempt ahead | key generation: kB, rounds")
pooled = {}
for key, c in sorted(cells.items()):
    v, n, x = {k: a / b for k, (a, b) in c.items()}, {k: b for k, (_, b) in c.items()}, aims[key[:4]]
    tested, passed = n["test-rate"], round(c["test-rate"][0])
    z = (passed - tested * x["test"]) / sqrt(tested * x["test"] * (1 - x["test"]))
    mean = (v["bytes-attempt"] * x["a"] + v["bytes-online"]) / 1e3
    times = f"{v['cpu-party']:.0f}, {c['cpu-party-offline'][0] / n['timed attempts']:.0f}" if "cpu-party" in v else "-"
    pool = pooled.setdefault((key[0], key[3]), [0, 0, 0.0, 0.0, 0])
    for i, more in enumerate((passed, tested, tested * x["test"], tested * x["test"] * (1 - x["test"]), n["bytes-later"])):
        pool[i] += more
    print(f"{key[0]}, {key[1]} of {key[2]}, {key[3]}, {key[4]} | {n['bytes-later']} | {v['bytes-later'] / 1e3:.1f}, {v['in-bytes-later'] / 1e3:.1f}, {v['bytes-online'] / 1e3:.2f}; "
          f"{mean:.1f} ({x['any']:.1f}, {x['down']:.1f}, {x['after']:.2f}) | {passed} of {tested}, {passed / tested:.3f} ({x['test']:.3f}), {z:+.1f} | "
          f"{v['format-rate']:.3f} ({x['fit']:.3f}) | {v['rounds-online']:.2f}; {v['rounds-offline']:.0f} | {times} | {v['bytes-keygen'] / 1e3:.1f}, {v['rounds-keygen']:.0f}")
for (name, rounds), (passed, tested, aim, variance, signed) in sorted(pooled.items()):
    print(f"all cells of {name} in {rounds} rounds: {signed} signatures, {passed} of {tested} tests passed, {passed / tested:.4f} for {aim / tested:.4f}, z {(passed - aim) / sqrt(variance):+.1f}")
