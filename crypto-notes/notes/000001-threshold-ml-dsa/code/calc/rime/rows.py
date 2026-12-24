"""Prices Rime's stock rows again from their lines, and prints the table of the specification and the notes.

Run: python3 rows.py
From _rows.json and _rows_large.json (made by fit.py --all) come the lines, the ratio of the nonce's variances, the fitted rates c of
combining, the K for accept bits first, and the K and M in the last column of the last table; the rest is computed here from each line.
"""
import json
from math import exp, log2

from _fit import price
from _mldsa import SETS
from _renyi import Row, cost

priced = []
for name in ("_rows.json", "_rows_large.json"):
    print(name[1:-5].replace("_", " "))
    print("set | T of N | line | M | c | Lambda | b0 | b_max | log2 f_flag | log2 f_rel | log2 g | masked K, kB up, down | "
          "bits first K, kB up, down, rounds")
    for r in json.load(open(name)):
        v = [int(x) for x in r["line"].split()]
        row = Row(SETS[r["set"]], v[0], v[1], None, *v[4:], r["ratio"])
        c, x = r["c"], cost(row)
        priced += [dict(x, set=r["set"])] * (row.n <= 5)
        flags = price("flags", row, r["flags"]["k"], c)
        masked = price("masked", row, row.k, c, 10) if "masked10" in r else None
        cells = [r["set"], f"{v[0]} of {v[1]}", r["line"], f"{exp(row.ln_m):.4f}", f"{c:.3f}", f"{x['lam']:.0f}",
                 f"{row.b0:.4f}", f"{x['b_max']:.4f}", f"{log2(x['f_flag']):.1f}", f"{log2(x['f_rel']):.1f}",
                 f"{log2(x['g_bar']):.1f}",
                 f"{row.k}, {masked['up'] / 1e3:.1f}, {masked['down'] / 1e3:.1f}" if masked else "-",
                 f"{flags['k']}, {flags['up'] / 1e3:.1f}, {flags['down'] / 1e3:.1f}, {flags['rounds']:.2f}"]
        print(" | ".join(map(str, cells)))

print("log2 of the cost of a release at the worst shift over its proved mean, f_rel / (M g), on the rows up to five parties:", "; ".join(
    f"ML-DSA-{name}, {min(x):.1f} to {max(x):.1f}" for name in (65, 87) for x in
    [[log2(r["f_rel"] / (r["m"] * r["g_bar"])) for r in priced if r["set"] == name]]))
print("fewer signing queries, masked form")
print("set | T of N | 2^50 queries, success 1/2 or more: K, success, kB up a session, kB up a signature | "
      "2^50, failure 2^-8: K, kB up | 2^32, failure 2^-8: K, kB up | 2^64: mean released attempts a session")
for r in json.load(open("_rows.json")):
    cells = [r["set"], f"{r['t']} of {r['n']}"]
    for key, log_qs in (("half50", 50), ("masked50", 50), ("masked32", 32)):
        v = [int(x) for x in r[key]["line"].split()]
        row = Row(SETS[r["set"]], v[0], v[1], None, *v[4:], r["ratio"])
        assert cost(row, log_qs=log_qs)["lam"] <= 1640 and row.k > row.t
        p = price("masked", row, row.k, r[key]["c"], 10)
        cells.append(f"{row.k}, {1 - p['fail']:.2f}, {p['up'] * (1 - p['fail']) / 1e3:.1f}, {p['up'] / 1e3:.1f}"
                     if key == "half50" else f"{row.k}, {p['up'] / 1e3:.1f}")
    cells.append(f"{r['masked10']['k'] * r['m'] ** -r['t']:.1f}")
    print(" | ".join(map(str, cells)))
