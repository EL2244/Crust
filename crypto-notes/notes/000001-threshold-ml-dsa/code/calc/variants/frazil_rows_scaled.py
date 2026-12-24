"""Stored rows of Frazil's crates at the computed numbers of attempts and bodies, beside the counts (ideas/across/frontier.md, the forms beside eight corrupt;
proofs/frazil.md, section 6; proofs/seed-engine-coverings.md, section 5; proofs/frazil-large.md, section 7).

Run:  python3 frazil_rows_scaled.py      (a second)

A run holds few signatures, so its costs carry the luck of its attempts. The rows come from benchmarks/rows, on deep circuits and streams from AES, and in part 4 from Keccak. The chances of
the test and of the format come from the stored outputs of moulin_tables_costs.py, coverings_costs.py and tables_large_costs.py, at three digits. A signature takes
1 / (test x format) attempts, and w / (1 - (1 - test)^w) / format bodies at w positions a step. The part ahead of the message follows the attempts that a run
prepared, and the part after it the bodies, which is rough for the few bytes that a list sends once. A signer's part ahead is its total less the most that a party
spends after the message. A holder that does not sign has the part ahead alone, and the larger of the two counts. A cell of a count may mix two schedules, where a row runs one.
For large groups a list has one attempt, so all costs follow the attempts. There the specification has one profile for each size, that of the count for pair keys.
The crate has points of eight bits, where the count among 25 has five. On keys of three the count charges more for deals that a batch leaves unused (half a unit of 24 or 49 words among 50 and 100, against 8).
"""
import json
import re
import sys
from pathlib import Path

HERE, bad = Path(__file__).resolve().parent, []
lines = lambda name: (HERE / name).read_text().splitlines()
chances = lambda line: [(float(a), float(b)) for a, b in re.findall(r"test ([\d.]+), format ([\d.]+)", line)]


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name)
    bad.extend([] if holds else [name])


def stored(design, keep):
    out = {}
    for r in map(json.loads, (HERE / f"../../../benchmarks/rows/{design}.jsonl").read_text().splitlines()):
        if keep(r["setting"]):
            group = out.setdefault(json.dumps(r["setting"]), dict(r["setting"]))
            group[r["what"]], group["runs", r["what"]] = r["value"], r["runs"]
    return [g for g in out.values() if "bytes-later" in g]


def scaled(g, test, fit):
    """kB sent and received, core-seconds, attempts and rounds of a signature, at these chances."""
    a, steps = 1 / (test * fit), 1 / (1 - (1 - test) ** g["width"]) / fit
    ahead, after = a * g["bytes-attempt"] / g["bytes-offline"], g["width"] * steps / g["bodies"]
    part = lambda whole, off, on: max((g[whole] - g[on]) * ahead + g[on] * after, g[off] * ahead) / 1e3
    return (part("bytes-later", "bytes-offline", "bytes-online"), part("in-bytes-later", "in-bytes-offline", "in-bytes-online"),
            part("cpu-party", "cpu-party-offline", "cpu-party-online"), a, (g["rounds"] - 1) / fit + steps)


def row(name, g, test, fit, count):
    x = scaled(g, test, fit)
    print("   %s, %d rounds | %d signatures, %.2f prepared: %.1f; %.0f; %.3g | %.2f attempts, %.2f rounds: %.1f; %.0f; %.3g | %d; %d"
          % (name, g["rounds"], g["runs", "bytes-later"], g["bytes-offline"] / g["bytes-attempt"], g["bytes-later"] / 1e3, g["in-bytes-later"] / 1e3, g["cpu-party"] / 1e3, x[3], x[4], *x[:3], *count))
    return x[0] - count[0], x[1] - count[1], g["bytes-later"] / 1e3 - count[0]


ROWS = stored("frazil", lambda s: (s["circuits"], s["streams"]) == ("deep", "aes"))
find = lambda **k: next(g for g in ROWS if all(g.get(x) == y for x, y in k.items()))
HEAD = "row | as run, with the attempts prepared for a signature: kB sent; received; core-seconds | the same at the computed numbers | the count at 3.2 or 2.15 rounds: sent; received"

print("1. All seeds, on slots. " + HEAD)
text, gaps = lines("moulin_tables_costs.out"), []
for T, N, f in ((3, 4, 1), (5, 7, 2), (7, 10, 3), (9, 13, 4), (13, 19, 6), (17, 25, 8)):
    at = [i for i, x in enumerate(text) if x.startswith(f"   {T} of {N}, {f} corrupt |")]
    for i, rounds in zip(at, (3, 2)):
        gaps.append(row(f"{T} of {N}", find(t=T, n=N, rounds=rounds, degree=None), *chances(text[i + 1])[0], [int(v) for v in re.findall(r"(\d+)/(\d+)", text[i])[1]]))
check("the bytes sent meet the rounded cells within %.1f kB; control, the rows as run miss them by up to %.1f" % (max(abs(x[0]) for x in gaps), max(abs(x[2]) for x in gaps)),
      max(abs(x[0]) for x in gaps) < 1 < max(abs(x[2]) for x in gaps))

print("\n2. A covering by sets of ten among 25, with unseen parts. " + HEAD)
text, gaps = lines("coverings_costs.out"), []
for T, name in ((17, "17 of 25, f 8, d 10, second family:"), (21, "21 of 25, f 8, d 10:")):
    i = max(i for i, x in enumerate(text) if x.startswith("   " + name) and "signs with" in x)
    cells = re.findall(r"(\d+); \d+, (\d+); [\d.]+", text[i])
    for rounds, cell, chance in zip((3, 2), (cells[0], cells[2]), chances(text[i + 1])):
        gaps.append(row(("17 fixed", "any 21")[T > 17], find(t=T, n=25, rounds=rounds, degree=10), *chance, [int(v) for v in cell]))
check("bytes sent and received meet the rounded cells within %.1f kB; control, the bytes sent as run miss them by up to %.1f" % (max(abs(v) for x in gaps for v in x[:2]), max(abs(x[2]) for x in gaps)),
      max(abs(v) for x in gaps for v in x[:2]) < 2 < max(abs(x[2]) for x in gaps))

print("\n3. Large groups, one attempt a list. row | as run, with the share of attempts that signed: kB sent; received; core-seconds | the same at the computed share | the count: sent; received")
text, seen, gaps = lines("tables_large_costs.out"), {}, []
for g in stored("frazil-large", lambda s: s["circuits"] == "deep" and s["chain"] == 0 and "absent" not in s and (s["n"] < 100 or s["batch"] == 68)):
    pair, i = (next((i for i, x in enumerate(text) if re.match(r"   %d of %d, .* %d slots, keys of %d " % (g["t"], g["n"], g["slots"], keys), x)), None) for keys in (2, g["keys"]))
    if i is None:
        continue
    test, fit = chances(text[pair + 1])[0]
    k, count = g["accept"] / (test * fit), re.search(r"\| (\d+) \(\d+\)/(\d+) at", text[i]).groups()
    seen[g["t"]] = test * fit
    if g["n"] > 25 and g["keys"] == 2:
        gaps.append((k * g["bytes-later"] / 1e3 - int(count[0]), k * g["in-bytes-later"] / 1e3 - int(count[1]), g["bytes-later"] / 1e3 - int(count[0])))
    print("   %d of %d, keys of %d | %d signatures, %.3f of %d: %.1f; %.0f; %.3f | %.3f: %.1f; %.0f; %.3f | %s; %s"
          % (g["t"], g["n"], g["keys"], g["runs", "bytes-later"], g["accept"], g["runs", "accept"], g["bytes-later"] / 1e3, g["in-bytes-later"] / 1e3, g["cpu-party"] / 1e3,
             test * fit, k * g["bytes-later"] / 1e3, k * g["in-bytes-later"] / 1e3, k * g["cpu-party"] / 1e3, *count))
check("on pair keys among 50 and 100, bytes sent and received meet the rounded cells within %.1f kB; control, the bytes sent as run miss them by up to %.1f" % (max(abs(v) for x in gaps for v in x[:2]), max(abs(x[2]) for x in gaps)),
      len(gaps) == 2 and max(abs(v) for x in gaps for v in x[:2]) < 1 < max(abs(x[2]) for x in gaps))
key = next(x for x in (HERE / "../../../benchmarks/designs.toml").read_text().split("[[design]]") if 'id = "frazil-large"' in x)
rate, at = float(re.search(r"rate = ([\d.]+)", key)[1]), dict(re.findall(r"(\d+) = (0\.\d+)", key))
check("the shares meet those by which benchmarks/designs.toml scales its tables within 0.001; control, the test alone does not",
      all(abs(v - float(at.get(str(t), rate))) < 0.001 for t, v in seen.items()) and abs(test - rate) > 0.001)

print("\n4. All seeds, streams from Keccak on four states, with the first T holders signing. row | as run: signatures, batches, share of attempts that signed; kB sent; received; core-seconds"
      " | the same at the computed numbers")
text, off = lines("moulin_tables_costs.out"), []
for g in sorted(stored("frazil", lambda s: (s["circuits"], s["streams"]) == ("deep", "keccak")), key=lambda g: (g["n"], -g["rounds"])):
    at = [i for i, x in enumerate(text) if x.startswith(f"   {g['t']} of {g['n']}, {g['f']} corrupt |")][3 - g["rounds"]]
    x, y = (scaled(v, *chances(text[at + 1])[0]) for v in (g, find(t=g["t"], n=g["n"], rounds=g["rounds"], degree=None)))
    off.append((x[0] - y[0], g["bytes-later"] / 1e3 - y[0]))
    print("   %d of %d, %d rounds | %d, %d, %.2f; %.1f; %.0f; %.3g | %.1f; %.0f; %.3g"
          % (g["t"], g["n"], g["rounds"], g["runs", "bytes-later"], g["runs", "bytes-attempt"] // g["batch"], g["accept"], g["bytes-later"] / 1e3, g["in-bytes-later"] / 1e3, g["cpu-party"] / 1e3, *x[:3]))
check("the bytes sent meet those on AES within %.1f kB; control, the rows as run miss them by up to %.1f" % (max(abs(v[0]) for v in off), max(abs(v[1]) for v in off)),
      max(abs(v[0]) for v in off) < 1 < max(abs(v[1]) for v in off))
sys.exit(1 if bad else 0)
