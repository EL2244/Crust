#!/usr/bin/env python3
"""Single terms of security/generator-rings.md, proofs/glaze.md and security/ladder-glaze.md that are counted from printed inputs.

Run: python3 generator_rings.py   (mpmath; seconds)
Rows come from the tables of the pages, prices and levels from margins/tables.out, parameters and counts from outputs in calc/variants, and times
from benchmarks/rows. No attack is priced here. Each line is checked against the figure that the page prints.
"""
import json
import re
from math import comb, exp, log2, sqrt
from pathlib import Path
from statistics import median

from mpmath import det, eigsy, expjpi, matrix, mpf, pi, sin

NOTE = Path(__file__).resolve().parents[3]
read = lambda path: (NOTE / path).read_text()
checks = []


def check(text, holds):
    checks.append(bool(holds))
    print("ok  " if holds else "FAIL", text)


def table(path, title):
    """The cells of the table under a title, by the first cell of each row."""
    lines = read(path).split(title)[1].split("\n\n")[1].splitlines()[2:]
    return {c[0]: c[1:] for c in ([x.strip() for x in line.strip("|").split("|")] for line in lines)}


def gates(name):
    """The price in gates of an instance of Table 14, or the level of the standard key."""
    cells = next(x for x in read("code/calc/margins/tables.out").splitlines() if x.startswith("| " + name)).split("|")
    return float(cells[2 if name == "gates" else 6])


print("1. security/generator-rings.md: the basis zeta, ..., zeta^(p-1) times 1 - zeta, in the canonical embedding")
gap = lambda values: sum(log2(x) for x in values) / len(values) / 2 - log2(min(values)) / 2
total = plain = 0
for p in (5, 7, 11):
    embed = lambda factor: matrix([[factor(u) * expjpi(mpf(2 * u * i) / p) for i in range(1, p)] for u in range(1, p)])
    gram = lambda m: (m.H * m).apply(lambda x: x.real)
    g = gram(embed(lambda u: 1 - expjpi(mpf(2 * u) / p)))
    seen, formula = sorted(eigsy(g, eigvals_only=True)), [4 * p * sin(k * pi / (2 * p))**2 for k in range(1, p)]
    part = log2(p) / (2 * (p - 1)) - log2(2 * sin(pi / (2 * p)))
    check("p = %d: eigenvalues 4p sin^2(k pi/2p), determinant p^p, gap %.2f bits" % (p, gap(seen)),
          max(abs(a - b) for a, b in zip(seen, formula)) < 1e-9 and abs(det(g) / p**p - 1) < 1e-9 and abs(gap(seen) - part) < 1e-9)
    total, plain = total + gap(seen), plain + gap(list(eigsy(gram(embed(lambda u: 1)), eigvals_only=True)))
check("the gap is %.2f bits; control, with no factor it is the first gap, %.2f" % (total, plain), "%.2f %.2f" % (total, plain) == "4.37 3.60")

print("2. proofs/glaze.md, Counts: prepared attempts for a signature, K_b/((1 - (1 - p)^K_b) pass) with p = e^-Lambda (1 - e^-3.5); log2 of 2^72 over it")
rows, blocks = table("proofs/glaze.md", "**Table 3.**"), {k: int(c[5]) for k, c in table("specs/glaze.md", "**Table 1.** Rows").items()}
took = {k: blocks[k] / (1 - (1 - exp(-float(c[3])) * (1 - exp(-3.5)))**blocks[k]) / float(c[5]) for k, c in rows.items()}
for k, about, cap in (("13 of 19", 460, "63.2"), ("14 of 20", 730, "62.5"), ("20 of 20", 550, "62.9")):
    x = took.pop(k)
    check("%s: %.0f attempts, 2^%.2f signatures" % (k, x, 72 - log2(x)), round(x, -1) == about and "%.1f" % (72 - log2(x)) == cap)
check("the other %d rows: 2^%.2f signatures or more" % (len(took), 72 - log2(max(took.values()))), 72 - log2(max(took.values())) > 64)

print("3. proofs/glaze.md, Interpreting the bound: losses of Lemmas C and F at 2^64 runs | price over ML-DSA-65 in gates | twice the loss")
sizes, stock = [tuple(map(int, k.split(" of "))) for k in rows], gates("gates")
hops = lambda t, n: 64 + log2(2 * (n - t + 1))
for name, instance, loss, printed, room in (
        ("ring-LWE, 5 hops a run", "Unaided Moulin's engine", 64 + log2(5), "66.3", 181),
        ("MLWE_38, 2m hops a run, Table 3", "Unaided Moulin's escrow", max(hops(*s) for s in sizes), "67.8", 141),
        ("MLWE_38 at 17 of 25", "Unaided Moulin's escrow", hops(17, 25), "68.2", 141),
        ("MLWE_6, 32(T - 1) hops", "Unaided Moulin's trapdoor rows", log2(32 * (max(sizes)[0] - 1)), "9.3", 141)):
    over = gates(instance) - stock
    check("%s: %.2f | %.1f | %.1f" % (name, loss, over, 2 * loss), float(printed) - 0.06 < loss < float(printed) + 0.05 and room <= over < room + 1 and 2 * loss < over)

print("4. proofs/glaze.md, The end and Credit: the argument at 192 bits (variants/glaze_argument.out)")
a = {k: int(v) for k, v in re.findall(r"(\w+) (\d+)", read("code/calc/variants/glaze_argument.out").splitlines()[1].split(":")[1])}
P, n, eta, d0, height = 240 * 8380417 * 2**13 + 1, a["N"], a["eta"], a["d0"], a["beta"] * (a["mu"] + a["lp"])
block = n * eta * height + eta * n * int(log2(n)) // 2 + height * (d0 + 1) * a["columns"]  # combine each leaf, transform the sent test, interpolate
work = log2(2**24 * (max(sizes)[0] - 1) * 2**64 + 2**24 * (max(sizes)[0] - 1) * 32)
check("%d rows; one extraction takes 2^%.2f products, under 2^24" % (height, log2(block)), height == 88 and block < 2**24)
check("on T - 1 blocks for 2^64 answered attempts and 32 heavy draws: 2^%.2f products, under 2^92.3" % work, work < 92.3)
product = 6 * 44 * 44 * 3  # 6ab gates as in margins/fixed_work.py, three times for the reduction modulo P
check("at 2^%.1f gates a product 2^%.1f gates, under the 2^108 of 2^90 calls at 2^18 gates" % (log2(product), work + log2(product)), work + log2(product) < 108)
uniform = log2(comb(n, d0 + 2)) - eta * log2(P)
powers = uniform + eta * log2(height)  # C(N, d0 + 2) (rows/P)^eta, the bound of ePrint 2025/061 (January 2025), section 4.4
check("degree test: 2^%.1f with uniform coefficients, 2^%.1f with powers of one value" % (uniform, powers), "%.1f %.1f" % (uniform, powers) == "-207.0 -77.8")

print("5. proofs/glaze.md, times: a dealer's check at 2 ms a rest (proofs/glaze-keygen.md, section 5), and the pool")
rests = lambda row: int(re.search(re.escape(row) + r" \| [\d,]+; ([\d,]+)", read("code/calc/variants/glaze_key_check.out")).group(1).replace(",", ""))
small, large = rests("87 (1, 1), 13 of 19, 13 sign"), rests("87 (1, 1), 17 of 25, 17 sign")
check("{:,} rests at 13 of 19: {:.1f} minutes; {:,} at 17 of 25: {:.1f} hours".format(small, small / 30000, large, large / 1800000), round(small / 30000) == 12 and round(large / 1800000) == 10)
rows_of = lambda name: {r["id"].split("#")[1]: r for r in map(json.loads, read("benchmarks/rows/%s.jsonl" % name).splitlines())}
commit, engine = rows_of("glaze")["commit-ms-security192-log-n13-queries27"]["value"], rows_of("glaze-engine")
line = "%.1f ms an attempt at 8 of 8, %.2f ms at 20 of 20, %.0f s for 16,380 attempts at 8 of 8" % (commit / blocks["8 of 8"], commit / blocks["20 of 20"], commit * 16380 / blocks["8 of 8"] / 1000)
check("commitments at %.1f ms a block: %s" % (commit, line), line.startswith("5.2 ms") and ", 0.21 ms" in line and "85 s" in line)
fixed = [(r["value"] - r["setting"]["attempts"] * engine[k.replace("pool", "attempt")]["value"]) / 1000 for k, r in engine.items() if r["what"] == "cpu-party-pool"]
line = "%d sizes, %.1f to %.1f s, median %.1f s" % (len(fixed), min(fixed), max(fixed), median(fixed))
check("the engine's pool less its attempts: " + line, line == "13 sizes, 0.7 to 1.9 s, median 1.2 s")

print("6. security/ladder-glaze.md, the narrower key: G runs of key generation | margin in gates of G (Q 2^-192.6 + 2 Q^2 2^-384 + the instance) | of the instance alone")
instance = min(gates("Glaze's narrower key" + x) for x in (" on ML-DSA-87", ", levelled map", ", late form")) - 0.47 - 0.03  # less the loss and refused keys


def margin(g, proofs=None):
    """The level of security/margins.md: the work at which the bound reaches 1, at 2^18 gates a call."""
    proofs = proofs or g
    one, two = proofs * 2**-192.6 + g * 2**(18 - instance), proofs * 2.0**-383
    return 18 + log2(2 / (one + sqrt(one**2 + 4 * two))) - stock


for e in (0, 6, 7, 17, 18, 20):
    print("     2^%d | %+.1f | %+.1f" % (e, margin(2**e), instance - e - stock))
check("about 5 bits over at one run, over at 64, under at 128, about 13 under at 2^20", round(margin(1)) == 5 and margin(64) > 0 > margin(128) and round(margin(2**20)) == -13)
check("the instance keeps its room at 2^17 runs and loses it at 2^18", 17 < instance - stock < 18)
check("control, with G on the instance alone: %+.1f at 128 runs, so the proofs cause the loss" % margin(128, 1), margin(128, 1) > 5)
print("%d of %d checks hold" % (sum(checks), len(checks)))
raise SystemExit(not all(checks))
