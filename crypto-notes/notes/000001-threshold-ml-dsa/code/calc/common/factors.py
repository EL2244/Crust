#!/usr/bin/env python3
"""The three factors of a price, and the ratios printed in ideas/across/frontier.md.

    python3 calc/common/factors.py

The inputs are the data of the figures: totals, pass chances and counts of products.
Bytes a product are a quotient: all bytes of a signature over all its products.
"""
import json
import math
import pathlib

DATA = pathlib.Path(__file__).resolve().parents[3] / "figures" / "src" / "data"
rows = {r["id"]: r for r in json.loads((DATA / "factors.json").read_text())["rows"]}
designs = json.loads((DATA / "designs.json").read_text())["designs"]

print("design, attempts, products a signature, bytes a product")
for name, r in rows.items():
    r["all"] = r["products"] / r["accept"]
    r["each"] = r["total"] / r["all"]
    print(f"{name}, {1 / r['accept']:.2f}, {r['all']:,.0f}, {r['each']:.1f}")


def ratio(a, b, key):
    return rows[a][key] / rows[b][key]


print("gain of the scalar test in products, Shamir engine:", f"{ratio('gyre', 'moulin-majority', 'all'):.1f}")
print("gain of the scalar test in bytes, Shamir engine:", f"{ratio('gyre', 'moulin-majority', 'total'):.1f}")
print("ring-LWE over packed Shamir, bytes a product:", f"{ratio('moulin-unaided', 'moulin-packed', 'each'):.1f}")

# One product spends one dealt value and one part. With m parties in a batch and f = 8, each dealer sends
# m - 1 - (f + 1) points for a row that yields m - f values, and 2f + 1 of the m parties send a part.
f = 8
for name, m, bits in (("moulin-majority", 17, 44), ("gyre", 25, 23)):
    elements = (m - f - 2) / (m - f) + (2 * f + 1) / m
    print(f"{name}: {elements:.2f} elements of {bits} bits, {elements * bits / 8:.1f} bytes a product")
print("ratio of field widths:", f"{44 / 23:.1f}")

base = designs["graupel"]["bytes"]["value"]
for name in ("moulin-packed", "moulin-majority", "moulin-unaided"):
    print(f"{name} over graupel, bytes a signature: {designs[name]['bytes']['value'] / base:.0f}")
print("signer sets at 17 of 25:", f"{math.comb(25, 17):,}", "- sets free of eight cheaters:", math.comb(17, 17))
print("a list of 17 signatures:", f"{17 * 3309:,}", "bytes")
