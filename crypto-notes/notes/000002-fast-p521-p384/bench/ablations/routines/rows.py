#!/usr/bin/env python3
"""rows.py PROCESS.csv ... > routines.csv: medians over processes, per item (a product, a doubling or a step); chained: cycles from operand to result."""
import collections, csv, sys
from statistics import median

read = collections.defaultdict(list)
for path in sys.argv[1:]:
    for r in csv.DictReader(l for l in open(path) if not l.startswith("#")):
        read[(r["curve"], r["backend"], *r["what"].split(";"), r["routine"], int(r["items"]))] += [r] * (float(r["repeated"]) > 0)
assert read and all(read.values()), "a piece never had the core alone"
mid = lambda v, k: median(float(r[k]) for r in v)
each = {k[:4]: mid(v, "repeated") / k[6] for k, v in read.items()}
out = csv.writer(sys.stdout, lineterminator="\n")
out.writerow("comparison curve backend op form base scenario cycles ns ratio spread runs how items chained routine".split())
for (curve, variant, op, form, base, routine, n), v in read.items():
    c, chained, b = [float(r["repeated"]) for r in v], [float(r["chained"]) for r in v if float(r["chained"])], each.get((curve, variant, op, base))
    out.writerow(["routine", curve, variant, op, form, base, "repeated", f"{median(c) / n:.1f}", f"{mid(v, 'ns') / n:.2f}", f"{median(c) / n / b:.3f}" if b else "", f"{max(c) / min(c) - 1:.3f}", len(c),
                  "a piece of the shared assembly", n, f"{median(chained):.1f}" if chained else "", routine])
