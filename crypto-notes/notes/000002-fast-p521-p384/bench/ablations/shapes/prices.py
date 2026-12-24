#!/usr/bin/env python3
"""prices.py SHAPES.csv: the costs that writeup/arguments/shapes/chain_shapes.py takes, in cycles, from the two layouts with one chain.
A table point is the one table's work in lanes over its 32 points, a table scan its lookups over 128; a further level is six of the
table's 59 products; a sum is what the work in lanes of four merged digits takes beyond these, over 72."""
import csv, sys
R = [r for r in csv.DictReader(open(sys.argv[1])) if (r["curve"], r["backend"]) == ("P-384", "ifma")]
cycles = lambda comparison, form, base=None: next(float(r["cycles"]) for r in R if (r["comparison"], r["form"]) == (comparison, form) and base in (None, r["base"]))
table, merged = cycles("phases", "lanes", "one table"), cycles("phases", "lanes", "four merged digits")
point, scan, level = table / 32, cycles("phases", "look-ups", "one table") / 128, 6 * table / 59
print("# backend, bits, call, addition, sum, table point, inversion, further level, lanes, scan of 16 entries, widths in use")
print(f"P-384 ifma,384,{cycles('shape-256', 'four merged digits'):.0f},{cycles('steps', 'addition on the chain'):.0f},"
      f"{(merged - 32 * point - 48 * scan - level) / 72:.0f},{point:.0f},0,{level:.0f},4,{scan:.1f},4+4+4+4")
