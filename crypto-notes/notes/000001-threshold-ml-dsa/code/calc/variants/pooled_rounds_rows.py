"""The conditions beside the line on the rows of the mirrored pick under the plain rule: variance, format, widths, fresh strings and keys refused.

Run: python3 pooled_rounds_rows.py   (about two minutes)
The rates of the hint check are inputs, for the best of 16,384 offsets with no ranking, and the check of a key is that of _pooled_keys.py. Controls: the row 87; 17 of 25 of the plain rule returns its printed variance, rate, exponent and share."""
from math import comb, log2
from _pooled_levers import *
from _pooled_keys import Design, kc

HINTS["87"] = ([19, 21, 23, 25, 27], [.997, .985, .943, .844, .671])
ROWS = (("control: 87; 17 of 25", "87, 17 of 25", 25, 110000, 23500, 0.090, 64, (0.4, 5.4, 0.031)), ("87 narrower; 17 of 25", "87 narrower, 17 of 25", 25, 105000, 23000, 0.0435, 16, (0.385, 4.7, 0.5)),
        ("87; 17 of 25", "87, 17 of 25", 25, 105000, 23000, 0.0935, 16, (0.385, 4.7, 0.5)))
ok = True
print("row: v of the model, m over delta^2 and over the mean | format | omega^2, least omega kappa over delta | log2 of a string | one rest fails: sum, deviation, top, sizes | keys refused")
for name, key, n, first, second, v, K, (dev, top, floor) in ROWS:
    fmt, widths, var, rests, short, t = KEYS[key]
    d = Design(fmt, widths, t, n, first, second, kc.variance(gr.Row(fmt, widths, t, n, t, 1, 1, 0, 0, 0, 11)), v=v)      # where the sum passes the higher floor, the fill is the same
    raw, p, om, m = variance(fmt, widths, var, rests, first, second, t), passes(fmt, first, second), d.reserve / 1e4, v / t / fmt.tau * 2 ** 24
    parts = d.mean_fails(max(floor + 0.001 * (floor > 0.1), d.floor)), d.weighed(dev, 1, 3000)[0], d.top_fails(top), 2 ** d.sizes_fail(); share = rests * sum(parts); fresh = 14 + log2(8 * K) * log2(512 * fmt.k + 1) + 256 * (fmt.k - 1) * log2(129 / 2048)
    print("  %s (%d, %d): %.4f, %.0f, %.3f | %.3f | %.4f, %.1f | %.0f | %s | %.2f%%" % (name, first, second, raw, m, d.phi, p, om, sqrt(om * max(floor, d.floor) * m), fresh, ", ".join("%.1f" % log2(x) for x in parts), 100 * share))
    ok = ok and raw <= v and m >= 700 and second <= 45000 <= first <= 6.2 * second and om <= 0.052 and om * max(floor, d.floor) * m >= 2.55 and share < 0.045
    if "control" in name:
        ok = ok and abs(raw - 0.0885) < 1e-4 and abs(p - 0.92) < 0.01 and abs(fresh + 7025.9) < 1 and abs(share - 0.001) < 0.0004
print("ok" if ok else "FAIL")
raise SystemExit(0 if ok else 1)
