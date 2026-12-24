"""The shift b_0 at wide nonces, as a share of its value at the reference widths.

Run:  python3 wide-nonce-shift.py

It serves "Where the single-challenge road ends" in proofs/glaze-variants.md and the columns at 0.86 b_0 in proofs/lower-bounds/masked-sharing.md,
whole-root.md and call-bits.md. The formula is b_0^2 = n tau sum_m rho_m^2 / sigma_m^2 over the eleven polynomials (masked-sharing.md, section 2).
The pair of key widths is that of Table 1 there, which is hard by a heuristic, and further pairs are read from leak.out. Attempts are the
estimate exp(8 T b_0 sqrt F) of glaze-variants.md, with the least factor F read from local-nonce-sharing.out.
Glaze draws the second part of its nonces at the printed deviations less the rounding of the cells. The wide widths of the estimate are net of
this rounding, while Table 1 of glaze-variants.md prints deviations that hold it, so its first row is given in both ways.
"""
import re
import sys
from math import exp, sqrt
from pathlib import Path

HERE, Q, T, bad = Path(__file__).resolve().parent, 8380417, 17, []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name)
    bad.extend([] if holds else [name])


def shift(widths, r1=6.3, r2=1.41):
    """b_0, and the share of its square on the first part."""
    a, b = (sum(r * r / s ** 2 for s in part) for r, part in zip((r1, r2), widths))
    return sqrt(256 * 49 * (a + b)), a / (a + b)


CELLS = T * ((Q - 1) >> 11) ** 2 / 12                             # the variance of the rounding of T cells of 11 bits, as in variants/_glaze_rows.py
bare = lambda s: sqrt(s * s - CELLS)
REFERENCE = ([124000] * 5, [24500] * 6)
WIDE = ([137500] * 4 + [133375], [28080] * 5 + [44700])           # glaze-variants.md, step 1 of the estimate
ROW = ([135000] * 5, [29000] * 5 + [60000])                       # glaze-variants.md, Table 1, first row, with the rounding of the cells
CURVE = [(float(a), float(b)) for a, b in re.findall(r"\(([\d.]+), ([\d.]+)\)", re.search(r"\(r2, r1\): .*", (HERE / "leak.out").read_text())[0])]
F = float(re.search(r"17 of 25: .* optimum ([\d.]+)", (HERE / "local-nonce-sharing.out").read_text())[1])
least = lambda widths: min(shift(widths, r1, r2)[0] for r2, r1 in CURVE)

b0, share = {}, {}
print("widths | b_0 at the pair (1.41, 6.3), over the reference | its share on the first part | the ratio at the least of the %d stored pairs | attempts at 17 of 17; at F = %.2f" % (len(CURVE), F))
for name, widths in (("reference", REFERENCE), ("wide nonces", WIDE), ("first row of Table 1, less the rounding", (ROW[0], [bare(s) for s in ROW[1]])), ("the same, rounding left in", ROW)):
    b0[name], w = shift(widths)
    share[name] = b0[name] / b0["reference"]
    print("   %s | %.5f, %.3f | %.2f | %.3f | %.1f; %.1f" % (name, b0[name], share[name], w, least(widths) / least(REFERENCE), exp(8 * T * b0[name]), exp(8 * T * b0[name] * sqrt(F))))
print("   the wide widths of the second part with the rounding put in: %.0f and %.0f" % tuple(sqrt(s * s + CELLS) for s in WIDE[1][-2:]))
check("b_0 is 0.02028 at the reference widths; control, not at the widths of the two parts exchanged", round(b0["reference"], 5) == 0.02028 != round(shift(([24500] * 5, [124000] * 6))[0], 5))
check("wide nonces give 0.86, and the first row 0.85, or 0.84 as printed; control, wide nonces with no centred row do not give 0.86",
      [round(share[k], 2) for k in list(share)[1:]] == [0.86, 0.85, 0.84] and round(shift((WIDE[0], [28080] * 6))[0] / b0["reference"], 2) != 0.86)
sys.exit(1 if bad else 0)
