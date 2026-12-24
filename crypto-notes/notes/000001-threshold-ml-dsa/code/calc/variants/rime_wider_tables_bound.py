"""The bound Xi of the masked-sum theorem on the accept tables of code/rime-wider (proofs/rime-wider.md, Table 2).

Run: python3 rime_wider_tables_bound.py   (under a minute)

Rows and tables are read from the crate's source. The bound is that of ../all-live/tables.py without the sharper damping,
at epsilon = 2^-110 and a score within 2^-57. All is in double precision, so the figures certify nothing. For each table
the script prints log2 Xi at orders 181 and 256 for each count of honest signers, and compares the largest with the certified bounds.
Two controls must miss the budget of 2^-59 at order 256: one honest signer fewer, and the entry of the cell above 0 moved by 2^-30.
The least count and the controls take grids that are eight times finer.
"""
import re
import sys
from pathlib import Path

CALC = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(CALC / "all-live"))
exec((CALC / "all-live" / "tables.py").read_text().split("for row in rows():")[0])      # Rule and xi

SRC = CALC.parent / "rime-wider" / "src"
PRINTED = ((10, -61.27, -59.39), (9, -61.02, -59.36), (13, -61.04, -59.66), (17, -61.32, -60.08), (17, -61.90, -60.66))  # last count, and the two bounds of rime_wider_tables_certify.out


class Plain(Rule):
    """The term r = h is not damped, and has closed forms."""

    def norm(self, c):
        if c < 1:
            return super().norm(c)
        at = np.concatenate([[-np.inf], self.e - self.B, [np.inf]])
        mass = np.where(at[:-1] > 0, ndtr(-at[:-1]) - ndtr(-at[1:]), ndtr(at[1:]) - ndtr(at[:-1]))
        return sqrt(exp(self.B**2) * float(self.psi**2 @ mass) / self.p**2 - 1)

    def rounding(self, c):
        if c < 1:
            return super().rounding(c)
        near = np.maximum(np.abs(self.e - self.B) - self.eta, 0)
        return sqrt(2 * self.eta * exp(self.B**2) * float(self.jump**2 @ np.exp(-near**2 / 2)) / sqrt(2 * pi)) / self.p

    def envelope(self, s):
        """As in Rule, but the margin of 1% for peaks between grid points shrinks with the square of the step."""
        if s not in self.memo:
            x = X[:1 + int(16 / STEP)]
            v = np.maximum(np.abs(self.smoothed(x, s)), np.abs(self.smoothed(-x, s)))
            v = np.maximum(v, np.append(v[1:], v[-1])) * (1 + 0.01 * (STEP / 0.0125)**2) + 1e-13 + self.window / (s * sqrt(2 * pi))
            self.memo[s] = np.concatenate([np.maximum.accumulate(v), np.ones(len(X) - len(x))])
        return self.memo[s]


def bound(rule, h, finer):
    """log2 Xi(h) at both orders."""
    global STEP, X, Z, ZMASS
    STEP, step = 0.0125 / finer, 0.02 / finer
    X, Z = np.arange(0, 44.0001, STEP), np.arange(step, 13.001, step)
    ZMASS = 2 * (ndtr(-(Z - step)) - ndtr(-Z))
    rule.memo = {}
    return xi(rule, h, 1.0, [181.0, 256.0])[0]


params, tables = ((SRC / f).read_text() for f in ("params.rs", "tables.rs"))
ramp = [[int(x.replace("_", "")) for x in r.split(",")] for r in re.findall(r"\[([\d_,\s]+)\]", params.split("const RAMP:")[1].split("= [")[1].split("];")[0])]
names = re.findall(r"=> \(tables::(\w+)\.to_vec\(\), (\d+)\)", params)
bad = 0


def check(text, holds):
    global bad
    bad += not holds
    print(("ok   " if holds else "FAIL ") + text, flush=True)


for row, (last, *printed) in zip(ramp, PRINTED, strict=True):
    (t, n, f), (name, cells) = row[:3], names[row[18]]
    psi = [int(w, 16) / 2.0**64 for w in re.findall(r"0x([0-9a-f]+)", tables.split("const %s:" % name)[1].split("];")[0])]
    assert len(psi) == 20 * int(cells) + 2 and t <= last
    rule = lambda w: Plain(row[13] / row[14], int(cells), w, 2.0**-57)
    R = rule(psi)
    x = {h: bound(R, h, 8 if h == t - f else 1) for h in range(t - f, last + 1)}
    fewer = bound(R, t - f - 1, 8)[1]
    moved = bound(rule([w + 2.0**-30 * (k == len(psi) // 2) for k, w in enumerate(psi)]), t - f, 8)[1]
    top = [max(v[k] for v in x.values()) for k in (0, 1)]
    print("%d of %d, f = %d, %s: B %.4f, p %.6f, slope %.4f; log2 Xi at orders 181/256:" % (t, n, f, name, R.B, R.p, (-log(R.p) - R.B**2 / 2) / R.B),
          ", ".join("%d: %.1f/%.1f" % (h, *v) for h, v in x.items()))
    check("the largest are %.2f and %.2f, within 0.03 of the certified %.2f and %.2f" % (*top, *printed), all(abs(a - b) < 0.03 for a, b in zip(top, printed)))
    check("control: one honest signer fewer gives %.1f, and the moved entry %.1f, both above -59" % (fewer, moved), min(fewer, moved) > -59)
sys.exit(bad > 0)
