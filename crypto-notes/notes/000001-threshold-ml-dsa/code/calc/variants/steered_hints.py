"""The chance that the hints of a steered attempt fit, on a model of steering: the tables that the models of cost read in _ramp.py, capped_joint.py,
centred_pass.py and _capped_joint_glaze.py.

Run: python3 steered_hints.py            computes all rows again and compares them with _steered_hints.txt and with these tables
     python3 steered_hints.py --write    writes _steered_hints.txt
(needs a C compiler; about eight minutes on four cores)

The model follows Rime's rule (specs/rime.md, section 7): the best of 4,096 shifts, then the best of eight challenges that pass the filter, one for each
choice on the three places nearest to an edge. It is ideal in four points. A shift is a sum of two stored vectors, each from a list of 64, with uniform entries.
Scores are mean counts of hints. Challenges are fresh draws. The hidden noise is normal, and the chance over it is summed exactly.
A centred row is a premise and no run of nearest plane: the residual at place j of the row is normal with deviation 400,000 2^(-0.04 (j + 10)), and two or three
such residuals add up. centred_pass.py sets this beside the pass that is measured on a true basis, which is higher.
Each row takes twelve keys, and all rows of a kind share their seeds. The printed error counts attempts as independent.
"""
import ast
import importlib
import sys
from pathlib import Path

from _steered_hints import HERE, rate, stored

sys.path.insert(0, str(HERE.parent / "rime"))
FIVE, ROW = range(23000, 37001, 2000), range(30000, 80001, 10000)
JOBS = [("65", 0, s, s, 480, 11) for s in range(19000, 28001, 1500)] + [("65", 2, s, 50000, 360, 12) for s in FIVE] + \
    [("65", 3, s, r, 360, 12) for s in FIVE for r in ROW] + [("87", 0, s, s, 480, 11) for s in range(15000, 24001, 1500)] + \
    [("87", 3, s, r, 360, 12) for s in range(21000, 33001, 2000) for r in ROW[:4]]
run = lambda fmt, parts, five, row, attempts, seed: rate(attempts, 12, 3, five, row, min(parts, 1), max(parts, 1), seed, fmt)
checks = []


def check(name, holds):
    checks.append(bool(holds))
    print("ok  " if holds else "FAIL", name, flush=True)


def numbers(name, start, lines=1):
    """The decimal fractions in a table of another script, read from its text, since an import would run the script."""
    text = (HERE / name).read_text().splitlines()
    at = next(i for i, line in enumerate(text) if line.startswith(start))
    tree = ast.parse("\n".join(text[at:at + lines]))
    return [x.value for x in sorted((x for x in ast.walk(tree) if isinstance(x, ast.Constant) and isinstance(x.value, float)), key=lambda x: (x.lineno, x.col_offset))]


lines = ["%s %d %d %d %d %.4f %.4f %.2f %.2f" % (*job[:5], *run(*job)) for job in JOBS]
if "--write" in sys.argv:
    head = "# python3 steered_hints.py --write\n# format, residuals that add up (0: no centred row), deviations of five rows and of the first, attempts, rate, error, hints, hints on the first row\n"
    (HERE / "_steered_hints.txt").write_text(head + "\n".join(lines) + "\n")
found = {(x[0], int(x[1]), int(x[2]), int(x[3])): float(x[5]) for x in map(str.split, lines)}
column = lambda fmt, parts: [p for key, p in found.items() if key[:2] == (fmt, parts)]
for fmt in ("65", "87"):
    print("ML-DSA-%s, no centred row, 480 attempts: " % fmt + "; ".join("%d %.4f +- %.4f" % (key[2], *x) for key, x in stored().items() if key[:2] == (fmt, 0)))
print("ML-DSA-65, two residuals, a row of 50,000, 360 attempts: " + "; ".join("%d %.4f" % (s, found["65", 2, s, 50000]) for s in FIVE))
for fmt, rows in (("65", ROW), ("87", ROW[:4])):
    print("ML-DSA-%s, three residuals, 360 attempts, errors up to %.4f | rows of %d to %d" % (fmt, max(x[1] for key, x in stored().items() if key[:2] == (fmt, 3)), rows[0], rows[-1]))
    for s in sorted({key[2] for key in found if key[:2] == (fmt, 3)}):
        print("  %d | " % s + " ".join("%.4f" % found[fmt, 3, s, r] for r in rows))
check("all %d rows return the stored file" % len(lines), found == {key: x[0] for key, x in stored().items()})
TABLES = (("_ramp.py", "PLAIN", 1, column("65", 0)), ("capped_joint.py", "none =", 1, column("65", 0)),
          ("centred_pass.py", "other =", 1, column("65", 2)), ("_capped_joint_glaze.py", "cen=", 9, column("65", 3)))
check("the tables of the models hold these rows", all(numbers(*x[:3]) == x[3] for x in TABLES))

curve = importlib.import_module("_fit").hint_curve
for fmt in ("65", "87"):
    fit, low, high = curve(int(fmt))
    gaps = [(key[2], x[0] - fit(key[2]), x[1]) for key, x in stored().items() if key[:2] == (fmt, 0) and low <= key[2] <= high]
    print("ML-DSA-%s, the model less the rule itself (rime/curves.py): " % fmt + "; ".join("%d %+.4f" % g[:2] for g in gaps))
    check("at ML-DSA-%s the model lies within 0.015 of the rule" % fmt, max(abs(g[1]) for g in gaps) < .015)
none, one = rate(120, 0, 3, 22000, 22000, 0, 1, 11)[0], rate(120, 12, 0, 25000, 25000, 0, 1, 11)[0]
check("control: with no shift the rate at 22,000 falls to %.2f, and with one challenge that at 25,000 to %.2f" % (none, one), none < .4 and one < found["65", 0, 25000, 25000] - .1)
print("%d of %d checks hold" % (sum(checks), len(checks)))
sys.exit(0 if all(checks) else 1)
