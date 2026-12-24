"""Key generation of Serac and Frazil on a covering (proofs/seed-engine-coverings.md, section 5).

Run:  python3 coverings_keygen.py      (seconds)
The counts are those of moulin_cores_keys.py (Serac) and moulin_tables_constants.py (Frazil), read at the degree d of the covering.
Each seed gives the same streams, so the volume is the count for one seed times the seeds at the busiest party (coverings_sets.out).
"""
import contextlib
import io
import sys
from math import comb
from pathlib import Path

HERE, q, bad = Path(__file__).resolve().parent, 8380417, []
engine = {"__file__": str(HERE / "seed_engine_costs.py"), "__name__": "x"}
with contextlib.redirect_stdout(io.StringIO()):
    exec((HERE / "seed_engine_costs.py").read_text().split("class Cores")[0], engine)
base = {k: engine[k] for k in ("batch", "blocks", "values")} | {"comb": comb, "WRONG": False}
serac, frazil = base | {"P": 330 * 2 ** 17 * q + 1}, base | {"P": 60392640 * q + 1}
exec("each = " + (HERE / "moulin_cores_keys.py").read_text().split("\neach = ")[1].split("\nwindow = ")[0], serac)
exec("def keygen" + (HERE / "moulin_tables_constants.py").read_text().split("def keygen")[1].split("\nx = ")[0], frazil)
SEEDS = {8: (comb(24, 8), comb(24, 8)), 9: (104560, 104975), 10: (27324, 28138), 11: (9576, 11111)}      # at the busiest of 25: plain, with good members


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name)
    bad.extend([] if holds else [name])


def count(d):
    """Serac: kB, rounds, GB of streams, kB with tags. Frazil: kB, rounds, GB of streams."""
    plain, good = (x / comb(24, d) for x in SEEDS[d])
    a, t = serac["row"](25, d, 0), serac["row"](25, d, 1)
    kb, rounds, stream = frazil["keygen"](25, d, 2816, 0, 6 * 26 + 80 + 4 * 96 + 2)
    return sum(a[:4]) / 1e3, a[5], a[6] / 8e9 * good, sum(t[:4]) / 1e3, kb, rounds, stream * plain


x = "%.0f, %d, %.0f, %.0f; %.0f, %d, %.0f" % count(8)
check("control: on all seeds the count returns the rows for 8 of 25 of both scripts: " + x, x == "45, 19, 60, 182; 61, 19, 69")
print("25 holders, 8 corrupt. Serac: kB sent, rounds, GB of streams, kB sent with tags | Frazil: kB sent, rounds, GB of streams")
for d in (9, 10, 11):
    print("   d = %d: %.0f, %d, %.2g, %.0f | %.0f, %d, %.2g" % (d, *count(d)))
sys.exit(1 if bad else 0)
