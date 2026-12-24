"""Numbers for proofs/lower-bounds/level-sharings.md: local tests beside a term at any T of N, and tests on long-term shares.

Run:  python3 level-sharings.py              prints the tables and checks
      python3 level-sharings.py --controls   starts the caps at 2^20, drops the factor of the sharing and drops the shift from both tail
                                             sets; the checks on them must then fail
Section 1 takes the certificates and the search of variants/_reject_term.py. At each of the seven losses of variants/reject_term.py it reads
Theorem 1 at the shares of the term and the hard pair that the search finds, with the better of two polishes of the certificates.
Section 2 takes the tail sets, the polynomials and their exact check from variants/share_contrast_level.py, and puts the changes of Lemma 3
into the masses: whole orders, the weight 1 / g0 on the moment, s / g0 for s, and the rule for eta. Each cell takes 1 / p0 just over the
count on fresh shares, delta = 2^-20 / Q and beta_0 = 2^-26 / Q.
"""
import math
import sys
from importlib.util import module_from_spec, spec_from_file_location
from multiprocessing import Pool
from pathlib import Path

import numpy as np

calc = Path(__file__).resolve().parent.parent
CONTROLS = "--controls" in sys.argv
down = lambda x, n=2: f"{math.floor(x / 10 ** (math.floor(math.log10(x)) - n + 1)) * 10 ** (math.floor(math.log10(x)) - n + 1):,.10g}"


def load(path):
    spec = spec_from_file_location(Path(path).stem, calc / path)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


# ---- section 1: any T of N beside a term ----
term, sharing = load("variants/_reject_term.py"), load("rime/_sharing.py")
LOSSES, REF, WIDE = (0.6, 0.8, 1, 1.5, 2, 2.5, 3), (124000, 24500), (136000, 30000)
TABLE = {  # Table 2 of reject-term.md, hard pairs by the rule for widths, with a term: log2 Q and the printed cell at 2^24, 2^30, the line and 2^64
    (14, 20, REF): ((24, 59), (30, 250), (34.97, 520), (64, 9990)), (14, 20, WIDE): ((24, 21), (30, 100), (36.28, 210), (64, 2280)),
    (13, 25, REF): ((24, 50), (30, 200), (35.32, 410), (64, 6570)), (13, 25, WIDE): ((24, 18), (30, 81), (36.58, 160), (64, 1560)),
    (17, 25, REF): ((24, 240), (30, 1780), (32.51, 2860), (64, 230000)), (17, 25, WIDE): ((24, 61), (30, 500), (34.07, 920), (64, 29000))}


def more(bits, lq):
    """What Theorem 1 adds for each signer, at most: the largest (1 + eps)(1 + eta) over all orders, over the least 1 + eta."""
    rows = term.orders(("R", bits), lq)
    return (1 + max(x[1] for x in rows)) * (1 + max(x[2] for x in rows)) / (1 + min(x[2] for x in rows))


def shared(job):
    t, n, widths, lq, keys, bits = job
    c = term.Case(t, float(lq), ("R", bits), widths, term.GATES, term.widen(bits), 1.0 if CONTROLS else float(sharing.best(t, n)), keys=keys)
    point = c.search()
    k = min(c.exact(*point)[0], c.exact(*point, polish=150)[0])
    return 1 / ((k * more(bits, lq)) ** t + 3 * t * 2.0 ** (-20 - lq))


cells = [(*row, lq, "gauss") for row, caps in TABLE.items() for lq, _ in caps] + [(17, 25, REF, lq, "concave") for lq in (24, 30, 64)]
with Pool(4) as pool:
    found = pool.map(shared, [(*c, bits) for c in cells for bits in LOSSES], chunksize=1)
least = {c: min(found[7 * i:7 * i + 7]) for i, c in enumerate(cells)}
show = lambda x: down(x, 3 if 1000 <= x < 10000 else 2)
print("attempts for one pass beside a term, by the rule: the least over seven losses | the cell of Table 2, at 2^24, 2^30, the line and 2^64")
for row, caps in TABLE.items():
    print("%d of %d, widths %d and %d: " % (*row[:2], *row[2]) + "; ".join(f"{show(least[(*row, lq, 'gauss')])} | {cell:,}" for lq, cell in caps))
print("17 of 25, widths 124000 and 24500, numbers of a log-concave key, at 2^24, 2^30 and 2^64: " + "; ".join(show(least[17, 25, REF, lq, "concave"]) for lq in (24, 30, 64)))
added = max(17 * 2.0 ** (-20 - lq) * n for lq, n in ((24, 34e3), (27, 22e4), (64, 25e7)))  # T delta over the least rate of these rows, with no term
factor = max(more(bits, lq) for bits in LOSSES for lq in range(20 if CONTROLS else 24, 65)) ** 17 + added
print(f"the new factors move a row by at most {100 * (factor - 1):.3f}%")
checks = [("the new factors move no row by 0.3%", factor < 1.003, True),
          ("no cell lies over the least by more than 2% up to the line, or 6% at 2^64",
           all(least[(*row, lq, "gauss")] > cell * (0.94 if lq == 64 else 0.98) for row, caps in TABLE.items() for lq, cell in caps), True),
          ("at 17 of 25 the least is 240, 1,750 and 220,000 or more, and 23, 1,200 and 220,000 or more on the numbers of a log-concave key",
           all(least[17, 25, REF, lq, keys] >= x for keys, xs in (("gauss", (240, 1750, 220000)), ("concave", (23, 1200, 220000))) for lq, x in zip((24, 30, 64), xs)), True)]

# ---- section 2: tests on long-term shares ----
source = calc / "variants" / "share_contrast_level.py"
base = {"__name__": "part"}
exec(source.read_text().split("CELLS = ")[0], base)
GRID, LEVEL, lt, EVEN, PAIRS = base["GRID"], base["LEVEL"], base["lt"], base["EVEN"], base["PAIRS"]
fresh = base["masses"]


def lasting(p0):
    def masses(bits, q):
        b0, g = 2.0**-26 / q, np.exp(lt(GRID))
        s = b0 + 2.0**-20 / q
        orders = [LEVEL / bits * x for x in (1, 1.05, 1.12, 1.25, 1.5, 2, 2.5, 3.2, 4, 5.5, 8, 12, 20, 40, 100)] + [math.inf]
        r = max(math.sqrt(2 * ((bits - LEVEL / a2) * math.log(2) + math.log(2 / b0)) / (1 - 1 / math.floor(a1)) / q) for a1, a2 in zip(orders, orders[1:]))
        eta = r / (1 - r)
        g0 = (p0 - s) / (1 + eta)
        least, most = np.ones_like(g), np.zeros_like(g)
        for a1, a2 in zip(orders, orders[1:]):  # each order a in [a1, a2] gives the whole order floor(a1) a moment of at most exp(floor(a1) Lambda / a)
            a0, per = math.floor(a1), (bits - LEVEL / a2) * math.log(2)
            budget = math.expm1((a0 * per - math.log(g0)) / q) + s / g0
            over = lambda m: g * np.exp(np.minimum(a0 * np.log(m), 700)) + np.expm1(a0 * np.log1p(-np.minimum(g * m, 1 - 1e-16)) + (1 - a0) * np.log1p(-g)) > budget
            for up in (False, True):
                lo, hi = (1 + 0 * g, np.minimum(1 / g, 1e4)) if up else (1e-300 + 0 * g, 1 + 0 * g)
                for _ in range(60):
                    m = (lo + hi) / 2
                    lo, hi = (np.where(over(m), lo, m), np.where(over(m), m, hi)) if up else (np.where(over(m), m, lo), np.where(over(m), hi, m))
                least, most = (least, np.maximum(most, g * hi)) if up else (np.minimum(least, g * lo), most)
        return least, most, eta, s / g0
    return masses


def attempts(cell, lq, kind, level, p0, kept):
    """Least attempts at this p0: on fresh shares, or on long-term shares, where s / g0 stands for s and for s / p0."""
    base["masses"], base["P0"] = (lasting(p0), 1.0) if kept else (fresh, p0)
    rows = [(b, EVEN * (1 + 0.0315 * (b - 0.6))) for b in (0.6, 1, 1.5, 2, 3)] if level else [(2, PAIRS)]
    ab = [base["factors"](2.0**lq, b, (136000, 30000) if level else (124000, 24500), pairs, kind) for b, pairs in rows]
    bound = float(base["certified"](*cell, cell[1], min(x[0] for x in ab), max(x[1] for x in ab)))
    return 1 / max(bound, p0)


R, above = {}, []
print("least attempts for one pass, fresh shares | long-term shares")
for level in (False, True):
    for lq in (40, 64):
        for kind in ("free", "split"):
            row = []
            for cell in ((7, 3), (13, 6), (17, 8), (25, 8)):
                a = attempts(cell, lq, kind, level, 2.0**-16, False)
                b = attempts(cell, lq, kind, level, 1 / (1.02 * a), True)
                R[level, lq, kind, cell] = a, b
                if b > a and down(b) != down(a):
                    above.append(attempts(cell, lq, kind, level, 1 / (1.02 * a), False) >= b)
                row.append("%d, %d: %s | %s" % (*cell, down(a), down(b)))
            print(("136,000 and 30,000, by the rule" if level else "reference, 2 bits") + f", 2^{lq}, {kind}: " + "; ".join(row), flush=True)
worst = min(b / a for a, b in R.values())
print(f"the largest fall is {100 * (1 - worst):.1f}%")
checks += [("long-term shares lower no cell by more than 1%", worst > 0.99, False),
           (f"{len(above)} cells lie above those on fresh shares, which reach them at the same p0", all(above), False),
           ("25 testers with 8 corrupt take 8 attempts or more, and 17 take 17,000 or more", all(v[1] >= (8 if k[3] == (25, 8) else 17000) for k, v in R.items() if k[3][1] == 8), True)]
for text, ok, control in checks:
    print("ok  " if ok else "FAIL", text)
sys.exit(0 if all(ok != (CONTROLS and control) for text, ok, control in checks) else 1)
