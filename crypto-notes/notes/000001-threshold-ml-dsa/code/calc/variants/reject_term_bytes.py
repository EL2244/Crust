"""Bytes for proofs/lower-bounds/reject-term.md: openings in one or two stages beside a term of one width on all places of w but the 256 of a centred row.

Run:  python3 reject_term_bytes.py              prints the table and checks
      python3 reject_term_bytes.py --controls   lowers the exponent of the tests on one score by a fifth, takes a variant model of a centred row
                                                and stops the search for the line after two passes; the three checks must then fail
      python3 reject_term_bytes.py --search     finds widths, shares, pairs and losses again and rewrites _reject_term_widths.json
All rows are level with a stock key. Each cell is the count times the bytes of Proposition 2 (a) of reject-capped.md for the noise of
the pieces, times the verifier's refusals on z and on hints, at the widths that send least on a smooth model. The rates of hints are
the model of _rime_capped.py, and a centred row is fitted to its measured gain in one stage (_centred.py). The term's own bytes and the response are left out.
On the line each figure takes the cap on passes at which Q times its own count is 2^44.
"""
import json
import math
import sys
from functools import lru_cache, partial
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

import numpy as np
from scipy.optimize import brentq
from scipy.special import ndtr

import _centred as CE
from _capped_joint_glaze import p_hint
from _reject_term import *
from _rime_capped import G2, S0, hints, pz

here = Path(__file__).resolve().parent
spec = spec_from_file_location("sharing", here.parent / "rime" / "_sharing.py")
sharing = module_from_spec(spec)
spec.loader.exec_module(sharing)
CONTROLS, SEARCH = "--controls" in sys.argv, "--search" in sys.argv
POINTS = {} if SEARCH else json.loads((here / "_reject_term_widths.json").read_text())
STORED = len(POINTS)
WIDTHS = {"ref": (124000, 24500), "roomy": (136000, 30000), "wide": (136000, 37000)}
SETS = {"7": (7, 1.0), "9": (9, 1.0), "13": (13, 1.0), "17": (17, 1.0)}
SETS.update({"%d of %d" % k: (k[0], float(sharing.best(*k))) for k in ((7, 10), (14, 20), (13, 25), (17, 25))})
LOSSES, seen, R = (1, 1.5, 2, 2.5, 3), [], {}
LINE = []  # log2 of Q times the count, for each printed figure on the line


def check(name, holds, control=False):
    seen.append((bool(holds), control))
    print(("ok   " if holds else "FAIL ") + name, flush=True)



# ---- openings in stages, and the bytes that send least. The term has one width on w, but on a centred row it takes the share that it has on z ----
ROW, OFFSETS = 65000, [65536, 4096]  # the offsets of a plain row and of a centred row
fits = lambda sa, sb, nb, cen, row=ROW: hints(CE.WIDER * sa, CE.WIDER * sb, nb / 1280, math.log(OFFSETS[1]), 1280, CE.spent(row)) if cen else hints(sa, sb, nb / 1536, math.log(OFFSETS[0]))
accepts = lambda s1, sa, sb, nb, cen: fits(sa, sb, nb, cen) * (float(CE.box(s1)) if cen else pz(s1) ** 1280)


def staged(name, lq, bits, s1, sa, sb, nb, cen):
    blocks = [(1280, s1), (1536 - nb - 256 * cen, sa)] + [(nb, sb)] * (nb > 0) + [(256, ROW)] * cen
    return Staged(SETS[name][0], lq, bits, blocks, SETS[name][1], own=[len(blocks) - 1] if cen else ())


def gains(row):
    """The width of five rows beside a centred row over that of a plain row at an equal pass of the hints: in the model, over the same as measured."""
    older = lambda h: hints(1.04 * h, 1.04 * h, 0, math.log(4096), 1335, round(402 * ndtr(-G2 / math.sqrt(30000**2 + row**2 + S0**2)), 2))
    at = lambda f, p: brentq(lambda h: f(round(h)) - p, 12000, 45000, xtol=5)
    model = older if CONTROLS else lambda h: fits(h, h, 0, 1, row)
    return [at(model, p) / at(lambda h: hints(h, h, 0, math.log(4096)), p) / (at(lambda h: float(CE.hints(h, row)), p) / at(p_hint, p)) for p in (0.9, 0.8, 0.7, 0.6)]


def smooth(c, theta, x2, kind):
    """ln of the model's count of this kind."""
    if kind == "one":
        return c.t * c.rough(theta, x2)
    low, up = spread(c, theta, x2)[3:]
    up = up * (0.8 if CONTROLS else 1)
    return c.t * float((up if kind == "table" else (low + up) / 2).min())


def at(cap, lq, ln_count):
    """The cap on passes, which is lq or the line of this count, and ln of the count there."""
    if cap != "line":
        return lq, ln_count(lq)
    lq, ln = on_line(ln_count, 2 if CONTROLS else 30)
    LINE.append(lq + ln / LN2)
    return lq, ln


def cheapest(name, cap, cen, kind, stages):
    """Widths, shares, pair, loss and cap on passes at which the model of this kind sends least."""
    key = "least|%s|%s|%s|%s|%s" % (name, cap, cen, kind, stages)
    if key not in POINTS:
        found = []
        for nb in (168, 240) if stages else (0,):
            def price(y, full=False):
                s1, sa = 1000 * round(np.clip(y[0], 110, 150)), 500 * round(np.clip(y[1], 40, 120))
                sb = 500 * round(np.clip(y[2], 20, sa / 500 - 4)) if nb else sa
                theta, bits = np.exp(np.clip(y[3:5], -0.38, 9)), float(np.clip(y[6], 0.6, 3))
                ok, c = max(accepts(s1, sa, sb, nb, cen), 1e-3), staged(name, 44, bits, s1, sa, sb, nb, cen)
                x2, full_theta = float(np.clip(y[5], c.x2[0], c.x2[-1])), [theta[0], theta[1], theta[0]]
                count = lambda lq: smooth(staged(name, lq, bits, s1, sa, sb, nb, cen), full_theta, x2, kind)
                lq, ln = on_line(count) if cap == "line" else (cap - math.log2(ok), count(round(cap - math.log2(ok), 1)))
                kb = ln + math.log(c.bytes(full_theta) / ok) + 20 * max(0.25 - ok, 0)
                return [round(lq, 2), round(bits, 2), s1, sa, sb, nb, [round(float(x), 2) for x in full_theta], round(x2, 4)] if full else kb
            for a, b in ((2.4, 2.6 + 0.3 * (nb > 0)), (3.6, 3.2)) if cap == "line" or cap > 26 else ((2.6, 2.9), (4.0, 3.4), (6.0, 4.0)):
                y = np.array([130, (78 if nb else 48) + 4 * cen, 38 + 2 * cen, a, b, 0.5, 2.0])
                for size in (1.0, 0.4):
                    y = minimize(price, y, method="Nelder-Mead", options=dict(maxfev=200, xatol=0.03, fatol=2e-4, initial_simplex=y + size * np.vstack([np.zeros(7), np.diag([6, 6, 4, 0.6, 0.6, 0.06, 0.5])]))).x
                found.append((price(y), price(y, True)))
        POINTS[key] = min(found, key=lambda r: r[0])[1]
    return POINTS[key]


def least(name, cap, cen, kind):
    """kB, attempts for a pass, bytes of an attempt, the verifier's rate and the point, for the better of one and two stages; and the model's kB on one stage."""
    rows = []
    for stages in (0, 1):
        lq, bits, s1, sa, sb, nb, theta, x2 = cheapest(name, cap, cen, kind, stages)
        make, ok = partial(staged, name, bits=bits, s1=s1, sa=sa, sb=sb, nb=nb, cen=cen), accepts(s1, sa, sb, nb, cen)
        lq, ln = at(cap, lq, lambda lq: smooth(make(lq), theta, x2, kind))
        rows.append((math.exp(ln) * make(lq).bytes(theta) / ok / 1e3, ln, lq, make, ok, theta, x2, (s1, sa, sb, nb)))
    kb, ln, lq, make, ok, theta, x2, shape = min(rows, key=lambda r: r[0])

    @lru_cache(None)
    def two(lq):
        c = make(lq)
        th, net, less, low, up = spread(c, theta, x2)
        f, pair = min(((max(low[i], m[0]), m[1:]) for i in np.argsort(low + up * (0.8 if CONTROLS else 1))[:2] for m in [merged(less[:, i], th, best_ld(c.kind, lq))]), key=lambda y: y[0])
        return c.t * max(f - 2 * max(o[2] for o in orders(c.kind, lq)), 0), pair
    if kind != "table":
        lq, ln = at(cap, lq, (lambda lq: -SETS[name][0] * math.log(make(lq).exact(theta, x2))) if kind == "one" else lambda lq: two(lq)[0])
    c = make(lq)
    return math.exp(ln) * c.bytes(theta) / ok / 1e3, math.exp(ln), c.bytes(theta), ok, shape, c.shares(theta), c.kind[1], rows[0][0], c, two


CAPS, LEAST = (24, 26, 28, 30, "line", 64), {}
print("Table 3: level, least kB of commitments per signature with the verifier's refusals, on Proposition 2 (a). Caps on signatures 2^k: %s" % (CAPS,))
print("  one: the theorem with one score; two: certificates in two scores, in chi squared (estimate); table: a test on one score, shifts of one length (model)")
for cen in (0, 1):
    for name in ("13", "17", "14 of 20", "13 of 25", "17 of 25"):
        for kind in ("one", "two", "table"):
            for cap in CAPS:
                LEAST[name, cap, cen, kind] = least(name, cap, cen, kind)
            print("  %s, %s, %s: " % (name, "centred" if cen else "plain", kind) + " | ".join("%.3g (bare %.3g; %.3g attempts of %d B, %.2f terms)" % (r[0], r[0] * r[3], r[1], r[2], 1 / r[3]) for c in CAPS for r in [LEAST[name, c, cen, kind]]), flush=True)
        print("    points of two: " + " | ".join("%s, theta %s, %.1f bits; one stage and one score %.3g kB" % (r[4], " ".join("%.3g" % x for x in r[5]), r[6], LEAST[name, c, cen, "one"][7]) for c in CAPS for r in [LEAST[name, c, cen, "two"]]), flush=True)
print("The certificate in two scores at the worst interval of orders, with no further search: attempts beside those of the row two")
BOTH = []
for key in (("17 of 25", "line", 0), ("17 of 25", "line", 1), ("13 of 25", "line", 0), ("17 of 25", 30, 0)):
    r = LEAST[key + ("two",)]
    BOTH.append((math.exp(at(key[1], r[8].lq, lambda lq: r[8].t * two_scores(*r[9](lq)[1], r[8].kind, lq))[1]), r[1], LEAST[key + ("one",)][1]))
    print("  %s, cap %s, %s: %.4g for %.4g, or %.3g kB" % (key[0], key[1], "centred" if key[2] else "plain", BOTH[-1][0], r[1], BOTH[-1][0] * r[2] / r[3] / 1e3), flush=True)
print("Fixed profiles, level at 1.5 bits, first width 136,000, no refusals; one score; two scores; a table on one score; bytes of an attempt")
for name, lq in (("13 of 25", 36.5), ("17 of 25", 34), ("17 of 25", 24), ("17", 37)):
    out = []
    for blocks in ([(1280, 136000), (1536, 24500)], [(1280, 136000), (1306, 40000), (230, 15000)], [(1280, 136000), (876, 60000), (484, 28000), (176, 16000)]):
        c, grid = Staged(SETS[name][0], lq, 1.5, blocks, SETS[name][1]), [(a, b, x) for a in (8, 12, 20, 40, 100) for b in (8, 12, 20, 35, 70) for x in np.log([1.55, 1.62, 1.7])]
        a, b, x = min(grid, key=lambda y: c.rough(y[:2], y[2]))
        one = c.exact([a, b], x) ** -c.t
        a, b, x = min(grid, key=lambda y: sum(spread(c, y[:2], y[2])[3:]).min())
        th, net, less, low, up = spread(c, [a, b], x)
        i = int(np.argmin(low + up))
        out.append("%.4g; %.4g; %.4g; %d" % (one, math.exp(c.t * max(low[i], merged(less[:, i], th, best_ld(c.kind, lq))[0])), math.exp(c.t * min(spread(c, y[:2], y[2])[4].min() for y in grid)), c.bytes([a, b])))
    print("  %s, 2^%g, one level of 24,500 | 40,000 and 15,000 | 60,000, 28,000 and 16,000: " % (name, lq) + " | ".join(out), flush=True)
if len(POINTS) > STORED:
    (here / "_reject_term_widths.json").write_text(json.dumps(POINTS, separators=(",", ":")).replace('],"', '],\n"'))
check("in each cell of Table 3 one score lies under two scores or within 5%, and two scores under the table", all(LEAST[k[:3] + ("one",)][0] < 1.05 * v[0] and v[0] < 1.02 * LEAST[k[:3] + ("table",)][0] for k, v in LEAST.items() if k[3] == "two"), True)
x = gains(50000) + gains(ROW)
check("the model of a centred row returns the measured gain in width within 1.5%%: %+.1f%% to %+.1f%%" % (100 * min(x) - 100, 100 * max(x) - 100), max(abs(y - 1) for y in x) < 0.015, True)
check("at the line two scores keep over four fifths of their count at all orders", all(a > 0.8 * b for a, b, _ in BOTH[:3]))
check("on one level of 24,500 the class for several widths returns the class for two blocks within 4%",
      abs(17 * math.log(Staged(17, 34, 1.5, [(1280, 136000), (1536, 24500)], 1.0).exact([11, 11], 0.45) / Case(17, 34, ("R", 1.5), (136000, 24500), GATES, widen(1.5)).exact([11, 11], 0.45)[0])) < 0.04)
check("on the line Q times the count is 2^44 within 0.05 bit for each of %d figures" % len(LINE), all(abs(x - 44) < 0.05 for x in LINE), True)
good = sum(a for a, c in seen if c or not CONTROLS)
total = sum(1 for a, c in seen if c or not CONTROLS)
print("\n%d of %d checks hold" % (good, total))
sys.exit(0 if good == (0 if CONTROLS else total) else 1)
