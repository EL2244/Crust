"""Numbers for proofs/lower-bounds/reject-term.md: local tests beside a joint term that no test reads, for proofs that keep the level.

Run:  python3 reject_term.py              prints the tables and checks
      python3 reject_term.py --controls   halves the term that the tables see, raises the budget of the certificates fourfold, shortens the shift
                                          of the squares and stops the search for the line after two passes; the checks on them must then fail
      python3 reject_term.py --search     finds the shares, pairs and losses again and rewrites _reject_term_points.json
Each count is Theorem 1 at the shares of the term, the hard pair, the widths of the key and the loss that serve a proof best.
A smooth model of the library of certificates (_reject_term.json) finds that point, and the theorem is then evaluated there
for all intervals of orders. Q counts passes. The line is the cap at which Q times the count is 2^44. For any T of N the
squared shift takes the factor of the shortest linear sharing (proofs/lower-bounds/level-sharings.md, Corollary 2).
"""
import json
import math
import sys
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

import mpmath as mp
import numpy as np
from scipy.optimize import brentq
from scipy.special import ndtr

from _reject_term import *

here = Path(__file__).resolve().parent
spec = spec_from_file_location("sharing", here.parent / "rime" / "_sharing.py")
sharing = module_from_spec(spec)
spec.loader.exec_module(sharing)
CONTROLS, SEARCH = "--controls" in sys.argv, "--search" in sys.argv
POINTS = {} if SEARCH else json.loads((here / "_reject_term_points.json").read_text())
WIDTHS = {"ref": (124000, 24500), "roomy": (136000, 30000), "wide": (136000, 37000)}
SETS = {"7": (7, 1.0), "9": (9, 1.0), "13": (13, 1.0), "17": (17, 1.0)}
SETS.update({"%d of %d" % k: (k[0], float(sharing.best(*k))) for k in ((7, 10), (14, 20), (13, 25), (17, 25))})
LOSSES, seen, R = (0.6, 0.8, 1, 1.5, 2, 2.5, 3), [], {}
LINE = []  # log2 of Q times the count, for each printed figure on the line


def check(name, holds, control=False):
    seen.append((bool(holds), control))
    print(("ok   " if holds else "FAIL ") + name, flush=True)


def case(name, lq, row, widths, bits=None, **more):
    t, m = SETS[name]
    if row == "level":
        return Case(t, lq, ("R", bits), widths, more.pop("pts", GATES), widen(bits), m, **more)
    return Case(t, lq, row, widths, more.pop("pts", HARD), 1.0, m, **more)


def locate(name, cap, row, widths, term, losses=LOSSES, **more):
    """The cap, the loss, the shares and the pair at which the model is least."""
    lq = 36.0 if cap == "line" else float(cap)
    for _ in range((3 if term else 7) if cap == "line" else 1):
        found = []
        for bits in losses if row == "level" else (None,):
            c = case(name, lq, row, widths, bits, **more)
            if term:
                theta, x2 = c.search()
                found.append((c.t * c.rough(theta, x2), bits, list(theta), x2))
            else:
                found.append((math.log(c.no_term()), bits, None, None))
        best = min(found, key=lambda y: y[0])
        if cap == "line":
            lq = round(44 - best[0] / LN2 if term else (lq + 2 * (44 - best[0] / LN2)) / 3, 2)
    return [lq, best[1], best[2] and [round(x, 3) for x in best[2]], best[3] and round(best[3], 4)]


def settle(cap, lq, attempts):
    """The cap on passes: lq, or the line of this count, from lq on."""
    if cap == "line":
        lq, ln = on_line(lambda x: math.log(attempts(x)), *((2, 37.0) if CONTROLS else (30, lq)))
        LINE.append(lq + ln / LN2)
    return lq


def count(name, cap, row, widths, term=True, **more):
    key = "|".join(str(x) for x in (name, cap, row, widths, term, sorted((k, v) for k, v in more.items() if k != "pts")))
    if key not in R:
        if key not in POINTS:
            POINTS[key] = locate(name, cap, row, widths, term, **more)
        lq, bits, theta, x2 = POINTS[key]

        @lru_cache(None)
        def at(lq):
            c = case(name, lq, row, widths, bits, **more)
            if not term:
                return c.no_term(), c
            k, c.seen = c.exact(theta, x2)
            return 1 / min(1.0, k**c.t + c.t * 2.0 ** (-19 - lq)), c
        lq = settle(cap, lq, lambda x: at(x)[0])
        R[key] = (at(lq)[0], theta or [0, 0], lq, bits, at(lq)[1], x2)
    return R[key]


show = lambda v: " ".join("%9.4g" % x for x in v)
both = lambda name, caps, row, w, **more: " | ".join("%7.4g; %7.4g" % (count(name, c, row, w, True, **more)[0], count(name, c, row, w, False, **more)[0]) for c in caps)
CAPS = (20, 22, 24, 30, "line", 44, 64)
print("Table 1: attempts for one pass at T = 17, reference widths, with a term; with none. Caps 2^k: %s" % (CAPS,))
for label, row, more in (("chi squared 4/Q, key-free", ("X", 4), dict(keys="free")), ("chi squared 4/Q, hints", ("X", 4), {}), ("8 bits lost, hints", ("R", 8), {}),
                         ("2 bits lost, key-free", ("R", 2), dict(keys="free")), ("2 bits lost, log-concave key", ("R", 2), dict(keys="concave")), ("2 bits lost, hints", ("R", 2), {})):
    print("  " + label.ljust(30) + both("17", CAPS, row, WIDTHS["ref"], **more), flush=True)
print("  term over a piece on each block, 2 bits, hints: " + " | ".join("%.1f, %.1f" % tuple(count("17", c, ("R", 2), WIDTHS["ref"])[1]) for c in CAPS))
free = lambda w, pts, k: max(min(np.log2(np.array(w, float) ** 2 / (TAU * (p * k) ** 2))) for p in line(pts, 40))
print("log2 of the cap up to which a wide term needs no test, on hard pairs and level: " + " | ".join("%s %.1f, %.1f" % (n, free(w, HARD, 1), free(w, GATES, widen(0))) for n, w in WIDTHS.items()))
CAPS = (24, 30, "line", 64)
print("Table 2: with a term; with none. Caps 2^k: %s" % (CAPS,))
for w, rows in (("ref", (("X", 4), ("R", 2), "level")), ("roomy", (("R", 2), "level")), ("wide", ("level",))):
    for row in rows:
        print(" widths %d and %d, %s" % (*WIDTHS[w], {("X", 4): "chi squared 4/Q", ("R", 2): "2 bits lost", "level": "level with a stock key"}[row]))
        for name in SETS if row != ("X", 4) else ("9", "13", "17", "13 of 25", "17 of 25"):
            print("  " + name.ljust(10) + both(name, CAPS, row, WIDTHS[w]), flush=True)
print(" at the line, level, roomy widths: log2 Q, bits lost, term on each block: " + " | ".join("%s: %.1f, %g, %.1f and %.1f" % (n, *count(n, "line", "level", WIDTHS["roomy"])[2:4], *count(n, "line", "level", WIDTHS["roomy"])[1]) for n in SETS))

# ---- bytes, and the best first width ----
QM, G2 = 8380417, 261888
h2 = lambda e: -e * math.log2(e) - (1 - e) * math.log2(1 - e)
opening = lambda t: 192 * (math.log2(QM / (2 * G2 + 2000)) - h2(55 / 1536) - 55 / 1536 + math.log2(t) / 2)
normal = lambda t, geo, share=1.0: 192 * math.log2(QM * math.sqrt(t / (2 * math.pi * math.e * share)) / geo)
GEO = {"ref": 24500, "roomy": 34527, "wide": 41000}
refused = lambda w: (1 - 2 * ndtr(-524091 / w)) ** -1280


def best_first(name, cap, w, term=True):
    """The least over first widths of the count times the verifier's refusals on z, level."""
    key = "first|%s|%s|%s|%s" % (name, cap, w, term)
    if key not in POINTS:
        def rough(s1):
            lq, bits, theta, x2 = locate(name, cap, "level", (s1, WIDTHS[w][1]), term, losses=(0.8, 1.5, 2))
            c = case(name, lq, "level", (s1, WIDTHS[w][1]), bits)
            return (c.t * c.rough(theta, x2) if term else math.log(c.no_term())) + math.log(refused(s1))
        POINTS[key] = min(range(124000, 149000, 6000), key=rough)
    return count(name, cap, "level", (POINTS[key], WIDTHS[w][1]), term), POINTS[key]


CAPS = (24, 30, "line", 64)
print("Table 3: level, at the best first width with the verifier's refusals on z charged and none on hints. Caps 2^k: %s" % (CAPS,))
print("  attempts (first width); kB of commitments on any public opening, on normal noise, on normal noise with the term's share, and at 1.92 kB")
B = {}
for w in ("ref", "roomy"):
    print(" second width %d" % WIDTHS[w][1])
    for name in ("13", "17", "13 of 25", "17 of 25"):
        t, out = SETS[name][0], []
        for cap in CAPS:
            r, s1 = best_first(name, cap, w)
            n = r[0] * refused(s1)
            B[name, w, cap] = (n, n * opening(t) / 1e3, n * normal(t, GEO[w]) / 1e3, n * normal(t, GEO[w], t / (t + r[1][1])) / 1e3, n * 1.92)
            out.append("%.4g (%d); %.3g, %.3g, %.3g, %.3g" % (n, s1 // 1000, *B[name, w, cap][1:]))
        print("  " + name.ljust(10) + " | ".join(out), flush=True)

# ---- screened keys ----
CAPS = (24, 30, "line", 64)
print("Filtered challenges and screened keys, with a term; with none. Caps 2^k: %s" % (CAPS,))
for w, row in (("ref", ("R", 2)), ("roomy", "level")):
    for keep in (1.0, 0.8, 0.25):
        for name in ("9", "17") if row == "level" else ("9", "13", "17"):
            print("  %s, %s, a share %.2f of keys, T = %s: " % (w, "level" if row == "level" else "2 bits", keep, name.rjust(2)) + both(name, CAPS, row, WIDTHS[w], keep=keep, filtered=True), flush=True)

# ---- unequal pieces ----
print("Unequal pieces, on the model: the envelope over the shares of both variances, over the count for equal pieces")
UNEVEN = []
for name, cap, row, w in (("17", 24, ("R", 2), "ref"), ("17", 30, ("R", 2), "ref"), ("17", 64, ("R", 2), "ref"), ("9", 30, "level", "roomy"), ("13 of 25", "line", "level", "roomy"), ("17 of 25", "line", "level", "roomy")):
    _, theta, lq, bits, c, x2 = count(name, cap, row, WIDTHS[w])
    g, lam, least = np.sort(np.append(np.geomspace(0.3, 3.5, 10), 1.0)), np.concatenate([[0], np.geomspace(2e-3, 1.5, 50)]), 9e9
    for k in (0.7, 1.0, 1.4):
        th = np.array(theta) * k
        f = np.array([[min(c.rough(th / np.array([a, b]), x, (c.t + th) / np.array([a, b])) for x in np.clip(x2 + np.array([-0.15, -0.05, 0, 0.05, 0.15, 0.3]), c.x2[0], c.x2[-1])) for b in g] for a in g])
        least = min(least, max((f + l1 * (g[:, None] - 1) + l2 * (g[None, :] - 1)).min() for l1 in lam for l2 in lam))
    UNEVEN.append(math.exp(c.t * (least - c.rough(theta, x2))))
    print("  %s, cap %s, %s: %.3f" % (name, cap, w, UNEVEN[-1]), flush=True)

# ---- the wrapped form: tests on the second block only, beside a public window on the first ----
HALF = 523776
LEAN = {"R": [(0.7, 20.3), (0.8, 16.2), (0.9, 13.3)] + HARD[:3], "level": [(0.7, 27.5), (0.8, 20.9), (1.0, 13.7), (1.2, 9.9), (1.475, 7.2), (1.70, 5.13), (2.65, 2.65)]}


@lru_cache(None)
def margin(deviation, log2_chance):
    """As in atlas/joint-term.py: the least margin at which a pass holds a wrong lift with at most this chance."""
    size = int(((12 * deviation**2 + 1) ** 0.5 - 1) / 2 + 1e-9)
    part = (deviation**2 - size * (size + 1) / 3) / (2 * (size + 1) / 3)
    one = np.full(2 * size + 3, part / (2 * size + 3))
    one[1:-1] += (1 - part) / (2 * size + 1)
    total = np.array([1.0])
    for _ in range(TAU):
        total = np.convolve(total, one)
    mass = total[len(total) // 2:]
    beyond = 2 * np.cumsum(np.cumsum(mass[::-1]))[::-1]  # the mean excess over b is beyond[b + 1]
    return next(b for b in range(20, len(mass) - 1) if 1280 * beyond[b + 1] / (2 * (HALF - b)) <= 2.0**log2_chance)


def leans(c, term=True):
    """ln of the deviation of s2, -ln of what one party keeps and the best share of the term, over all leans of the key.
    At the first point hints pay for the whole shift beside a very wide term."""
    wide = round(0.5 * math.log(D[1] / (2.0**c.lq * c.unit[1])) - 2e-4, 4)
    return [(wide, 0.0, 1e6)] * bool(term and c.x2[0] <= wide <= c.x2[-1]) \
        + [(x, *(min((c.rough([1, th], x), th) for th in np.geomspace(0.5, RHO[-1], 32)) if term else (c.plain(x), 0))) for x in np.linspace(c.x2[0], c.x2[-1], 41)]


def wrapped(name, cap, row, w, price, term=True):
    """Attempts, nonces and kB of the row that sends least at 1.5 kB an attempt and this price in kB for a nonce, and the deviation of s2."""
    key, pts = "wrap|%s|%s|%s|%s|%s|%s" % (name, cap, row, w, price, term), LEAN["level" if row == "level" else "R"]
    make = lambda lq, bits: case(name, lq, row, WIDTHS[w], bits, pts=pts, blocks=(1,))
    nonces = lambda c, lq, bits, x: (1 - margin(round(math.exp(np.interp(x, c.x2, c.x1)) * (widen(bits) if bits else 1), 1), round(-20 - lq)) / HALF) ** -1280
    if key not in POINTS:
        @lru_cache(None)
        def best(lq):
            return min((n * (1.5 * math.exp(c.t * f) + price), n * math.exp(c.t * f), bits, round(th, 3), round(x, 4))
                       for bits in (LOSSES if row == "level" else (None,)) for c in [make(lq, bits)] for x, f, th in leans(c, term) for n in [nonces(c, lq, bits, x)])
        lq = on_line(lambda x: math.log(best(x)[1]))[0] if cap == "line" else float(cap)
        POINTS[key] = [lq, *best(lq)[2:]]
    lq, bits, th, x = POINTS[key]

    @lru_cache(None)
    def at(lq):
        c = make(lq, bits)
        return c.exact([1, th], x)[0] ** -c.t if term else math.exp(c.t * c.plain(x)), nonces(c, lq, bits, x)
    local, n = at(settle(cap, lq, lambda x: at(x)[0] * at(x)[1]))
    return local * n, n, n * (1.5 * local + price), math.exp(x) * (widen(bits) if bits else 1)


CAPS, WR = (24, 30, "line", 64), {}
print("The wrapped form. Attempts, nonces, deviation of s2; kB at 1.5 kB an attempt and the named price of a nonce. Caps 2^k: %s" % (CAPS,))
for name, prices in (("13 of 25", (0, 46)), ("17 of 25", (0, 18, 350, 600)), ("17", (0, 350))):
    for row, w in ((("X", 4), "ref"), (("R", 2), "ref"), ("level", "ref"), ("level", "roomy")):
        for price in prices if row == "level" else (0,):
            for cap in CAPS:
                WR[name, row, w, price, cap] = wrapped(name, cap, row, w, price)
            print("  %s, %s, %s, nonce %d kB: " % (name, row, w, price) + " | ".join("%.4g, %.1f, %.2f; %.3g" % tuple(WR[name, row, w, price, c][i] for i in (0, 1, 3, 2)) for c in CAPS), flush=True)
    print("  %s, level, roomy, free nonces, no term: " % name + " | ".join("%.4g, %.1f" % wrapped(name, c, "level", "roomy", 0, False)[:2] for c in CAPS), flush=True)
if SEARCH:
    (here / "_reject_term_points.json").write_text(json.dumps(POINTS, separators=(",", ":")).replace('],"', '],\n"'))

# ---- how tight: tables on one score against the certificate, for shifts of one length ----
Table = __import__("_capped_noise").Table
print("Shifts of one length, 2 bits lost: shift, term, cap; -ln k / shift, -ln p / shift and bits lost of a table; the ratio of counts at T = 17, 13 or 9")
TIGHT = []
for head, words in json.loads((here / "_reject_term_tables.json").read_text()).items():
    nu, rho, lq = (float(x) for x in head.split(","))
    w = np.array([1.0 if set(y) == {"f"} else int(y, 16) / 16 ** len(y) for y in words.split()])
    tb, v = Table(w, nu), 1 / (1 + rho / (2 if CONTROLS else 1))
    bits = min(LEVEL / a + 2.0**lq * math.log1p(tb.psi(v, a)) / (a * LN2) for a in np.geomspace(100, 500, 25))
    k = max(x[0] for x in certify(nu, rho, ("R", 2), lq, 60))
    TIGHT.append((bits, math.exp({11: 17, 8: 13, 5: 9}[rho] * (-math.log(tb.p) + k))))
    print("  %.3f, %d, 2^%d: %.3f, %.3f, %.2f; %.3f" % (nu, rho, lq, -k / nu, -math.log(tb.p) / nu, bits, TIGHT[-1][1]), flush=True)


# ---- each headline certificate again, in extended precision on finer and wider grids ----
def again(z, v, a, eps, nu):
    mp.mp.dps = 40
    n, f = len(z) - FREE - 3, mp.factorial
    q = [mp.e ** mp.mpf(float(x)) for x in z[:n + 1]]
    p = [sum(q[x] * q[y] * mp.sqrt(f(x) * f(y) * f(j)) / (f(t - x) * f(t - y) * f(t - j)) for x in range(n + 1) for y in range(n + 1)
             for t in [(x + y + j) // 2] if (x + y + j) % 2 == 0 and t >= max(x, y, j)) for j in range(2 * n + 1)]
    p = [x / p[0] + (mp.mpf(float(z[n + j])) if 1 <= j <= FREE else 0) for j, x in enumerate(p)]
    ld = lambda x: np.longdouble(mp.nstr(x, 25))
    big, fine = (np.arange(-3000, 3000, dtype=np.longdouble) + 0.5) / 100, (np.arange(-2400, 2400, dtype=np.longdouble) + 0.5) / 100
    def series(c, x):
        h0, h1, out = np.ones_like(x), x, c[0] + c[1] * x
        for j in range(1, len(c) - 1):
            h0, h1 = h1, (x * h1 - np.sqrt(np.longdouble(j)) * h0) / np.sqrt(np.longdouble(j + 1))
            out = out + c[j + 1] * h1
        return out
    t, b = np.exp(np.longdouble(z[-2])), np.longdouble(1) / (a - 1)
    psi = series([np.longdouble(0)] + [ld(x * mp.mpf(v) ** (-mp.mpf(j) / 2)) for j, x in enumerate(p) if j], big)
    weight = np.exp(-big * big / 2) / 100 / np.longdouble(ROOT)
    x = np.expm1(np.log1p(np.longdouble(eps)) + np.log1p(weight @ excess(t * psi, b)[0]) / (1 + b)) / t
    over, sd = t * psi > 1, np.sqrt(np.longdouble(1 - v))
    clip = np.concatenate([np.exp(-((big[over][None, :] - np.sqrt(np.longdouble(v)) * u[:, None]) / sd) ** 2 / 2) @ (psi[over] - 1 / t) for u in np.array_split(fine[::2], 12)]) / 100 / sd / np.longdouble(ROOT)
    om = 1 - np.exp(np.longdouble(z[-1])) * (1 - x - series([ld(y) for y in p], fine[::2]) + clip)
    return float(np.log(np.maximum(om, 0) @ np.exp(-(fine[::2] + nu) ** 2 / 2) / 50 / np.longdouble(ROOT)))


print("T times the change of ln k in extended precision, and the least count at four points near the one that the model finds, over the printed count")
HEAD, rng = [], np.random.default_rng(3)
for name, cap, row, w in (("17", 24, ("R", 2), "ref"), ("17", 64, ("R", 2), "ref"), ("9", 30, "level", "roomy"), ("13 of 25", "line", "level", "roomy"), ("17 of 25", "line", "level", "roomy"), ("17 of 25", 24, "level", "wide")):
    n, theta, lq, bits, c, x2 = count(name, cap, row, WIDTHS[w])
    z, v, a, eps, nu, e = c.seen
    moved = c.t * (again(z, v, a, eps * (4 if CONTROLS else 1), nu) - value(z, nu, v, a, eps)[0])
    near = min(c.exact(np.array(theta) * np.exp(rng.uniform(-0.35, 0.35, 2)), float(np.clip(x2 + rng.uniform(-0.04, 0.04), c.x2[0], c.x2[-1])))[0] ** -c.t for _ in range(0 if CONTROLS else 4)) / n if not CONTROLS else 1
    HEAD.append((moved, near))
    print("  %s, cap %s, %s: %.4f; %.3f" % (name, cap, w, moved, near), flush=True)

g = lambda name, cap, row, w, term=True, **more: count(name, cap, row, WIDTHS[w], term, **more)[0]
short = 0.9 if CONTROLS else 1.0
old = [math.exp(min(t * square(0.0203 * short * math.sqrt(t + r), 1 / (1 + r), -62, 22)[0] for r in rs)) for t, rs in ((9, (5, 6, 7)), (13, (7, 8, 9)), (17, (9, 10, 11)))]
print("the dual for squares at 2^-62 and b0 = 0.0203, at the best share: %.1f, %.0f and %.0f" % tuple(old))
check("it lies within a tenth above the 18, 113 and 830 of Theorem 4 on dealt noise, which covers the shares by intervals", all(1 <= a / b < 1.1 for a, b in zip(old, (18, 113, 830))), True)
check("our rows at 4/Q, which pay for uneven lengths, lie within a tenth of these: %.1f, %.0f, %.0f" % tuple(g(n, 64, ("X", 4), "ref") for n in ("9", "13", "17")),
      all(abs(g(n, 64, ("X", 4), "ref") / b - 1) < 0.1 for n, b in (("9", 18), ("13", 113), ("17", 830))))
check("with no term the counts lie 0 to 8% above the 55, 450, 1,500, 13,000 and 149,000 of the file on caps",
      all(1 <= g("17", c, ("R", 2), "ref", False) / b < 1.08 for c, b in ((20, 55), (24, 450), (30, 1500), (44, 13000), (64, 149000))))
check("and under its cuts of 69, 530, 1,800, 15,900 and 193,000", all(g("17", c, ("R", 2), "ref", False) < b for c, b in ((20, 69), (24, 530), (30, 1800), (44, 15900), (64, 193000))))
check("at the line the rows at 4/Q return the estimates' 100 and 440 within a tenth", all(abs(g(n, "line", ("X", 4), "ref") / b - 1) < 0.1 for n, b in (("13 of 25", 102), ("17 of 25", 440))))
check("each table loses at most 2 bits and lies above the certificate, by a factor under 1.25", all(b <= 2 and 1 <= r < 1.25 for b, r in TIGHT), True)
check("extended precision moves no count by 1%", all(abs(m) < 0.01 for m, _ in HEAD), True)
check("no point near the model's lowers a count by 4%", all(n > 0.96 for _, n in HEAD))
check("unequal pieces lower none of six counts by 5%", min(UNEVEN) > 0.95)
former = [min(math.exp(c.t * c.rough([1, c.t * k], x)) * (1 - margin(round(math.exp(np.interp(x, c.x2, c.x1)), 1), round(-64 - lq)) / HALF) ** -1280 for k in (2 / 3, 1) for x in np.log([1, 1.1, 1.2]))
          for n, lq in (("13 of 25", 37.8), ("17 of 25", 36.6)) for c in [case(n, lq, ("X", 4), WIDTHS["ref"], pts=LEAN["R"], blocks=(1,))]]
check("on the premises of the estimates the wrapped form returns their 74 and 175 at the line within a tenth: %.0f and %.0f" % tuple(former), all(abs(x / y - 1) < 0.1 for x, y in zip(former, (74, 175))))
check("the margins return 817 for a deviation of 11.2 at 2^-128", margin(11.2, -128) == 817)
check("on the line Q times the count is 2^44 within 0.05 bit for each of %d figures" % len(LINE), all(abs(x - 44) < 0.05 for x in LINE), True)
good = sum(a for a, c in seen if c or not CONTROLS)
total = sum(1 for a, c in seen if c or not CONTROLS)
print("\n%d of %d checks hold" % (good, total))
sys.exit(0 if good == (0 if CONTROLS else total) else 1)
