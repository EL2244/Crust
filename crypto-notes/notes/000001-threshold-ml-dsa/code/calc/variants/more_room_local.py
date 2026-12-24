"""Local rejection under small changes of ML-DSA-65's verifier: attempts, bytes and bounds (ideas/walls/more-room.md).

Run: python3 more_room_local.py              prints the tables and checks the model against printed rows
     python3 more_room_local.py --controls   spoils one input of each check, which must then fail

Each design is priced by its own functions: Rime's key check, Renyi cost and session (rime/_fit.py, _renyi.py), the session
and the leak of the all-live signer (all-live/sessions.py, tables.py), and the bounds of bounds/reject-widths.py. At the
stock format a design steers, as measured in rime/_curves.json. The other formats do not steer, but for a key that drops 10
bits under 55 hints. Nonce widths and cells of commitments are chosen again for the fewest bytes sent, on the grid of widths(). A
Gaussian key keeps the core-SVP price and the share of load on each part that it has built, so its key check keeps its
shape. Rounds count from the message on, and spare commitments wait for the repeats of failed sessions. Slow inputs lie in _more_room_local.json (python3 _more_room_local_data.py).
"""
import json
import os
import sys
from functools import cache
from math import ceil, comb, exp, log, log2, sqrt
from types import SimpleNamespace

import numpy as np
from scipy.special import ndtr
from scipy.stats import binom

from _all_live import SENT
from _more_room_local_data import HERE, OUT, PS, RATIOS, module, renyi, tag
from _ramp_rows import SENT as ON_RAMP
from _room import F0, F1, F2, F2A, F3, F3A, F4, F5, F87, Q

CONTROLS = "--controls" in sys.argv
DATA = json.load(open(OUT))
FORMATS = [F0, F1, F2A, F2, F3A, F3, F4, F5]
SHORT = ["stock", "bitmap", "2 bits", "3 bits", "d=10, 55", "d=10, 3 bits", "second z", "wide z"]
failed, count = [], 0


def check(name, got, want, within):
    global count
    count += 1
    holds = abs(got - want) <= within * want
    print(("ok   " if holds else "FAIL ") + f"{name}: {got:.4g} against {want:g}")
    if not holds:
        failed.append(name)


def source(family, name, stop, **names):
    """The definitions of a script up to the line that starts its run."""
    text = open(os.path.join(HERE, "..", family, name)).read()
    space = dict(__name__="part", __file__=os.path.join(HERE, "..", family, name), **names)
    argv, sys.argv = sys.argv, [name]
    exec(text[:text.index(stop)], space)
    sys.argv = argv
    return space


# The chance that a sum which all signers accept fits the format.

def logit_fit(points):
    h, p, e = map(np.array, zip(*[x for x in points if 0.02 < x[1] < 0.995]))
    f = np.polynomial.Polynomial.fit(h, np.log(p / (1 - p)), min(4, len(h) - 2), w=p * (1 - p) / e)
    return lambda x: 1 / (1 + exp(-f(min(max(x, h.min() - 1500), h.max())))) if x <= h.max() else 0.0


curves = json.load(open(os.path.join(HERE, "..", "rime", "_curves.json")))
STEERED = {F0.name: logit_fit([x[1:] for x in curves if x[0] == 65]), F87.name: logit_fit([x[1:] for x in curves if x[0] == 87]),
           F3A.name: logit_fit([x[1:] for x in DATA["steer"] if x[0] == 10])}


def cells(f):
    """Counts of cells for a commitment, with the bytes that they take. A residue modulo 3 takes 1.6 bits."""
    if f.omega:
        return [(2 ** b, f.n2 * b // 8) for b in (9, 10, 11)]
    if f.m == 48:
        return [(48 * 2 ** j, ceil(f.n2 * (5.6 + j) / 8)) for j in range(4)]
    return [(2 ** b, f.n2 * b // 8) for b in range(5, 11) if f.whole or 2 ** b >= f.m]


@cache
def public(name, t, count):
    """Masses of the roundings of t commitments plus the step to the nearest centre, on a grid, and what is left as a variance."""
    f, h, width = BY[name], 1024, Q / count
    box = lambda w: np.ones(max(1, round(w / h))) / max(1, round(w / h))
    pmf, rest = np.ones(1), 0.0
    if t <= 5:
        for _ in range(t):
            pmf = np.convolve(pmf, box(width))
    else:
        rest = t * width ** 2 / 12
    if not f.whole and count > f.m:  # the opened sum lies on count / m places of a cell, placed evenly about its centre
        r, step = count // f.m, np.zeros(2 * round(f.alpha / 2 / h) + 1)
        for j in range(r):
            step[round(((j + 0.5) / r - 0.5) * f.alpha / h) + len(step) // 2] += 1 / r
        pmf = np.convolve(pmf, step)
    return h * (np.arange(len(pmf)) - (len(pmf) - 1) / 2), pmf, rest


def fits(f, first, second, t, count, flips=0.03):
    """first and second are the deviations of the summed nonces; flips counts roundings to the far side for a second challenge."""
    if f.omega:
        return f.short(first) * STEERED[f.name](sqrt(second ** 2 + t * (Q / count) ** 2 / 12))
    x, pmf, rest = public(f.name, t, count)
    g = sqrt(second ** 2 + f.low_var + rest)
    lost = lambda shift: float(pmf @ (ndtr((x + shift - f.bu) / g) + ndtr((-x - shift - f.bu) / g)))
    far = 0 if f.whole else f.alpha * (1 if count == f.m else 0.5)
    return f.short(first) * (1 - lost(0)) ** f.n2 * (1 - flips * lost(far))


BY = {f.name: f for f in FORMATS + [F87]}
points = np.log(np.array(DATA["curve"]["points"]))
height = lambda r2: exp(np.interp(log(r2), points[:, 0], points[:, 1]))
order = sorted(RATIOS)
smoothing = lambda r: exp(np.interp(log(r), np.log(order), np.log([DATA["widths"][tag(x)] for x in order])))


def along(slant, scale):
    """The key with rho1 / rho2 = slant on the curve of equal price, scaled."""
    lo, hi = 1.2, 4.0
    for _ in range(40):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if height(mid) / mid > slant else (lo, mid)
    return scale * height(lo), scale * lo


def scale_of(r1, r2):
    return r2 / along(r1 / r2, 1)[1]


def moved(key, ratio):
    """The factor on the weighed energy over the first variance, when a key for ratio 32 is refitted to this ratio."""
    r1, r2 = key
    a, b = along(r1 / r2 * sqrt(ratio / 32), scale_of(r1, r2))
    return (1280 * a * a + ratio * 1536 * b * b) / (1280 * r1 * r1 + 32 * 1536 * r2 * r2), (a, b)


def widths(f, ratios, step=0.025):
    """Pairs of deviations of the summed nonces to try. Small Rime rows end at the least first width, where narrower nonces would send less."""
    top = f.bz / 3.3
    for r in ratios:
        first = f.bz / 4.9
        while first < top:
            yield r, first, first / sqrt(r)
            first *= 1 + step


def ratios_for(f):
    if f is F0:
        return [32]
    centre = {F1.name: 2.7, F2A.name: 1.5, F2.name: 1.2, F3A.name: 22, F3.name: 0.75, F4.name: 1.15, F5.name: 1.3, F87.name: 32}[f.name]
    return sorted({max(2 / 3, min(32, centre * x)) for x in (0.9, 1, 1.11)} | {r for r in RATIOS if 0.72 * centre < r < 1.15 * centre})


def outer(ratio):
    """The nearest measured ratio that loads the two parts less evenly, and the factor on the mean energy of a stock piece."""
    r = min(x for x in order if x >= ratio) if ratio >= 1 else max(x for x in order if x <= ratio)
    return tag(r), (1280 + 1536 * ratio) / (1280 + 1536 * r)


def lifted(key, ratio, width=6.0):
    """The factor on the bound of the matched key check for a key of this width in both parts."""
    raw = lambda a, b: 49 * 256 * (5 * a + 6 * b) + 2 * sqrt(1250 * 127 * 256 * (5 * a * a + 6 * b * b))
    return raw(width ** 2, ratio * width ** 2) / raw(key[0] ** 2, 32 * key[1] ** 2)


# Rime's own test.

def attempts(form, p, t):
    k = round(2 / p) if form == "flags" else ceil(8 * log(2) / -np.log1p(-p))
    return max(k, t + 1)  # the proof asks K > T


def price(form, t, ln_m, k, c, commit, z=3680, ask=4):
    """Bytes sent for one signature, as rime/_fit.py counts them, and rounds after the message if spare commitments wait for the repeats."""
    every = exp(-t * ln_m)
    fixed = 128 + commit * k + 48 + ceil(k / 8)
    if form == "masked":
        s = 1 / (1 - (1 - c * every) ** k)
        return s * (fixed + z * k * exp(-ln_m)), 2 * s
    j = np.arange(min(k, 60) + 1)
    pmf, asked = binom.pmf(j, k, every), np.minimum(j, ask)
    s = 1 / (1 - float(pmf @ (1 - c) ** asked))
    return s * (fixed + z * float(pmf @ asked)), s * (3 - pmf[0])


LAST = {}


def least_m(form, t, b0, o, nu, v, ratio, c, budget=1640):
    row, width = SimpleNamespace(ps=PS, ratio=ratio, v=v, b0=b0, o=o, nu=nu, signers=t), smoothing(ratio)

    def keeps(ln_m):
        row.ln_m, row.k = ln_m, attempts(form, c * exp(-t * ln_m), t)
        try:
            return renyi.cost(row, cells=640, width=width)["lam"] <= budget
        except OverflowError:
            return False
    guess = LAST.get((form, t, nu, o))
    if guess and keeps(1.01 * guess * b0) and not keeps(0.99 * guess * b0):
        lo, hi, steps = 0.99 * guess * b0, 1.01 * guess * b0, 5
    else:
        lo, hi, steps = 4 * b0, 16 * b0, 14
    for _ in range(steps):
        lo, hi = (lo, (lo + hi) / 2) if keeps((lo + hi) / 2) else ((lo + hi) / 2, hi)
    LAST[form, t, nu, o] = hi / b0
    keeps(hi)
    return row


def rime(f, form, t, shape, fixed=None, ask=4):
    """shape(ratio) lists (energy, tilt, bound): tau times the weighed energy that the key check is scaled to."""
    found = []
    for ratio, first, second in widths(f, ratios_for(f)):
        options = [(n, b, fits(f, first, second, t, n) - 0.005) for n, b in (fixed or cells(f))]
        if max(o[2] for o in options) < 0.3:
            continue
        v = second * second / t
        rows = [least_m(form, t, sqrt(e * t) / first, o, nu, v, ratio, max(x[2] for x in options)) for e, nu, o in shape(ratio)]
        row = min(rows, key=lambda r: r.ln_m)
        found += [(price(form, t, row.ln_m, attempts(form, c * exp(-t * row.ln_m), t), c, b, ask=ask)[0], n, b, c, first, second, row)
                  for n, b, c in options if c > 0.2]
    best = None
    for _, n, b, c, first, second, r in sorted(found, key=lambda x: x[0])[:4]:
        r = least_m(form, t, r.b0, r.o, r.nu, r.v, r.ratio, c)  # again, at the chosen cells
        sent, rounds = price(form, t, r.ln_m, r.k, c, b, ask=ask)
        if best is None or sent < best["sent"]:
            tries = exp(t * r.ln_m) / c
            best = dict(sent=sent, rounds=rounds, tries=tries, k=r.k, c=c, m=exp(r.ln_m), first=first, second=second, ratio=r.ratio, cells=n,
                        lam=renyi.cost(r, width=smoothing(r.ratio))["lam"], small=price(form, t, r.ln_m, max(t + 1, round(tries)), c, b))
    return best


def stock(t, n):
    d2 = {(2, 3): 4, (3, 5): 36}.get((t, n), 1)
    return lambda ratio: [(nom / d2 * outer(ratio)[1], nu, o) for nom, nu, o in DATA["keys"]["%d %d %s" % (t, n, outer(ratio)[0])] if o < 99][-2:]


HARD = (7.2, 1.475)
ROW_7_10 = dict(nom=2350000000 / 144, tilt=30, bound=36937000000 / 2 ** 30)  # suite 7 at 7 of 10, whose rest has m = 1.94


def gaussian(row, scale=1.0):
    return lambda ratio: [(row["nom"] * scale * moved(HARD, ratio)[0], row["tilt"], row["bound"])]


# Matched tests under masks.

SLOPE = {3: 6.625, 4: 6.0, 5: 5.625, 7: 5.1875, 9: 4.9375}  # certified with no reserve on the ramp; three honest parties: the all-live row


def session(parties, p, fit, k, commit, z=3680):
    """Attempts, bytes sent, and rounds after the message if spare commitments wait for the repeats, as all-live/sessions.py counts them."""
    f = p ** parties
    none, one = (1 - f) ** k, k * f * (1 - f) ** (k - 1)
    two = 1 - none - one
    signs = one * fit + two * (1 - (1 - fit) ** 2)
    return 1 / (f * fit), (64 + commit * k + 48 + (k + 7) // 8 + z * (one + 2 * two)) / signs, (3 - none) / signs


def matched(f, parties, slope, energy, reserve=None, z=3680):
    """energy(ratio) is the bound of the key check; slope(B) is the slope of the table."""
    best = None
    for ratio, first, second in widths(f, ratios_for(f), 0.015):
        v = second * second / parties - 2 * (reserve or smoothing(ratio)) ** 2
        if v <= 0:
            continue
        b = sqrt(energy(ratio) / (ratio * v))
        p = exp(-slope(b) * b - b * b / 2)
        for n, commit in cells(f):
            c = fits(f, first, second, parties, n, 0.5) * (0.965 if f.omega else 1)  # the narrower filter leaves steering fewer picks
            if c > 0.2:
                k = max(1, round(1 / (c * p ** parties)))
                tries, sent, rounds = session(parties, p, c, k, commit, z)
                if best is None or sent < best["sent"]:
                    best = dict(sent=sent, rounds=rounds, tries=tries, k=k, c=c, b=b, first=first, second=second, ratio=ratio, cells=n,
                                gamma=v / (v + 2 * (reserve or smoothing(ratio)) ** 2), slope=slope(b))
    return best


def rising(h, today=None):
    return lambda b: today or SLOPE[h] + 6 * max(0, b - 0.042)


def show(name, rows):
    print(f"{name:34s}" + "".join(f" | {r['tries']:.3g}; {r['sent'] / 1e3:.3g}" if r else " | -" for r in rows))


def detail(name, rows):
    for f, s, r in zip(FORMATS, SHORT, rows):
        if r and f in (F1, F2, F5):
            extra = (f"M {r['m']:.3f}, Lambda {r['lam']:.0f}, bits for the released notion {log2(r['m'] / (r['m'] - 1)):.1f}" if "m" in r
                     else f"B {r['b']:.4f}, slope {r['slope']:.2f}, gamma {r['gamma']:.3f}")
            print(f"   {name}, {s}: widths {r['first']:,.0f} and {r['second']:,.0f}, ratio {r['ratio']:.2f}, {r['cells']} cells, fit {r['c']:.2f}, K {r['k']},"
                  f" rounds {r['rounds']:.1f}, {extra}")


spoil = 1.25 if CONTROLS else 1.0
print("Attempts; kB sent by one signer for a signature, at 2^64 sessions")
print(f"{'':34s}" + "".join(" | " + s for s in SHORT))
table, ten = {}, [(1024, 1920)]
wider = lambda shape: (lambda r: [(e * spoil ** 2, nu, o) for e, nu, o in shape(r)])
for t, n in ((2, 3), (3, 5), (5, 5), (8, 8), (10, 10), (13, 13), (17, 17), (21, 21), (25, 25)):
    for form in ("masked", "flags") if n <= 5 else ("flags",):
        rows = [rime(f, form, t, wider(stock(t, n)), ten if f is F0 else None) if (not f.omega or t <= 8) and (t <= 17 or f is not F1) else None
                for f in FORMATS]
        table["rime", form, t, n] = rows
        show(f"Rime {t} of {n}, " + ("two rounds" if form == "masked" else "bits first"), rows)
# The rows with all groups scale the key check of 7 of 10 to the variance m of their rests (proofs/glaze.md, Tables 3 and 3b).
for name, t, m in (("estimates, 7 of 10", 7, 1.94), ("all groups, 13 of 19", 13, 2.25), ("all groups, 17 of 25", 17, 2.4)):
    table[name] = [rime(f, "flags", t, wider(gaussian(ROW_7_10, m / 1.94)), ten if f is F0 else None) if not f.omega or t < 13 else None for f in FORMATS]
    show("Rime, " + name, table[name])

RAMP = (7.04, 1.403)
for t, n, h, b, v in ((7, 10, 4, 0.0414, 64.5e6), (13, 19, 7, 0.0419, 40.5e6), (17, 25, 9, 0.0427, 32.4e6)):
    today = b * b * 32 * (v - 2 * 1183 ** 2) * spoil ** 2
    table["ramp", t] = [matched(f, t, rising(h), lambda r: today * moved(RAMP, r)[0]) for f in FORMATS]
    show(f"ramp {t} of {n}, {t - h} corrupt", table["ramp", t])
family = 0.049 ** 2 * 32 * (33.0e6 - 2 * 1183 ** 2) * spoil ** 2
table["family"] = [matched(f, 17, rising(9, 5.0 if f is F0 else None), lambda r: family * moved(RAMP, r)[0]) for f in FORMATS]
show("ramp 17 of 25, 30,000 holder sets", table["family"])
for name, energy in (("ramp 17 of 25, lifted key", today), ("the same, 30,000 holder sets", family)):
    table[name] = [None if f.omega else matched(f, 17, rising(9), lambda r: energy * lifted(RAMP, r)) for f in FORMATS]
    show(name, table[name])

live = module("all-live", "_rows").rows()
slopes = {("narrow", 5): 5.469, ("narrow", 7): 5.875, ("narrow", 13): 5.063, ("narrow", 17): 4.812, ("stock", 3): 6.625, ("stock", 5): 5.75, ("stock", 7): 6.187}
for r in live:
    if r["kind"] == "narrow" and r["t"] != 11:
        key = (sqrt(r["h"] * sum(w * w for w in r["weights"]) / 4), sqrt(r["h"] * r["dense"] / 128))
        today = r["B"] ** 2 * 32 * (r["V"] - 2 * 1183 ** 2) * spoil ** 2
        table["narrow", r["t"]] = [matched(f, r["n"], rising(r["h"], slopes["narrow", r["t"]] if f is F0 else None),
                                           lambda x: today * moved(key, x)[0]) for f in FORMATS]
        show(f"all-live narrow {r['t']} of {r['n']}", table["narrow", r["t"]])
for t, n in ((3, 5), (5, 9), (7, 10), (13, 19), (17, 25)):
    rows = [matched(f, n, rising(n - t + 1, slopes.get(("stock", t)) if f is F0 else None),
                    lambda x: DATA["live"]["%d %d %s" % (t, n, outer(x)[0])] * outer(x)[1] * spoil ** 2) if t <= 7 or not f.omega else None for f in FORMATS]
    table["stock", t] = rows
    show(f"all-live stock {t} of {n}", rows)

print("\nRows in detail")
for key in (("rime", "flags", 2, 3), ("rime", "flags", 3, 5), ("rime", "flags", 17, 17), ("rime", "flags", 21, 21), ("rime", "flags", 25, 25), "estimates, 7 of 10", ("ramp", 17), "ramp 17 of 25, lifted key", ("narrow", 17), ("stock", 17)):
    detail(" ".join(map(str, key)) if isinstance(key, tuple) else key, table[key])
for form, name in (("flags", "bits first"), ("masked", "two rounds")):
    released = lambda i: sorted((log2(rows[i]["m"] / (rows[i]["m"] - 1)), *key[2:]) for key, rows in table.items() if key[:2] == ("rime", form) and rows[i])
    print(f"Rime, {name}, bits for the released notion, least and most over the rows: "
          + "; ".join("%s %.2f (%d of %d) to %.2f (%d of %d)" % (s, *released(i)[0], *released(i)[-1]) for i, s in enumerate(SHORT)))
for t, n in ((2, 3), (3, 5)):
    lean = [rime(f, "flags", t, stock(t, n), ten if f is F0 else None, ask=1) for f in (F0, F1, F2, F5)]
    print(f"Rime {t} of {n}, one response asked in a session (stock, bitmap, 3 bits, wide z): " + ", ".join(f"{r['sent'] / 1e3:.1f} kB in {r['rounds']:.1f} rounds" for r in lean))
for key in (("rime", "flags", 8, 8), ("rime", "flags", 13, 13), ("rime", "flags", 17, 17), "estimates, 7 of 10", "all groups, 17 of 25"):
    print(f"{key if isinstance(key, str) else 'Rime %d of %d' % key[2:]}, sessions of the mean count (stock, bitmap, 3 bits, wide z): "
          + ", ".join("%.0f kB in %.1f rounds" % (r["small"][0] / 1e3, r["small"][1]) if r else "-" for r in (table[key][i] for i in (0, 1, 3, 7))))
print("Fitted keys at Rime's price with estimates, by ratio: " + ", ".join("%.2f: (%.2f, %.2f)" % (r, *moved(HARD, r)[1]) for r in (32, 3, 1.5, 1.25, 0.72)))

print("\nML-DSA-87's verifier on a key of widths (1.0, 0.663), at the slopes and the shape of the key check of current rows")
rival = {}
for name, parties, h, key, b, v in (("ramp 17 of 25", 17, 9, RAMP, 0.0427, 32.4e6), ("all-live 17 of 25", 25, 9, (sqrt(49.5), sqrt(9 * 30 / 128)), 0.0447, 23337092)):
    inflate = b * b * 32 * (v - 2 * 1183 ** 2) / (49 * (1280 * key[0] ** 2 + 32 * 1536 * key[1] ** 2))
    ratios_87 = matched(F87, parties, rising(h), lambda r: 1.026 ** 2 * inflate * 60 * (1792 + r * 2048 * 0.663 ** 2), 941, 5152)
    rival[name] = ratios_87
    print(f"   {name}: {ratios_87['tries']:.1f} attempts, {ratios_87['sent'] / 1e3:.0f} kB, B {ratios_87['b']:.4f}")

narrow = {(r.t, r.n): r for r in module("rime", "_table").rows("MASKED_87")}
for t, n in ((2, 3), (3, 5), (5, 5), (8, 8), (13, 13), (17, 17)):  # past eight, the row at 8 of 8 is scaled at its ratio of ln M to the shift
    r = narrow[t, n] if n <= 8 else narrow[8, 8]
    found = []
    for v in [r.V] if n <= 8 else range(20 * 10 ** 6, 60 * 10 ** 6, 10 ** 6):
        ln_m, c = log(r.M) * sqrt(r.V / v), r.c if n <= 8 else fits(F87, sqrt(32 * v * t), sqrt(v * t), t, 1024)
        if c > 0.2:
            found.append((price("flags", t, ln_m, attempts("flags", c * exp(-t * ln_m), t), c, 2560, 5152)[0], exp(t * ln_m) / c))
    print(f"   Rime {t} of {n}, bits first, from suite 6: {min(found)[1]:.3g} attempts, {min(found)[0] / 1e3:.3g} kB")

print("\nTests under masks at the new shifts (all-live/tables.py, double precision): bits lost at 2^64 sessions")
T = source("all-live", "tables.py", "\nfor row in rows():")
wide = T["ORDERS"] + [362.0, 512.0]
for name, n, h, r, today in (("all-live narrow 17 of 25, 3 bits", 25, 9, table["narrow", 17][3], 0.88), ("ramp 17 of 25, 3 bits", 17, 9, table["ramp", 17][3], 1.0)):
    row, lo, hi = dict(n=n, K=3 * r["k"]), 5.0, 8.0
    for _ in range(7):
        mid = (lo + hi) / 2
        rule = T["Clipped"](r["b"], mid)
        lo, hi = (lo, mid) if min(T["loss"](row, rule, T["xi"](rule, h, r["gamma"], wide)[0], wide)) <= today else (mid, hi)
    clipped = matched(F2, n, lambda b: hi, lambda x: r["b"] ** 2 * r["ratio"] * r["gamma"] * r["second"] ** 2 / n * moved(RAMP, x)[0] / moved(RAMP, r["ratio"])[0])
    print(f"   {name}: the clipped rule, with no table, loses {today} bit at slope {hi:.2f}: {clipped['tries']:.1f} attempts, {clipped['sent'] / 1e3:.0f} kB")
for b, cells_, h, gamma, slope, entries in DATA["tables"]:
    psi = [x / 2.0 ** 63 for x in entries]
    if CONTROLS:
        psi[101] += 2.0 ** -26
    rule = T["Rule"](b, cells_, psi)
    x = T["xi"](rule, h, gamma, T["ORDERS"])[0]
    bits = min(T["loss"](dict(n=25, K=12), rule, x))
    print(f"   a new matched table at B {b}, {h} honest, gamma {gamma}, slope {(-log(rule.p) - b * b / 2) / b:.3f}: log2 Xi " + " ".join("%.1f" % v for v in x) + f", loss {bits:.2f}")
    check(f"the table at B {b} loses no more than current 0.88 bit", max(bits, 0.88), 0.88, 1e-9)

print("\nLower bounds for key-free proofs (bounds/reject-widths.py), error 2^-64")
sys.path.insert(0, os.path.join(HERE, "..", "bounds"))
W = source("bounds", "reject-widths.py", "\nrefusals = ")
coarse = W["KS"][::max(1, len(W["KS"]) // 40)]


def checked(t, first, second, ks):
    best = 0.0
    for m in range(2, 9):
        b = sqrt(W["discount"](first, m, t, second) * sum(W["shift"](first, second))) * t
        for k in ks:
            x = sqrt(t * W["EPS"]) * (1 + sqrt(W["V"](k)))
            if x < 1:
                best = max(best, min(2 * m, k * (1 + m / (k * k + m)) ** (1 / m) * b) + 2 * log(1 - x))
    return best


def reference(f):
    if f is F0:
        return 124000 / spoil, 24500
    if f.omega:  # the width that steering carries as often as 24,500 at the stock format
        return 124000, next(s for s in range(24500, 36000, 50) if STEERED[f.name](s) < STEERED[F0.name](24500))
    return round(f.width(0.97, 1), -2), round(f.width(0.97, 2), -2)


print("format | reference widths | b0 of the shortest hard key, of a stock key | free inputs at T = 9, 13, 17, 25 | checked at 17, 25 |"
      " least T past 100 and 1,000 attempts | T = 17 at the best widths")
bounds = {}
for f, s in zip(FORMATS, SHORT):
    a, b = reference(f)
    free = lambda t, a=a, b=b, ks=W["KS"]: W["free"](t, a, second=b, ks=ks)
    past = [next(t for t in range(2, 80) if free(t, ks=coarse) > log(x)) for x in (100, 1000)]
    value = lambda x, y: (max(W["free"](17, x, second=y, ks=coarse), -log(max(1e-300, f.passes(x, y)))), x, y)  # no steering, as in that script
    best = min(value(a * i / 20, b * j / 20) for i in range(20, 33) for j in range(20, 33))
    best = min(value(best[1] + a * i / 200, best[2] + b * j / 200) for i in range(-9, 10, 2) for j in range(-9, 10))
    bounds[s, "best"] = exp(best[0])
    bounds[s] = [exp(free(t)) for t in (9, 13, 17, 25)]
    print(f"{s} | {a:,.0f}, {b:,.0f} | {sqrt(sum(W['shift'](a, b))):.4f}, {sqrt(49 * 20 / 3 * (1280 / a ** 2 + 1536 / b ** 2)):.4f} | "
          + ", ".join(f"{x:.3g}" for x in bounds[s]) + f" | {exp(checked(17, a, b, coarse)):.3g}, {exp(checked(25, a, b, coarse)):.3g} | {past[0]}, {past[1]}"
          f" | {exp(best[0]):.3g} at {best[1]:,.0f}, {best[2]:,.0f}")
a, b = F87.width(0.97, 1), next(s for s in range(17000, 28000, 50) if STEERED[F87.name](s) < STEERED[F0.name](24500))
print(f"ML-DSA-87, key (1.0, 0.663), widths {a:,.0f} and {b:,}: b0 {sqrt(60 * (1792 / a ** 2 + 2048 * 0.663 ** 2 / b ** 2)):.4f}")

print("\nConstants of the proofs")
print("smoothing width of the second part, by ratio: " + ", ".join(f"{r:.2f}: {DATA['widths'][tag(r)]}" for r in order))
for f, s, n in ((F0, "stock", 1024), (F1, "bitmap", 128), (F2A, "2 bits", 128), (F2, "3 bits", 128), (F2, "3 bits", 64), (F3, "48 cells", 96), (F4, "second z", 128)):
    run = 1 if f.whole else n // f.m
    mass = 36 + 12 * bool(f.omega) + 1536 * log2(run * (Q // n + 2) / Q)
    size = 64 + 192 * f.w1bits
    print(f"   {s}, {n} cells: a challenge input has mass at most 2^{ceil(mass)} and {size} bytes; meets a programmed length: "
          f"{size in {48, 202} | {144 + 32 * x for x in range(2, 26)}}")
most = 496 * 4 ** 12
print(f"   the sampler reaches a variance of {most / 1e9:.2f}e9; largest variance at 2 of 3: "
      + ", ".join(f"{s} {max(r['first'], r['second']) ** 2 / 2e9:.2f}e9" for s, r in zip(SHORT, table["rime", "flags", 2, 3])))

print()
for form, t, n, want in (("masked", 2, 3, 57.8), ("masked", 3, 5, 266.9), ("masked", 5, 5, 915.8), ("flags", 2, 3, 21.3), ("flags", 3, 5, 71.2), ("flags", 5, 5, 207.5)):
    check(f"Rime {t} of {n}, {form}, kB", table["rime", form, t, n][0]["sent"] / 1e3, want, 0.08)
check("estimates 7 of 10, kB in sessions of the mean count", table["estimates, 7 of 10"][0]["small"][0] / 1e3, 1475, 0.10)
check("estimates 7 of 10, attempts", table["estimates, 7 of 10"][0]["tries"], 485, 0.10)
for t in (7, 13, 17):
    check(f"ramp, {t} signers, kB", table["ramp", t][0]["sent"] / 1e3, ON_RAMP[t], 0.09)
for kind, t in (("narrow", 5), ("narrow", 7), ("narrow", 13), ("narrow", 17), ("stock", 3), ("stock", 5), ("stock", 7)):
    check(f"all-live {kind}, T = {t}, kB", table[kind, t][0]["sent"] / 1e3, SENT[kind, t], 0.09)
check("ramp on a family, kB", table["family"][0]["sent"] / 1e3, ON_RAMP["family"], 0.09)
check("bound at T = 17", bounds["stock"][2], 60970, 0.01)
check("bound at T = 17 with both widths free", bounds["stock", "best"] * spoil, 5344, 0.04)
check("steering at 13 dropped bits, measured again", sum(x[2] for x in DATA["steer"] if x[0] == 13) / spoil, sum(STEERED[F0.name](h) for h in (21500, 24000, 26500)), 0.02)
print(f"\n{count - len(failed)} of {count} checks hold")
sys.exit(0 if len(failed) == (count if CONTROLS else 0) else 1)
