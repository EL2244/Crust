"""Two levers of Yedoma and three roads that did not pay (proofs/yedoma.md, section 8): rates, bytes and rounds beside the rows of Tables 4 and 5.

Run:  python3 exact_seeds_levers.py              (about a minute)

Rates, gates and the price of a batch are those of exact_seeds_costs.py and _exact_gates.py. Bytes are those that the busiest party sends for a later signature. Checks keep the engine's block counts of 2 to 8.
The ring modulo 1,024, the fetch modulo q and nonces from random bits have no written steps and no proof. Each function says what it counts.
Their circuits are counted and not run on values, so these rows are rough.
"""
import inspect
import re
import sys
from collections import Counter
from itertools import product
from math import ceil, log2, prod, sqrt
from pathlib import Path

import numpy as np

import _exact_gates as EG

HERE = Path(__file__).resolve().parent
C = {"__file__": str(HERE / "exact_seeds_costs.py"), "__name__": "costs"}
exec((HERE / "exact_seeds_costs.py").read_text().split('if __name__ == "__main__":')[0], C)
check, blocks, values, SE, MAIN, Q, G, EB, EP, EQ = (C[k] for k in ("check", "blocks", "values", "SE", "MAIN", "Q", "G", "EB", "EP", "EQ"))
ER = inspect.signature(SE["batch"]).parameters["lr"].default * 10 / 8      # bytes of an element with ten digits, at the degree of the engine's check ring
SHORT = (160 / 8, 16 * 10 / 8, 7 * 23 / 8)      # bytes of a short verdict in bits, modulo p and modulo q (Table A)
a, y, e1, e2, e3 = C["wave"](1)
PARTS = ((1536, 26, 24, 64, a), (768, 17, 24, 32, y), (512, 15, 16, 32, a))      # places, slots, values of h and of iota, parts made for a signature
LONG = tuple((n, J, h // 2, 2 * i, times) for n, J, h, i, times in PARTS)      # iota takes one more bit of the place, so a check has fewer products
FULL, WIRE = ((3, 1), (5, 2), (9, 4), (13, 6), (17, 8), (25, 12)), (0, 0)
rows = lambda parts: sum(J * h + i for _, J, h, i, _ in parts)      # products of these parts in a check, in the ring of Fetch
MARKS = 3 * (26 + 17 + 15)      # products of all marks, in bits


# ---- the band
rng, E = np.random.default_rng(2), np.zeros((3000, 1536), np.int64)
for i in range(len(E)):
    t0 = rng.integers(-4095, 4097, (6, 256)); ext = np.concatenate([-t0, t0], 1)
    E[i] = sum(s * ext[:, 256 - p:512 - p] for p, s in zip(rng.choice(256, 49, replace=False), rng.choice([-1, 1], 49))).ravel()


def band(f, b):
    """The share of passes at which Band runs, by the sums of exact_seeds_costs.py on ten parts of these draws of c t_0, and its error."""
    keep, out = C["E0"], []
    for C["E0"] in np.abs(E).reshape(10, -1, 1536): out.append(C["band"](f + 1, 2 ** b)[0])
    C["E0"] = keep
    return np.mean(out), np.std(out, ddof=1) / sqrt(10)


def played(f, b, turns=8):
    """The count of section 4 on random values, eight times for each draw: how often Band runs, and in how many plays."""
    R, runs = (f + 1) * (2 ** b - 1), 0
    for _ in range(turns):
        V = rng.integers(197, G - 196, E.shape) + sum(rng.integers(0, 2 ** b, E.shape) for _ in range(f + 1))
        top = G + E + (rng.integers(0, 16, E.shape) == 0)
        lo, hi = (np.where(E > 0, u < E, (u >= top) & (E < 0)) for u in (np.maximum(V - R, 197), np.minimum(V, G - 197)))
        runs += (((lo & hi).sum(1) <= 55) & ((lo | hi).sum(1) > 55)).sum()
    return runs, turns * len(E)


# ---- after the message, among 2f + 1
def fold(n, times):
    """The least mean number of values for the levels of a check on n products, in rounds that are reached so many times. A round may hold no level."""
    return min((sum(t * (2 * x - 2) for t, x in zip(times, b)) for b in product(range(1, 9), repeat=len(times)) if prod(b) > n), default=float("inf"))


def rest(T, f, bits, parts=PARTS):
    """Top, Fetch, Shift, Mark, Low, the verdict modulo q on Low, Band with its check and Release."""
    share, mean = C["BAND"][f]; half = (f + 1) / T
    places = a * 768 + sum(times * J * ((h + 1) * bits + 1) / 8 for (_, J, h, _, _), times in zip(parts, (a, y, y)))
    return places + e3 * (4416 * half + EQ * (T - 1) + share * (mean * 23 / 8 * half + EQ * (T - 1))) + 3680 * half


def rounds(f, lw=None, ly=None):
    """The last round of an attempt that ends at the low test, at the test of z and at Release, and the mean for a signature. lw, ly: levels of a check before each Mark, if there is one."""
    one = 4 + (lw + 2 if lw else 0); two = one + 3 + (ly + 2 if ly else 0); three = two + len(blocks(MARKS)) + 5
    return (one, two, three), e1 * one + e2 * two + e3 * (three + 2 * C["BAND"][f][0]) - (e3 - 1)


def main(T, f):
    """Table 2: one check on all rows, with four levels modulo p from round 7, which each test of z reaches, and three in bits from round 8."""
    return rest(T, f, 10) + EP * fold(rows(PARTS), (y, e3, e3, e3)) + EB * fold(MARKS, (e3, e3, e3)) + e3 * (EP + EB) * T


def after_q(T, f, parts):
    """Fetch and Shift modulo q. A check on the fewest levels stands before each Mark, the first with the rows of Top, and one on the marks before Low. Gives bytes and rounds."""
    size = lambda n: fold(n, [1] * len(blocks(n))) + T      # levels, Open and Verdict
    w, z = rows(parts[:1]), rows(parts[1:])
    return rest(T, f, 23, parts) + a * (EQ * size(w) + EB * (T - 1)) + y * EQ * size(z) + e3 * EB * size(MARKS), rounds(f, len(blocks(w)), len(blocks(z)))


# ---- ahead of the message
def line(code, extra, digits):
    """Kept bits and products for one line modulo q with these further summands, folded on so many digits, and the digit from which a top must be nonzero so that both names agree."""
    m, c = EG.CODES[code], EG.Circuit(1)
    out = EG.lines(c, m, EG.fresh(m, 23), 2 ** 23 - 1, [extra] * m["k"])
    for T, _, _ in out: EG.fold(c, T + [EG.ZERO] * (24 - len(T)), 23, digits)
    return EG.tally(c, m["k"]), ceil(log2(8191 * (max(hi >> 23 for _, hi, _ in out) + 2)))


def drawn(code, extra, low):
    """A line whose digits from low on open. Those from the cut up open first, with linear carries as for a nonce, and the line is dropped if they are zero."""
    cut = line(code, extra, 23)[1]; t, keep = line(code, extra, cut + 1)[0], (2 ** 23 - 2 ** cut) / Q
    return Counter(kept=t["kept"] / keep, products=t["products"] / keep, open1=(23 - cut) / keep + cut - low, in_q=23 * EG.entered(EG.CODES[code]) / keep)


def tables(kind, twice):
    """The mark of the lone point (part w only, since all near values but this one form the zone) and tables on five and five digits, the second once more times a top digit."""
    c = EG.Circuit(1)
    if kind == "w": c.mul(c.every([WIRE] * 8), c.mul(WIRE, c.mul(WIRE, WIRE)))
    c.onehot([WIRE] * 5)
    for x in c.onehot([WIRE] * 5, WIRE) * twice: c.mul(x, WIRE)
    return EG.tally(c)


def slot(code, ring, n, h, i):
    """One slot of a part: both vectors of its place, its mask and its tables."""
    kind, t = "w" if n == 1536 else "y", Counter()
    if ring == "p":
        x = EG.part_counts(*code, n, 1); t.update(x["fetch"]); t.update(x["masks"]); t["rows"] = t["prod_p"]
    elif ring == "ring":      # entries are lifts of bits that the sorting gives (a kept bit and a square of ten), or products of two shorter vectors; the mask has ten lifted sources
        for size in (h, i):
            r = min((r for r in range(1, size) if size % r == 0), key=lambda r: 11 * (r + size // r - 2) + 10 * (r - 1) * (size // r - 1))
            lifts, products = r + size // r - 2, (r - 1) * (size // r - 1)
            t.update(kept=lifts, products=lifts, open2=10 * (lifts + products), rows=lifts + products)
        c = EG.Circuit(1); c.add([[WIRE, WIRE] + [WIRE] * (j == 0 and kind == "w") + [EG.ONE] * (j == 0) for j in range(10)], 10)
        t.update(EG.tally(c)); t.update(tables(kind, 0)); t.update(open2=sum(range(2, 11)), rows=9)
    else:      # digits and the mask come from lines modulo q, and one top digit of the mask tells how often the sum wraps
        for size in (h, i):
            b = ceil(log2(size)); t.update(drawn(code, [], b)); t.update(open1=b, prod_q=2 ** b - 2, rows=2 ** b - 2)
        t.update(line(code, [([WIRE] * 10, 1023)] + [([WIRE], 1)] * (kind == "w"), 24)[0]); t.update(tables(kind, 1)); t.update(in_q=23 * EG.entered(EG.CODES[code]))
    return t


def before(M, f, ring, slots=1, parts=PARTS):
    """Bytes ahead for a signature: places, gates and the fixed part of batches of 32."""
    code, flat, s = C["LIKE"].get((M, f), (M, f)), M > 3 * f, ceil(32 / slots) * slots / a
    t = C["load"](code, MAIN, True, a, y)
    for n, J, h, i, times in parts:
        for k, v in slot(code, "p", n, h, i).items(): t[k] -= (k != "rows") * J * times * v
        for k, v in slot(code, ring, n, h, i).items(): t[k] += J * times * v
    leaves = (t["in_q"] + t["in_p"] + e3 * 15360 * f) * s
    if ring == "p": fixed = C["batch"](M, f, t["products"] * s, leaves, t["rows"] * s, flat, slots)["up"]
    else:
        x = SE["batch"](M, f, int(t["products"] * s), leaves, residues=int(t["rows"] * s) * (ring == "q"), flat=flat)
        fixed = x["sent"] + (ring == "ring") * ER * ((0 if flat else values(blocks(int(t["rows"] * s), x["levels"])) * (2 * f + 1) / M + (f + 1) / M) + M - 1)
    return C["ahead"](M, f, t, e3, slots)[0] + fixed / s


def wide(*args, **more):
    """The count of exact_seeds_costs.py after the message, with elements of the ring in place of those modulo p."""
    C["EP"] = ER; x = C["after"](*args, **more)["up"]; C["EP"] = EP
    return x


party = lambda t, M, f: (2 * f + 1) / M * (t["kept"] + t["open2"] + 10 * t["prod_p"] + 23 * t["prod_q"]) + (f + 1) / M * t["open1"] + (t["in_p"] + t["in_q"]) / M

print("1. Controls")
got, want = [(before(M, f, "p") + main(M, f)) / 1e3 for M, f in FULL], [C["row"](M, f)["up"] for M, f in FULL]
check("with no change the counts give %s kB, the rows of Table 4 within 0.1" % [round(float(x), 1) for x in got], all(abs(x - z) < 0.1 for x, z in zip(got, want)) and abs(before(25, 8, "p", 9) / 1e3 - C["row"](25, 8, slots=9)["up"] + C["row"](25, 8, slots=9)["post"]) < 1e-6)
check("with no check before a Mark the rule for rounds gives %s and %.1f, as Table 2 and the row among 17" % (rounds(8)[0], rounds(8)[1]), rounds(8)[0] == (4, 7, 15) and abs(rounds(8)[1] - C["row"](17, 8)["rounds"]) < 1e-9)
check("a line folded on 21 digits, with drops and flag, keeps the %.1f bits of a nonce among 17" % (line((17, 8), [], 21)[0]["kept"] / EG.KEEP_Q + 9), abs(line((17, 8), [], 21)[0]["kept"] / EG.KEEP_Q + 9 - EG.place_counts(17, 8)["nonce"]["kept"]) < 1e-9)
check("slots modulo q keep as many powers as those modulo p: %s" % [slot((17, 8), "q", n, h, i)["prod_q"] for n, _, h, i, _ in PARTS], all(slot((17, 8), "q", n, h, i)["prod_q"] == slot((17, 8), "p", n, h, i)["prod_p"] for n, _, h, i, _ in PARTS))
short = lambda T, f, M, K=32: ((T - 1) * e3 * (EB + EP + EQ - sum(SHORT) + C["BAND"][f][0] * (EQ - SHORT[2])) + (M - 1) * a / K * (EB + EP + EQ - sum(SHORT))) / 1e3      # runs among T, batches of K among M
told = [float(u) - float(v) for u, v in re.findall(r"^\(2[15], 8, \d\) ([\d.]+);.*?\|\| short ([\d.]+);", (HERE / "exact_slots_costs.out").read_text(), re.M)]
check("for 17 signers among 21 and 25 short verdicts save %.2f and %.2f kB, as in exact_slots_costs.out within its rounding" % (short(17, 8, 21, 35), short(17, 8, 25, 36)), len(told) == 2 and all(abs(u - v) < 0.1 for u, v in zip(told, (short(17, 8, 21, 35), short(17, 8, 25, 36)))))
rate, plays = {(f, b): band(f, b) for f in (1, 2, 4, 6, 8, 12) for b in (10, 9)}, {b: played(8, b) for b in (10, 9)}
near = lambda b, c: abs(plays[b][0] / plays[b][1] - rate[8, c][0]) < 3 * sqrt(rate[8, c][0] / plays[b][1] + rate[8, c][1] ** 2)
seen = lambda b: "%d of %d passes (%.4f +- %.4f)" % (*plays[b], plays[b][0] / plays[b][1], sqrt(plays[b][0] * (1 - plays[b][0] / plays[b][1])) / plays[b][1])
check("played on values at f = 8, Band runs in %s on ten bits and in %s on nine, as the sums for these widths give and those for the other width do not" % (seen(10), seen(9)), near(10, 10) and near(9, 9) and not near(10, 9) and not near(9, 10))

print("\n2. Levers")
print("   the share of passes at which Band runs, on %d draws of c t_0, with gates of ten and of nine bits:" % len(E), "; ".join("f = %d: %.4f +- %.4f, %.4f +- %.4f" % (f, *rate[f, 10], *rate[f, 9]) for f in (1, 2, 4, 6, 8, 12)))
print("   short verdicts in runs and batches save, kB:", ", ".join("%.2f among %d" % (short(M, f, M), M) for M, f in FULL))

print("\n3. Roads that did not pay, kB more: ahead + after the message = in all")
print("   bits ahead for a slot of w, K and F at a party among 17, modulo p, 1,024 and q:", "; ".join(", ".join("%.0f" % party(slot((17, 8), ring, n, h, i), 17, 8) for n, _, h, i, _ in PARTS) for ring in ("p", "ring", "q")))
show = lambda x, z: "%+.1f %+.1f = %+.1f" % (x / 1e3, z / 1e3, (x + z) / 1e3)
print("   the ring modulo 1,024, with check elements of %d bytes:" % ER, "; ".join(f"among {M}: " + show(before(M, f, "ring") - before(M, f, "p"), wide(M, M, f, MAIN, True) - C["after"](M, M, f, MAIN, True)["up"]) for M, f in FULL))
o = dict(flat=True, slots=9, approve=True)
print("      among 25 on nine slots:", show(before(25, 8, "ring", 9) - before(25, 8, "p", 9), wide(25, 25, 8, MAIN, True, **o) - C["after"](25, 25, 8, MAIN, True, **o)["up"]))
for name, parts in (("on the places of section 1", PARTS), ("with iota twice as long", LONG)):
    print(f"   a fetch modulo q, {name}:", "; ".join(f"among {M}: " + show(before(M, f, "q", 1, parts) - before(M, f, "p"), after_q(M, f, parts)[0] - main(M, f)) for M, f in FULL))
    print("      checks of %d and %d products; an attempt ends after %d, %d or %d rounds, so a signature among 17 takes %.1f rounds in place of %.1f" % (rows(parts[:1]), rows(parts[1:]), *after_q(17, 8, parts)[1][0], after_q(17, 8, parts)[1][1], rounds(8)[1]))
bits = lambda M, f: (party(Counter(EG.place_counts(M, f)["nonce"]), M, f), party(drawn((M, f), [([WIRE] * 20, 2 ** 20 - 1)], 0) + Counter(kept=9), M, f))
print("   a place of the nonce, bits at a party with an open top and from 20 random bits as a further summand:", "; ".join("among %d: %.0f, %.0f" % (M, *bits(M, f)) for M, f in FULL))
sys.exit(1 if C["bad"] else 0)
