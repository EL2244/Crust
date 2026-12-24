"""What another order and split of the Renyi step give Rime with earned responses: the margins of Table Q5 in proofs/rime-earned-properties.md, and the losses of Tables 7 and 8 in proofs/rime-earned.md.

Run: python3 earned_quantum_orders.py   (about three minutes)
Order, split and threshold are values of the proof alone. For each order and split, exact() of _rime_earned.py gives the two terms of the step on the stored row, at its best threshold.
Part 1 reads the margins of earned_quantum_terms.py, on the stored prices of calc/margins. Each cell takes its own best values, among the whole orders from 4 to 16 and the even ones above, up to that of the row.
Part 2 reads losses at the price that a row stores, on the list of orders and splits of _rime_earned.py (splits of 3, 4 and 6 alone under the order 200) and on a longer list that holds it. Nothing is priced here.
"""
import contextlib
import copy
import io
import json
import sys
from math import log, log2
from multiprocessing import Pool
from pathlib import Path

from scipy.optimize import brentq

import _rime_earned as RE
with contextlib.redirect_stdout(io.StringIO()):
    import earned_quantum_terms as EQ

S, checks = json.loads((Path(__file__).resolve().parent/"_rime_earned_rows.json").read_text()), []
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)
ROWS = {8: "stock 87|level|17|17|sample", 11: "narrower|level|25|25|sample", 15: "narrower|level|17|25|groups 5", 16: "wider|level|17|25|groups 5"}
SPLITS = (6, 16, 64, 256, 1024)
CELLS = [("approval", {}), ("released", dict(Rl=1)), ("a guess", dict(Ad=1)), ("database, approval", dict(db=1)), ("database, released", dict(db=1, Rl=1))]
entry = lambda row: next(x for x in EQ.rows if x["setting"]["row"] == row)
def terms(row, a, R):
    """log2 of the threshold over a, and of the second term for an attempt over a, as the entries of calc/margins hold them."""
    r = S[ROWS[row]]; RE.ORD = [(a, R)]; x = RE.exact(dict(r, at=tuple(r["at"]))); g = r["N"] - r["T"] + 1
    lam = x["mlwe"] - r["P"]*(1/(a*(1 - 1/R)) + 2**-14) + log2(r["pp"]) - (x["ls"] + 2**-13)/log(2)
    return x["g0"], log2((lam*log(2)/g - 2**(44 + x["g0"])/r["D"])*r["pick"][0]/r["pick"][1]) - 44, x["clip"]
def margins(d):
    q = EQ.lifted(d); return [EQ.margin(q, m, **o)[0] for _, o in CELLS[:3 if d["setting"]["N"] == d["setting"]["T"] else 5] for m in ("q40", "q64")], max(EQ.pr["q64"].online(q, o) for o in ({}, dict(Rl=1)))
def one(j):
    row, a, R = j; g0, xa, clip = terms(*j); d = copy.deepcopy(entry(row)); d["setting"].update(a=a, R=R, g0=g0, xa=xa); return j, (g0, xa, clip, *margins(d), EQ.margin(d, "gates")[0])
orders = lambda top: sorted({*range(4, 17), *range(18, 33, 2)} & set(range(top + 1)))
LISTED = list(RE.ORD); LONGER = sorted({*LISTED, *[(a, R) for a in {*orders(32), *[a for a, _ in LISTED]} for R in SPLITS]})
KEEP = {2: "rated||13|13|sample|44|1.25", 9: "wider|two|17|17|sample", 10: "narrower|two|17|17|sample", 14: "narrower|two|17|25|groups 5"}
def lost(j):
    """At 2^44 attempts: bits lost on MLWE and ST, order and split. With draws within 2^-68: bits lost at larger counts, and the count up to which ML-DSA-65's level holds."""
    row, longer = j; r = S[{**ROWS, **KEEP}[row]]; r = dict(r, at=tuple(r["at"])); RE.ORD = LONGER if longer else LISTED; x = RE.exact(r); past = lambda la: RE.exact(r, la, -68)["mlwe"]
    return j, (x["mlwe"], x["st"], x["a"], x["R"], r["P"] - 203.8 - x["mlwe"], [past(la) for la in (45, 46, 48, 50, 52)] if row in KEEP else [], brentq(lambda la: past(la) - r["P"] + 203.8, 44, 56, xtol=.01) if r["fm"] == 87 else 0)
if __name__ == "__main__":
    jobs = [(row, a, R) for row in ROWS for a in orders(entry(row)["setting"]["a"]) for R in SPLITS]
    with Pool(4) as p: got, far = dict(p.map(one, jobs, 4)), dict(p.map(lost, [(row, x) for row in (*ROWS, *KEEP) for x in (0, 1)], 1))
    two = lambda v, i, f="%+.1f; %+.1f": f % (v[2*i], v[2*i + 1]); most = {}
    print("1. row, stored order and split | cell of Table Q5 | margins at the depths 2^40; 2^64 as stored | at the stored split: best margins, orders, gain | at any split: best margins, orders and splits, gain")
    for row in ROWS:
        s = entry(row)["setting"]; old, mine = margins(entry(row))[0], {j[1:]: v for j, v in got.items() if j[0] == row}; part = []
        for among in ([j for j in mine if j[1] == s["R"]], mine):
            best = [max(among, key=lambda j: mine[j][3][i]) for i in range(len(old))]; new = [mine[j][3][i] for i, j in enumerate(best)]; part.append((best, new, [x - y for x, y in zip(new, old)]))
        (b1, n1, g1), (b2, n2, g2) = part; most[row] = max(g1[:6]), max(g1), max(g2)
        for i in range(len(old)//2): print("%2d, (%d, %d) | %s | %s | %s, %d; %d, %s | %s, (%d, %d); (%d, %d), %s" % (row, s["a"], s["R"], CELLS[i][0], two(old, i), two(n1, i), b1[2*i][0], b1[2*i + 1][0], two(g1, i, "%.2f; %.2f"), two(n2, i), *b2[2*i], *b2[2*i + 1], two(g2, i, "%.2f; %.2f")))
        j = max(mine, key=lambda j: mine[j][5]); print("    classical, in gates: %+.1f as stored, %+.1f at the best order for the stored split, %+.1f at (%d, %d)" % (EQ.margin(entry(row), "gates")[0], max(v[5] for k, v in mine.items() if k[1] == s["R"]), mine[j][5], *j))
        v = mine[s["a"], s["R"]]; check("row %d: at the stored order and split the two terms meet the entry (%.2f, %.2f against %.2f, %.2f), and so do the margins" % (row, *v[:2], s["g0"], s["xa"]),
                                        abs(v[0] - s["g0"]) < .02 and abs(v[1] - s["xa"]) < .02 and max(abs(x - y) for x, y in zip(v[3], old)) < .1)
        err, clip = (max(mine[j][k] for j in b1 + b2) for k in (4, 2)); check("row %d: at the best values the online error reaches 2^%.2f, under 2^-124, and the clipped mass at the last level 2^%.1f" % (row, err, log2(clip)), err < -124 and clip < .5)
    print("at the split 6, by order: approval | released")
    for row in (8, 16):
        for a in (6, 8, 10, 12, 14, 16):
            if (row, a, 6) in got: print("%2d, %2d: %s | %s" % (row, a, two(got[row, a, 6][3], 0), two(got[row, a, 6][3], 1)))
    print("the largest gain at the stored split, in the first three cells and in all; at any split: " + " | ".join("row %d: %.2f, %.2f; %.2f" % (k, *v) for k, v in most.items()))
    check("control seen to fail: the order 4 lowers the approval win of row 16 at both depths (%s)" % two(got[16, 4, 6][3], 0), all(x < y - 1 for x, y in zip(got[16, 4, 6][3][:2], margins(entry(16))[0])))
    print("2. row | on each list: bits lost on MLWE; ST with the flip, at (order, split), and the room over ML-DSA-65's level; bits lost at 2^45, 2^46, 2^48, 2^50, 2^52 attempts; log2 of the attempts up to which the level holds")
    show = lambda v: "%.1f; %.1f at (%d, %d)" % v[:4] + (", %.1f" % v[4] if v[6] else "") + ("; " + ", ".join("%.1f" % y for y in v[5]) if v[5] else "") + ("; %.2f" % v[6] if v[6] else "")
    for row in (*ROWS, *KEEP): print("%2d | %s | %s" % (row, show(far[row, 0]), show(far[row, 1])))
    check("control: the first list returns the loss that each row aims at, within 0.06 bit, and the longer list loses no more", all(abs(far[row, 0][0] - S[k]["L"]) < .06 and far[row, 1][0] < far[row, 0][0] + .01 for row, k in {**ROWS, **KEEP}.items()))
    print("%d of %d checks hold" % (sum(checks), len(checks))); sys.exit(0 if all(checks) else 1)
