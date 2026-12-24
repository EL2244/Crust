"""Yedoma on chains with several outputs: the lever on codes in proofs/yedoma.md (section 8), exact-on-slots.md and cores-circulant.md (section 5 of each).

Run:  python3 exact_chain_costs.py              (about five minutes)
The chains are those of _circulant_codes.txt and, apart, the lightest of each run in _circulant_search.txt, whose ranks cores_circulant_search.py tests. They run on the adders of _exact_gates.py over the integers, with all carries kept, and a minus complements its operand on all its digits.
A profile has three codes: for nonces, for roundings and for lines modulo p. Prices are counts by exact_seeds_costs.py, with lines at their mean, and on slots also by
exact_slots_costs.py, with whole groups and margins. Only the codes change. kB are for the busiest party and a later signature.
"""
import json
import sys
from collections import Counter
from math import ceil
from pathlib import Path

import numpy as np

import _exact_gates as EG
from _circulant import CODES as CHAINS, adders, expand
from _exact_gates import P, Q, ZERO, Circuit, columns

HERE, bad, old_lines, old_counts = Path(__file__).resolve().parent, [], EG.lines, EG.place_counts


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def lines(c, mat, numbers, top, extra=None, flips=None, raw=False):
    """lines() of _exact_gates.py, also for chains. A step that is read once has no adder, and its operands join the adder that reads it."""
    if "chain" not in mat: return old_lines(c, mat, numbers, top, extra, flips, raw)
    def scale(n, s, h):
        bits, hi, off = n
        if s < 0: hi = (1 << len(bits)) - 1; bits, off = [c.no(w) for w in bits], hi - off
        return [ZERO] * h + bits, hi << h, off << h
    def total(ns):
        hi = sum(n[1] for n in ns); w = hi.bit_length()
        return c.add([[n[0][i] for n in ns if i < len(n[0])] for i in range(w)], w), hi, sum(n[2] for n in ns)
    code, M, out = mat["chain"], mat["dealers"], []
    v = {b: [(numbers[b * M + j], top, 0) for j in range(M)] for b in range(code["t"])}
    for n, ops in adders(code).items():
        rows = [[scale(v[j][(l - e) % M], s, h) for j, e, s, h in ops] for l in range(M)]
        if n not in code["outs"]: v[n] = [total(r) for r in rows]; continue
        for r in rows: r += [(b, h, 0) for b, h in (extra[len(out)] if extra else [])]; out.append(r if raw else total(r))
    return out


def place_counts(M, f):
    """A key ("three", codes) takes nonces, roundings and lines modulo p from three keys."""
    if M != "three": return old_counts(M, f)
    n, r, p = (old_counts(*x) for x in f)
    return dict(p, nonce=n["nonce"], rounding=r["rounding"])


def part(name):
    space = {"__file__": str(HERE / name), "__name__": name}
    exec((HERE / name).read_text().split('\nif __name__ == "__main__":')[0], space)
    return space


EG.lines, EG.place_counts = lines, place_counts
GA, SL = part("exact_seeds_gates.py"), part("exact_slots_costs.py")
SE, PARTS = SL["OLD"], SL["PARTS"]
# The first k vectors absorb D and come first among the columns, as x1 does in the codes of Table 1 on Yedoma.
RUNS = [[json.loads(x) for x in run.split("\n") if x[:1] == "{"] for run in (HERE / "_circulant_search.txt").read_text().split("run ")[1:]]
FOUND = [dict(x[-1], name="run %d: %d,%d,%d" % (i + 1, x[-1]["k"], x[-1]["t"], len(x[-1]["steps"]))) for i, x in enumerate(RUNS) if x]
column = lambda c, rows, b, j: [r[b][(l - j) % c["M"]] for r in rows for l in range(c["M"])]      # the number of dealer j in vector b, on line l of each output
MAT = {c["name"]: dict(f=c["f"], k=c["k"] * c["M"], dealers=c["M"], cols=[[column(c, expand(c)[0], b, j), 1] for b in range(c["t"]) for j in range(c["M"])], circ=True, chain=c) for c in CHAINS + FOUND}


def bounds(m, width, more=0):
    """Q+ by the widths of the adders, Q+ over all bits, and the line that reaches it. more: the largest sum of further summands."""
    top = 2**width - 1; L = lines(Circuit(1), m, EG.fresh(m, width), top)
    most, at = max((off + top * sum(max(x[i], 0) for x in columns(m)), i) for i, (_, _, off) in enumerate(L))
    return max(h for _, h, _ in L) + more >> width, most + more >> width, at


def extreme(m):
    """On the line with the largest sum, its own number takes all values, and the others make the sum largest. Gives the largest quotient by 1024 and the wrong digits."""
    i, cols = bounds(m, 10)[2], columns(m)
    V = [np.arange(1024) if d == i else np.full(1024, 1023 * (x[i] > 0)) for d, x in enumerate(cols)]; c = Circuit(1024)
    T, _, off = lines(c, m, [GA["wires"](v, 10) for v in V], 1023)[i]; got, want = GA["number"](c, T, 1024), sum(x[i] * v for x, v in zip(cols, V)) + off
    d, h = EG.digit(c, T, 6); s, top = want % P + 3, GA["number"](c, h, 1024)
    assert (got == want).all()
    return int(got.max() >> 10), int(((top != s >> 6) | ((top > 0) & (GA["number"](c, d + h, 1024) != s))).sum())


print("1. Chains: kept bits for a line of 23 and of 10 bits | Q+ modulo q; modulo p for a digit and for a mask, by the widths of the adders and over all bits | wrong digits on extreme numbers")
FITS, sound = {}, True
for n, m in MAT.items():
    q, d, k, (reach, wrong) = bounds(m, 23), bounds(m, 10), bounds(m, 10, 1024), extreme(m)
    FITS[n] = k[0] <= 19; sound &= reach == d[1] and q[0] <= 63 and (d[1] <= 19) == (wrong == 0) and (FITS[n] == (k[1] <= 19) == (wrong == 0) or m["chain"] in FOUND)
    print("   %-15s %.1f, %.1f | %d, %d; %d, %d; %d, %d | %d" % (n, GA["shape"](m, 23)["kept"], GA["shape"](m, 10)["kept"], *q[:2], *d[:2], *k[:2], wrong))
    EG.CODES[n, m["f"]] = m; EG.CODES_P[n, m["f"]] = m if FITS[n] else EG.CODES_P[m["dealers"], m["f"]]
check("extreme numbers reach Q+ of a digit, all chains keep Q+ under 64 modulo q, digits are wrong exactly where their Q+ passes 19, and in the file of codes all four bounds modulo p pass 19 together", sound)
print("   Q+ of a mask over 19 by the widths, in the file of codes:", [c["name"] for c in CHAINS if not FITS[c["name"]]], "; in the runs:", [c["name"] for c in FOUND if not FITS[c["name"]]])


def mean(M, f, codes, **o):
    """The count with lines at their mean."""
    keep = dict(SE["LIKE"]); SE["LIKE"][M, f] = "three", codes
    try: return SE["row"](M, f, **o)
    finally: SE["LIKE"].clear(); SE["LIKE"].update(keep)


def whole(M, f, k, codes):
    """Bytes and rounds of Row.batch and Row.later in exact_slots_costs.py, all online with no lever, for three codes with groups of their own sizes."""
    s, pc, (sN, sR, sP), short, sorting = SL["Row"](M, f, k), place_counts("three", codes), [SL["shapes"](x) for x in codes], SL["short"], SL["sorting"]
    a, (nN, nR, nP), (tN, tR, tP) = s.a, [EG.CODES[x]["k"] for x in codes], [len(columns(EG.CODES[x])) for x in codes]
    top = pc["nonce"]["top"]; t0 = top + 1; fw, fy = t0 + pc["rounding"]["flag"], top + 4
    def batch(m, gates, gN, gD):
        gR, gW, gY = ceil(1536 * a / nR), ceil(26 * a / nP), ceil((15 * a + 17 * m) / nP)
        lay = [(sN["nonce"], gN, 0), (sN["flag"], 512 * a + 768 * m, top), (sR["rounding"], gR, t0), (sP["digit"], gD * k, 0), (sP["mask", "w"], gW, fw + sorting("w")[3]), (sP["mask", "y"], gY, fy + sorting("K")[3])]
        for x, times, at in (("w", a, fw), ("K", m, fy), ("F", a, fy)):
            h, rows, _, last = sorting(x); (n, J), kind = PARTS[x][:2], "w" if x == "w" else "y"; d = sum(EG.DIGITS[n])
            lay += [((h, rows), times, at), (sP["table", kind], times * J, at + last), (({(30, "open"): 12 - d}, 0), times * J, 0), (({(0, "open"): d}, 0), times * J, at + last)]
        per = Counter()
        for (by, _), times, at in lay:
            for (r, _), v in by.items(): per[r + (100 if r < -50 else at)] += times * v
        bits = sum(ceil(v / (8 * s.w)) * 8 * s.w for v in per.values())
        powers = a * (26 * 92 + 15 * 44) + m * 17 * 60; res = 10 * powers + 23 * 1536 * a
        ins = (23 * (tN * gN + tR * gR) + 10 * tP * (gD * k + gW + gY)) * k
        fx = s.fixed(sum(times * x[1] for x, times, _ in lay), ins + gates * 15360 * f, powers)
        up = (bits + res + 48 + ins / M) / 8 + gates * 4416 * (f + 1) / M + fx["up"]
        down = (k * (sum(per.values()) + res) + ins * (M - 1) / M) / 8 + gates * 4416 + fx["down"]
        made = k * (a - short(gN * nN, EG.KEEP_Q, 512 * a + 768 * m) - k * short(gD * nP, EG.KEEP_P, s.digits(m)))
        return up, down, made, fx["rounds"] + max(per)
    p, sums = s.after(), np.zeros(3)
    for m, share in SL["pool"](k, a, k)[0].items():
        gates, loN, loD = k * a * p["gates"] / p["a"], ceil((512 * a + 768 * m) / EG.KEEP_Q / nN), ceil(s.digits(m) / EG.KEEP_P / nP)
        each = lambda *g: (lambda x: x[0] / x[2])(batch(m, gates, *g))
        gN = min(range(loN, loN + 17), key=lambda g: each(g, loD + 12)); gD = min(range(loD, loD + 3), key=lambda g: each(gN, g))
        x = batch(m, gates, gN, gD); sums += share * np.array(x[:3])
    return dict(up=(sums[0] / sums[2] * p["a"] + p["up"]) / 1e3, down=(sums[1] / sums[2] * p["a"] + p["down"]) / 1e3, ahead=x[3])


key = lambda n: (n, MAT[n]["f"])
cell = lambda r: "%.1f; %.0f in %d" % (r["up"], r["down"], r["ahead"])
slots = dict(slots=9, approve=True)
SETS = (("5 of 9", 9, 4, mean, {}), ("7 of 13", 13, 6, mean, {}), ("9 of 17", 17, 8, mean, {}), ("13 of 25", 25, 12, mean, {}), ("8 among 25 on nine slots, lines at their mean", 25, 8, mean, slots),
        ("8 among 25 on nine slots, whole groups", 25, 8, lambda M, f, c: whole(M, f, 9, c), {}))
print("2. Controls of the counts")
same = lambda x, y: abs(x["up"] - y["up"]) + abs(x["down"] - y["down"]) + abs(x["ahead"] - y["ahead"]) < 1e-6
rows = [SE["row"](M, f, **o) for _, M, f, _, o in SETS[:5]] + [SL["Row"](25, 8, 9).later()]
check("on the printed codes the rows are those of both scripts: %s" % [cell(r) for r in rows], all(same(w(M, f, ((M, f),) * 3, **o), r) for (_, M, f, w, o), r in zip(SETS, rows)))
one = {(9, 4): "9,4:1,2,3", (17, 8): "17,8:1,3,4", (25, 12): "25,12:1,3,5", (25, 8): "25,8:1,2,4"}
check("chains with one output, of the shape of the printed codes, give the same rows", all(same(w(M, f, (key(one[M, f]),) * 3, **o), r) for (_, M, f, w, o), r in zip(SETS, rows) if (M, f) in one))
check("control: the chain with one output and six additions among 25 does not", not same(mean(25, 12, (key("25,12:1,4,6b"),) * 3), rows[3]))
print("3. kB sent; received in rounds of a batch: the chain on lines modulo q | on all lines, if Q+ admits it")
used = set()
for (name, M, f, w, o), r in zip(SETS, rows):
    fit = [c["name"] for c in CHAINS if c["f"] == f and c["M"] <= M]
    print("  ", name, "| printed codes", cell(r))
    for n in fit: print("      %-15s %s | %s" % (n, cell(w(M, f, (key(n), key(n), (M, f)), **o)), cell(w(M, f, (key(n),) * 3, **o)) if FITS[n] else "-"), flush=True)
    keys = [(M, f)] + [key(n) for n in fit]
    c = keys[:1] * 3
    for i in range(3): c[i] = min((x for x in keys if i < 2 or FITS.get(x[0], True)), key=lambda x: w(M, f, (*c[:i], x, *c[i + 1:]), **o)["up"])
    used |= {(x[0], i == 2) for i, x in enumerate(c) if x[0] in MAT}; x = w(M, f, tuple(c), **o)
    print("      least sent, use by use: %s, %.1f kB less, with %s for nonces, roundings and lines modulo p" % (cell(x), r["up"] - x["up"], [x[0] if x[0] in MAT else "printed" for x in c]), flush=True)
print("   13 of 25, on the chains of the runs")
for n in (c["name"] for c in FOUND): print("      %-15s %s | %s" % (n, cell(mean(25, 12, (key(n), key(n), (25, 12)))), cell(mean(25, 12, (key(n),) * 3)) if FITS[n] else "-"), flush=True)
used.add((min((c["name"] for c in FOUND), key=lambda n: mean(25, 12, (key(n), key(n), (25, 12)))["up"]), False))
print("4. The circuits on bits, by the tests of exact_seeds_gates.py")
rng = np.random.default_rng(2)
edge = np.unique(np.concatenate([np.arange(0, 150000, 37), np.arange(8100, 8300), np.arange(Q - 8300, Q - 8100), np.arange(Q - 300, Q), np.arange(300), np.arange(2**20 - 9000, 2**20 + 600, 7), np.arange(7 * 2**20 - 9000, 7 * 2**20 - 7000, 3), rng.integers(0, Q, 3000)]))
for n, modp in sorted(used):
    m = MAT[n]
    if modp: check(f"{n}: digits and masks of slots", GA["run_digit"](m, 5) + GA["run_slot"](m, "w") + GA["run_slot"](m, "y") == 0)
    else: check(f"{n}: rounding and nonce on {len(edge)} residues for each line", GA["run_rounding"](m, edge) + GA["run_nonce"](m, edge) == 0 and not old_counts(*key(n))["nonce"]["first"])
check("control: with the fault 'wrap' the rounding on a chain is wrong", GA["run_rounding"](MAT["13,6:3,7,10"], edge, "wrap") > 0)
sys.exit(1 if bad else 0)
