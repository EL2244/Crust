#!/usr/bin/env python3
"""Further figures of proofs/glaze-lasting-quantum-keys.md (GK), glaze-lasting-repeats.md (RP) and glaze-lasting-samples.md (SA).
Run: python3 glaze_lasting_b.py   (from code/calc/terms; needs mpmath; a few seconds)

The bound of GK, as terms and as an entry, is that of ../variants/glaze_lasting_quantum_keys.py. Margins come from ../margins/_margins.py on the
stored prices, so no lattice instance is priced here. Logarithms are base 2. Void points are rounded down and errors up. A line ends in ok if the page's figure is met.
"""
import importlib
import os
import sys
from fractions import Fraction
from math import ceil, comb, floor, log2

import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [os.path.join(HERE, "..", "variants"), os.path.join(HERE, "..", "margins")]
gk, margins = importlib.import_module("glaze_lasting_quantum_keys"), importlib.import_module("_margins")
up, down = gk.up, gk.down
failed = []


def show(label, got, page):
    failed.extend([] if got == page else [label])
    print("   %s: %s  %s" % (label, got, "ok" if got == page else "FAIL, the page has " + page))


data = os.path.join(HERE, "..", "margins", "_data")
instances, designs = margins.load([os.path.join(data, f) for f in ("yardstick.json", "hidden.json", "rime-gyre.json", "short-keys.json", "aggregates-seeds.json", "explored.json", "further.json")])
pricers = {name: margins.Pricer(instances, designs, m) for name, m in margins.models().items()}
entry = gk.entry()
fill = lambda items, c: [dict(t, instance=t["instance"].format(**c)) for t in items]
ours = {c["row"]: dict(entry, setting=c, terms=fill(entry["terms"], c), fixed_work=fill(entry["fixed_work"], c)) for c in entry["cells"]}
run = lambda d, **k: margins.row(d, pricers, k, parts=False)
pair = lambda x: "%+.1f; %+.1f" % (x["q40"]["margin"], x["q64"]["margin"])

print("1. GK, after Table 4: void points of the plain sums on row 142")


def void_at_full_depth(**k):
    lo, hi = 0.0, 200.0
    for _ in range(50):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if gk.terms(gk.two(mid), gk.two(mid), **k)["all"] < 1 else (lo, mid)
    return "2^%.1f" % down(lo)


show("the estimate D Q 2^-225 reaches 1 at D = Q", "2^%.1f" % (225 / 2), "2^112.5")
show("D = Q, wide and named", "; ".join(void_at_full_depth(wide=w) for w in (True, False)), "2^113.6; 2^95.1")
show("D = Q, wide and named, with the guess of 16 among 25", "; ".join(void_at_full_depth(wide=w, guess=comb(25, 16)) for w in (True, False)), "2^103.1; 2^84.6")
show("wide with the shorter proofs alone, D = 2^64", "2^%.1f" % down(gk.void(64, change=dict(errors=gk.errors(False, False)))), "2^126.3")

print("2. GK, terms independent of queries on row 142, wide, plain, one set-up")
online = lambda **k: "2^%.1f" % up(run(ours[142], **k)["q64"]["online"])
show("control, R = 1, as glaze_lasting_quantum_keys.out prints it", online(), "2^-65.4")
show("R = 2^10; R = 2^20; the guess", "; ".join((online(G=10), online(G=20), online(fall=1))), "2^-55.4; 2^-45.4; 2^-44.4")

print("3. GK, margins against runs of key generation, wide, one set-up, depths 2^40; 2^64")
least = lambda r, toss: min(v["margin"] for row in (141, 142, 147) for v in run(ours[row], toss=toss, G=log2(r)).values())
for toss, name, page in ((0, "plain", 23), (1, "tossed", 29)):
    show("%s, rows 141, 142 and 147: all margins at zero or above at R = %d; at R = %d" % (name, page, page + 1), "%s; %s" % tuple(least(r, toss) >= 0 for r in (page, page + 1)), "True; False")
show("plain, row 142, R = 2^10", pair(run(ours[142], G=10)), "+2.9; -5.4")
show("plain, row 142, R = 2^20", pair(run(ours[142], G=20)), "-7.1; -15.4")

print("4. GK, the list of challenge vectors read by a plain circuit (Lemma 2 of proofs/aggregate-quantum.md)")
p, v = 70, 32 * 256 * 132  # 2^70 samples (Theorem 2 of GK); a vector has 8,192 numbers of 132 bits (the instance in margins/tables.out)


def read(b0):
    t0 = 102 * (b0 + 2) + 19 * (b0 + v + 2)
    t1 = (p + 2) * t0 + 130 * (v + 2) + 2 * b0
    return log2(t1), log2(2 * t1 + p * (p + 3) * t0 // 2 + 212 * b0 + 8 * v)


t1, t2 = read(528)
show("bits in the list", "2^%.0f" % (p + log2(v)), "2^90")
for b0 in (256, 528, 4688):
    show("keys of %d bits: gates for each layer; for each query" % b0, "2^%.1f; 2^%.1f" % (p + read(b0)[0], read(b0)[1]), "2^100.6; 2^35.7")
line = next(x for x in open(os.path.join(data, "..", "tables.out"), encoding="utf-8") if x.startswith("| Glaze's lasting engine key, late check |"))
price = pricers["q40"].m.price(instances["mlwe-glaze-lasting-late"])
show("stored price of the engine key, against margins/tables.out", "%.1f" % price, line.split("|")[7].strip())
layers = [pricers[n].m.depth for n in ("q40", "q64")]
show("layers at the two depths", "2^%d; 2^%d" % tuple(layers), "2^30; 2^54")
show("the term of the engine key at all layers and the cap on runs, rounded down", "; ".join("2^%.1f" % down(p + t1 + d - price) for d in layers), "2^-74.2; 2^-50.2")
charge = "log2(1 + 2**(%.4f + Qe + 6 + D - Qh - 21) + 2**(%.4f - 21))" % (t1, t2)  # 2^6 samples a run, 2^21 gates a call
charged = dict(ours[142], terms=[dict(t, runs=charge) if t["instance"] == "mlwe-glaze-lasting-late" else t for t in ours[142]["terms"]])
show("control, wide margins on row 142 with no charge", pair(run(ours[142])), "+12.9; +4.6")
for toss, name in ((0, "plain"), (1, "tossed")):
    show("wide margins on row 142 with this charge alone, %s" % name, pair(run(charged, toss=toss)), "-32.7; -54.8")

print("5. RP, after Theorem 1: eps_call + eps_0 beside B_0 (Table 2 of proofs/glaze-lasting-bound.md), at most 2^64 runs")
two = lambda e: Fraction(2) ** e
q, r = two(128), two(64)
added = q * q * two(-513) + q * two(-254) + 3 * q * q * two(-512) + r * r * two(-256) + r * q * two(-508)
show("the sum but for 2 PRF at Q_h = 2^128, 2^%.1f, lies under 2^-125" % up(log2(added)), str(added < two(-125)), "True")
gaps = (-192.6 - log2(two(-254) + two(-255) + r * two(-508)), -383 - log2(two(-513) + 3 * two(-512)), -131.2 - log2(r * two(-256)))
show("bits of Q_h 2^-192.6, 2 Q_h^2 2^-384 and Q_run 2^-131.2 over the added terms of their form (%s) pass 60" % ", ".join("%.1f" % down(g) for g in gaps), str(min(gaps) > 60), "True")

print("6. SA, section 7: what the solver for MLWE_own keeps at a first query, at one gate a bit and 2^18 gates a call")
bits = int(mp.ceil(mp.log(gk.P * gk.Q0, 2)))  # Q_2 = P Q
show("bits of a number modulo Q_2; of a ring element; kB of 40 elements", "%d; %s; %.0f" % (bits, format(256 * bits, ","), 40 * 256 * bits / 8e3), "176; 45,056; 225")
show("bits in gates for a whole sample, %.2f, to the nearest bit" % log2(1 + 40 * 256 * bits / 2**18), "%.0f" % log2(1 + 40 * 256 * bits / 2**18), "3")
one = [log2(1 + x / 2**18) for x in (256 * bits, ceil(256 / 6) * 136 * 8)]  # six numbers to a block of 136 bytes
show("for one entry, %.2f, or %.2f with the unread bytes of its blocks, under 0.3" % tuple(one), str(max(one) < 0.3), "True")
print("FAIL " + ", ".join(failed) if failed else "all checks hold")
sys.exit(1 if failed else 0)
