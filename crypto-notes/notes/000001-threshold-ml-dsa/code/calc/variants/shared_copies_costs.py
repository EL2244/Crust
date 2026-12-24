"""Costs and terms of proofs/resets-glaze.md: Pingo with bound pools, in the session model of pingo_costs.py.

Run: python3 shared_copies_costs.py   (under a minute)
Control: with no added byte and the counts of the plain form, the model returns that form's printed rows and terms.
"""
import json
from math import log2
from pathlib import Path

import _pingo as model
from _pingo import at_rounds, other, schedules

ROWS = [dict(t=int(t), n=int(n), active=int(a), f=(int(t) - 1) // 2, top=v[1], chain=v[2], passes=model.HINTS(v[4]) * model.z_rate(model.PS, v[3]) - model._fit.MARGIN)
        for k, v in json.loads((Path(__file__).parent / "_pingo_rows.json").read_text()).items() for kind, t, n, a in [k.split()] if kind == "ramp"]
plain = model.prices


def bound(signers, f, active, n, K, load=None):
    """Gates from all at Reveal with their sum at Score, passes from all at Prove, and the own salt at Answer."""
    up, down, few = plain(signers, f, active, n, K, load)
    share = load or active / signers
    toward = share * (active - 1) + (1 - share) * active  # values of 32 bytes, one for each other active signer
    up = [up[0], up[1] + 0.032 * toward, up[2] + 0.032 * (toward - (1 - share) * (f + 1))]
    down = [down[0], down[1] + share * 0.032 + (1 - share) * 0.004, down[2] + share * 0.032]
    return up, down, few


def price(r, prices):
    model.prices = prices
    points = schedules(r["t"], r["f"], r["active"], r["top"], r["passes"], r["chain"])
    return at_rounds(points, 5), other(points, 5, 3)


print("1. kB per signer and signature at five rounds with spare commitments ready, sent; received: plain | bound | added, sent in percent | key generation, bytes added: sent; received")
PRINTED = {(5, 5, 3): 9.5, (7, 10, 4): 13.7, (9, 13, 7): 17.7, (13, 19, 13): 26.1, (17, 25, 17): 35.7}
for r in ROWS:
    (a, b), (c, d), n = price(r, plain), price(r, bound), r["n"]
    print(f"   {r['t']} of {n}, {r['active']} active: {a:.1f}; {b:.1f} | {c:.1f}; {d:.1f} | {100 * (c / a - 1):.1f} | {32 * (n - 1)}; 32")
    key = r["t"], n, r["active"]
    assert key not in PRINTED or abs(a - PRINTED[key]) < 0.06
    assert c > a

print("2. log2 of the factors of Q_h and Q_h^2 for one key: plain, then bound")
two = lambda e: 2.0**e
check = 2 * two(-253) + 2 * two(-256) + 2 * two(-384) + two(-429)
coin, run = two(-252), two(-256) + two(-254.9)
print(f"   check {log2(check):.2f}, {log2(check + two(-255)):.2f}")
assert -251.9 < log2(check) <= -251.8 and log2(check + two(-255)) <= -251.6
for parties in (5, 10, 25):
    old, new = check + coin + run + two(-255), check + two(-255) + coin + two(-255) + parties * two(-256)
    print(f"   all terms in Q_h at N = {parties}: {log2(old):.2f}, {log2(new):.2f}")
    assert log2(old) <= -250.6
old, new = 3 * two(-513) + two(-511) + two(-512), 3 * two(-513) + 5 * two(-513) + two(-512) + two(-511)
print(f"   all terms in Q_h^2: {log2(old):.2f}, {log2(new):.2f}")
print("3. one leaf mask for each attempt in place of passes: mask pieces that a signer expands per signature, over those of the plain form")


def pieces(each):
    def prices(signers, f, active, n, K, load=None):
        share = active / signers
        call = share * 72 + (active - share) * 330 * (signers - 1 - f) / (signers - 1)
        return plain(signers, f, active, n, K, load)[0], [share * 258 * each, call, share * 258 * (1 - each)], 0
    return prices


for r in ROWS:
    ratio = price(r, pieces(1))[1] / price(r, pieces(0))[1]
    print(f"   {r['t']} of {r['n']}, {r['active']} active: {ratio:.2f}")
    assert ratio > 1
