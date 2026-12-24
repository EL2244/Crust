"""Refused keys, the room of a deal and searches for offsets on the rows of Table A3 in proofs/rime-earned-properties.md.

Run: python3 earned_adaptive_refusals.py   (under a minute)
Rows are the stored ones of earned_adaptive_nearer.py, earned_nearer_costs.py and earned_nearer_menus.py. Refusals are union bounds over the rests of all 25 parties, for normal
rests in the model of the sampled check, and no rates of a run. The price 227.0 is that of proofs/glaze-narrower-key.md, Table 3, and the level 203.8 that of security/margins.md, Table 1.
"""
import json
import sys
from math import comb, sqrt

import earned_adaptive_nearer as A
from _rime_capped import all_pass

NC, EM, X, checks = A.NC, A.EM, A.X, []
RESTS, ROOM, TAIL, PAID = 25*comb(24, 16), 1.5, 2.0**-31, .98      # rests; room for the spread, as in price(); chance of each test of (E3), as in bounds(); what read() pays for (E3)
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)
def passes(r, dz=0.0): return all_pass(r["z"] + dz, sqrt(2*(r["w1"]**2/1792 + (1 - r["w1"])**2*r["rows"]/256)), .28*r["sd"], ROOM, RESTS)
if __name__ == "__main__":
    S, T, M = (json.loads(x.STORE.read_text()) for x in (A, NC, EM)); shapes = ((6, 0), (9, 0), (6, 1e6), (9, 1e7))
    cols = {"0.7 bit lost": [S[NC.name((.7, *x))] for x in shapes] + [S[EM.name(((6, "17"), 17, "none", "0.5", "room"))]],
            "2.0 bits lost": [S[NC.name((2.0, *x))] for x in shapes] + [S[EM.name(((6, "17"), 17, "none", "0.5", "two"))]],
            "static": [T[NC.name((45, "level", *x))] for x in shapes] + [M[EM.name(((6, "17"), 17, "none", "0.45", "level"))]]}
    e3 = 2*RESTS*TAIL; print("1. (E3) refuses at most %.4f of keys, and the rows pay for %.2f" % (e3, 1 - PAID))
    print("   column | on sixes and nines with a check: kB sent; the sampled check passes; refused with (E3) as counted; as the rows pay")
    for c, rows in cols.items(): print("   %s | %s" % (c, " | ".join("%.0f; %.4f; %.3f; %.3f" % (r["kB"], passes(r), 1 - passes(r)*(1 - e3), 1 - passes(r)*PAID) for r in rows[2:4])))
    check("the stored chances of a pass are found again within 10^-4, and (E3) lies under what the rows pay", all(abs(passes(r) - r["pp"]) < 1e-4 for rows in cols.values() for r in rows[2:4]) and e3 < 1 - PAID)
    low = [passes(rows[2], -.25) for rows in cols.values()]; check("control seen to fail: with the test of norms a quarter of a deviation lower the check passes with %.2f, %.2f and %.2f" % tuple(low), all(x < rows[2]["pp"] - .1 for x, rows in zip(low, cols.values())))
    print("2. the second column after 16 falls: bits of room | the least chance of a pass at which a deal keeps the level, at the price less 0.2, 0.1, 0 and plus 0.1 bit")
    for r in cols["2.0 bits lost"][2:4]:
        room = X.PRICE - NC.read(r)["mlwe"] - A.GUESS - A.LEVEL; print("   groups of %d | %.3f | %s" % (r["h"], room, ", ".join("%.3f" % (passes(r)*PAID*2**-(room + d)) for d in (-.2, -.1, 0, .1))))
    print("3. attempts, each with one search among 2^22 offsets, for a signature of 17 signers: no check on sixes, nines; a check on sixes, nines; the menu")
    for c, rows in cols.items(): print("   %s | %s" % (c, ", ".join("%.0f kB: %.1f" % (r["kB"], r["attempts"]) for r in rows)))
    print("%d of %d checks hold" % (sum(checks), len(checks))); sys.exit(0 if all(checks) else 1)
