"""Lines, aborts and kits for exact weights on all challenges.

Run: python3 pooled_mirror_line.py   (about ten minutes)
R0 is the least length at which the mean lack is under 2^-73 in the worse of the two models of _pooled_pick.py, before zones and gaps. Wrap is read at 1.93 or 3.9 times R0/0.98.
Controls: with the pick's factor, margin and bound, and no low part, the one on spheres returns spread(v, K, 0); the lack at 0.9 R0 is far larger; a step of ln 2/16 lengthens the line."""
import numpy as np
from _pooled_exact import *

ok = True
levers.setting(6, 5.4, True, 4)
seen = pp.spread(0.043, 16, 0)[0]
mine = line(0.043, 16, 4, 0, pp.OVER, 4.1 * 1.12 * seen / 2 ** 14, 74)[0]
ok = ok and abs(mine / seen - 1) < 0.015
print("control: %.1f for the pick's %.1f at D = 0" % (mine, seen))
print("1. v, K, best 1/rank: R0 (two models); K/R0; log2 of Wrap on a circle of 4R or 8R; the envelope's R and a0 at D = 4 and D = 2")
for name, v, K, rank, circle, env in (("87 narrower", .043, 6, 4, 8, 0), ("87 narrower", .043, 20, 4, 4, 0), ("87 narrower", .043, 24, 2, 4, 0), ("87 narrower, triples", .062, 8, 4, 8, 0), ("87 narrower, triples", .062, 12, 4, 8, 0), ("87 narrower, triples", .062, 24, 2, 4, 0), ("87", .093, 12, 4, 8, 0), ("87", .093, 24, 2, 8, 0), ("65, 7 of 10", .054, 8, 4, 8, 0), ("65, 7 of 10", .054, 12, 4, 4, 0), ("87 narrower", .043, 8, 4, 4, 1), ("87 narrower", .043, 12, 4, 4, 0), ("87 narrower", .043, 16, 4, 4, 1), ("87 narrower", .043, 32, 2, 4, 1),
                                      ("87 narrower, triples", .062, 16, 4, 4, 1), ("87", .093, 16, 4, 8, 0), ("87", .093, 32, 2, 8, 1), ("65, 7 of 10", .054, 16, 2, 4, 1)):
    r = line(v, K, rank); R = max(r); w = wrap(v, K, rank, R / 0.98, 1.93 if circle == 4 else 3.9)
    ok = ok and w < -141
    more = "; " + ", ".join("%.1f and %.3f" % levers.room(v, K, D, 6, 5.4, True, rank)[:2] for D in (4, 2)) if env else ""
    print("  %s, %.3f, %d, %d: %.1f (%.1f, %.1f); %.2f; %.0f on %dR%s" % (name, v, K, rank, R, *r, K / R, w, circle, more), flush=True)
levers.setting(6, 5.4, True, 4)
R = max(line(.043, 8, 4)); far = max((float(np.log2(excess(y, t)[np.searchsorted(y, .9 * R)] / R)), float(np.log2(t[np.searchsorted(y, .95 * R):].sum()))) for y, t, _, _ in sums(.043, 8, 1.5 * R, VD, OVER))
coarse = max(line(.043, 8, 4, 4 * VD, 1.023))
ok = ok and far[0] > -66 and coarse > 1.07 * R and wrap(.093, 16, 4, 41.4, 1.93) > -120
print("control: at K 8 the lack at 0.9 R0 is 2^%.0f, and S_K passes 0.95 R0 with chance 2^%.0f; a step of ln 2/16 gives R0 %.1f; the narrow key wraps on 4R" % (*far, coarse))


CT, PAIR, OPEN = 17, 0.51, 9      # bytes sent with carries alone: slot of a ciphertext, slot of a pair, and an opened square, tie, input or later opening
TABLE = "a0a1 a2a3 a0a2 a0a3 a1a2 a1a3 c1a2 c1a3 c2a0 c2a1 c1c2 f1a4"
KITS = {"exp, circle 16 ln 2": ("a0 a1 a2 a3 a4 b0 b1 t0 t1", "c1 c2 f1 v0 g1 v1 sg z0 z1 z2 z3", 0, 1, TABLE + " b0b1 v0g1 v1sg z0t0 z0t1 z1t1", 14, 1),
        "exp, circle 32 ln 2": ("a0 a1 a2 a3 a4 b0 b1 b2 b3 t0", "c1 c2 f1 v0 g1 v1 g2 v2 sg z0 z1", 0, 1, TABLE + " b0b1 b2b3 v0g1 v1g2 v2sg z0t0", 13, 1),
        "score, one round": ("", "h2 h3 h4", 2, 0, "r0r0 h2r0 r0rv h3r0 h2rv", 5, 2),
        "score, one round, with the sign": ("", "sg h1 h2 h3 h4", 2, 0, "sgr0 sgrv h1r0 h1rv h2r0 h2rv h3r0", 6, 2)}
print("2. Kits: signs, carriers (ties), fresh masks, inputs, pairs that a tie reads, pairs with keys, openings after the message; norm; bytes sent")
for name, (signs, carriers, fresh, inputs, pairs, macs, online) in KITS.items():
    s, c, p = signs.split(), carriers.split(), [(x[:2], x[2:]) for x in pairs.split()]
    at = {x: i for i, x in enumerate(dict.fromkeys(s + c + [x for y in p for x in y]))}; B = np.zeros((len(at), len(at)))
    for x, y in p + [(x, x) for x in s]:
        B[at[x], at[y]] += 1; B[at[y], at[x]] += 1
    norm = np.abs(np.linalg.eigvalsh(B)).max(); ok = ok and norm < 6.5
    print("  %s: %d, %d, %d, %d, %d, %d, %d; %.2f; %.0f B" % (name, len(s), len(c), fresh, inputs, len(p), 2 * macs, online, norm,
          CT * (len(s) + len(c) + fresh + inputs) + PAIR * (len(s) + len(p) + 2 * macs) + OPEN * (len(s) + len(c) + inputs + online)))
print("ok" if ok else "FAIL")
raise SystemExit(0 if ok else 1)
