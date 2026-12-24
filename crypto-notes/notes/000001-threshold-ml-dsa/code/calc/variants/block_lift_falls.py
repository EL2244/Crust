#!/usr/bin/env python3
"""Figures of blocks under adaptive corruption (proofs/block-sessions-lifts.md, the section on falls).

Run: python3 block_lift_falls.py
Each column is one engine at its caps. The first is a control, which returns the figures of proofs/adaptive-moulin-unaided.md.
Planted changes must each fail a bound. Logarithms are base 2.
"""
import sys
from importlib import import_module
from math import comb
from pathlib import Path

import mpmath as mp

sys.path.insert(0, str(Path(__file__).absolute().parents[1] / "moulin"))
L2, constants, sm, weights, width = (getattr(import_module("engine_figures"), k) for k in ("L2", "constants", "sm", "weights", "width"))
module_constants = import_module("engine_modules").module_constants

F, two, n = mp.mpf, mp.mpf(2), 16384
E, M = constants(), module_constants()
P, p = E["P"], E["p"]
Q2, Q3 = p[0] * p[1] * p[2], p[1] * p[2]
QC, RUN, QS, QH = 2**22 + 1, two**64, two**60, two**180
law = lambda m, last=0: weights(m) + ([int(mp.floor(F(last) * weights(m)[-1]))] if last else [])
NOISE = width(law(16, 3)) / P
good = True


def ring(rows, pairs, ym, pm, lg):
    masks = 6144 + 4 * n + 2 * 5376 + 6144 + 2 * n
    chains = [(rows * n, law(16, 3)), (pairs * n, pm), (256, ym), (256, law(5, 3)), (256, law(6)), (24, lg), (2 * n, law(13, 3)), (2 * n, law(15, 2)), (masks, law(3))]
    groups = [(rows * n, NOISE, "0.0363", 3), (4 * n, "4.2", "0.0073", 4), (45056, "4.2", "0.0039", 2), (43520, "4.2", "0.0035", 1)]
    hints = 256 + pairs * n + 24 + 6 * n + 256 + 256 + 45056 + 43520
    return dict(small=8 * n + 2 * (6144 + 5376), chains=chains, groups=groups, hints=hints, lists=3, tails=two ** F("-161.8"), trap_rows=32,
                trap_draws=two ** F("25.9"), lattice=2 * (1 + 2), normals=(rows + pairs) * n, modules=False)


def modules(rows, pairs, ym):
    d, tri, packed = 256, 2080, 8256
    sk, rest, wk, e6 = 64 * d, 8 * (8 * 128 * d + 8 * 129 * d), 128 * d, 2752 * d
    g3, g4 = 45056, 2 * (n + 128 * 78)
    masks = packed * d + g3 + g4 + wk + e6
    chains = [(rows * n, law(16, 3)), (pairs * n, law(45)), (256, ym), (256, law(6)), (24, law(51)), (masks, law(3)), (16 * 256, law(*M["ym"]["block"]))]
    chains += [(256, law(*M["ym"][k])) for k in ("sk", "wk", "e6")] + [(tri * d, law(*M[k])) for k in ("kd", "kd2", "drl", "drf")]
    groups = [(rows * n, NOISE, "0.0363", 3), (sk, "4.2", "0.0079", 6), (rest, "4.2", "0.0069", 4), (g3, "4.2", "0.0039", 2), (g4, "4.2", "0.0035", 1), (wk + e6, "4.2", "0.0061", 2)]
    return dict(small=sk + rest + g3 + g4 + wk + e6, chains=chains, groups=groups, hints=256 * 21 + pairs * n + 24 + 4 * tri * d + masks, lists=21,
                tails=two ** F("-151.9"), trap_rows=128, trap_draws=two ** F("27.7"), lattice=2 * (1 + 2 + 64 + 64 + 1), normals=(rows + pairs) * n, modules=True)


def figures(c, big=100, passes=2):
    """The terms of one run in the chain there and back."""
    draws, adds = sum(k * len(w) for k, w in c["chains"]), sum(k * (len(w) - 1) for k, w in c["chains"])
    out = dict(draws=draws, adds=adds)
    out["T"] = c["small"] * two ** F("-100.48") + draws * two ** F("-104.04")
    # One addition, both ways: the worst width of the completed square over all chains.
    s3 = min(F("13.2") * mp.sqrt(F(sum(a * a for a in w[:i])) / sum(a * a for a in w[:i + 1])) for _, w in c["chains"] for i in range(1, len(w)))
    out["add"] = max(sm(s3), (1 + sm(F("13.2"))) ** 2 / (1 - sm(s3)) - 1)
    out["C"] = adds * max(out["add"], two ** F("-104.62"))
    up = down = 0
    for size, sigma, spent, _ in c["groups"]:
        s0 = 1 / mp.sqrt(F(sigma) ** -2 + F(spent))
        sf = mp.sqrt(s0**2 - F("10.24"))
        sx = F("3.2") * sf / s0
        up += size * mp.log((1 + sm(F("3.2"))) * (1 + sm(sf)) / ((1 - sm(s0)) * (1 - sm(sx))))
        down += size * mp.log((1 + sm(sx)) * (1 + sm(s0)) / (1 - sm(sf)))
    up += c["hints"] * mp.log(1 + sm(F("2.5")))
    down += c["hints"] * mp.log((1 + sm(F("2.5"))) / (1 - sm(F("2.5"))))
    out["H"] = max(up, down)
    out["iota"] = out["T"] + passes * out["C"] + 2 * out["H"]
    out["long"] = 128 * c["small"] * 2 * mp.e ** (-F(big) ** 2 / (2 * F("4.2") ** 2))
    out["cap"] = 128 * (QC + 1) * c["trap_rows"] // 32 * two**-294
    own = sum((3 + k) * size for size, _, _, k in c["groups"]) + 2 * c["hints"]
    hops = 128 * (QC + 1) * 2 * (2 * c["trap_rows"] + 1) + c["lattice"]
    out["hops"], out["changed"] = hops, (QC + 1) * c["trap_draws"] + own
    out["finite"] = (c["small"] + draws + hops * out["changed"]) * two**-400
    eps = F(1) / (comb(128, 32) * 2**32) + c["lists"] * two ** F("-136.66") + 3 * F(p[2]) ** -4 + F(P) ** -3
    out["ends"] = eps + 2 * c["tails"] + out["cap"] + out["long"] + out["finite"] + 4 * QH * two**-512 + RUN * two**-511 + two**-329
    ln = lambda pb: 128 * mp.sqrt(pb) / 5
    # The bits of room in each inequality of the reading: two at the first level, and three at the second level on modules.
    bits = lambda size, modulus: L2(F(modulus) / 2 / size)
    first = [bits((E["cap"] + 1) * ln(E["pb"][2]) + 128 * big, E["Theta"]),
             bits(E["Theta"] * (ln(M["pb"]["wk"] if c["modules"] else E["pb"][1]) + 128 * big + F(1) / 2), Q3)]
    second = []
    if c["modules"]:
        pb, B, T2 = M["pb"], M["base"], M["Theta2"]
        entry = max(ln(pb["sk"]), ln(pb["block"])) + 128 * big
        second = [bits(ln(pb["e6"]) + 128 * (big + 2**13), T2), bits(entry, B), bits(T2 * ((1 + B + B * B) * entry + F(1) / 2), Q2)]
    out["first"], out["least"] = min(first), min(first + second)
    out["room"] = out["least"] > 0 and big <= E["bz"]
    return out


def check(name, ok):
    global good
    good &= bool(ok)
    print("  ok  " if ok else "  FAIL", name)


WIDE = law(22, F(3) / 5)
COLUMNS = (("control, batch of 32 on the ring", ring(176, 192, law(21, 4), law(45), law(51)), ("-76.51", "-77.15", "-83.5", "-75.3", "-130.6")),
           ("row 0", ring(656, 728, WIDE, law(45, 2), law(51, 3)), ("-74.58", "-75.21", "-83.5", "-73.3", "-130.6")),
           ("row 1", ring(648, 728, WIDE, law(45, 2), law(51, 3)), ("-74.58", "-75.22", "-83.5", "-73.3", "-130.6")),
           ("row 3", modules(648, 728, WIDE), ("-74.43", "-75.18", "-78.6", "-73.2", "-130.3")),
           ("modules, sessions of up to 32", modules(176, 192, law(21, 4)), ("-75.91", "-76.91", "-78.6", "-74.6", "-130.3")))

for name, c, (t, ch, h, iota, ends) in COLUMNS:
    f = figures(c)
    print("%s: %s small values, %s table draws, %s additions" % (name, format(c["small"], ","), format(f["draws"], ","), format(f["adds"], ",")))
    for key, bound in (("T", t), ("C", ch), ("H", h), ("ends", ends)):
        check("%s %s < %s" % (key, mp.nstr(L2(f[key]), 7), bound), L2(f[key]) < F(bound))
    printed = two ** F(t) + 2 * two ** F(ch) + 2 * two ** F(h)
    check("T + 2C + 2H on the printed bounds %s < %s; factor at 2^64 runs %s" % (mp.nstr(L2(printed), 7), iota, mp.nstr(mp.e ** (RUN * two ** F(iota)), 6)), L2(printed) < F(iota))
    check("one addition, both ways, %s < -104.62" % mp.nstr(L2(f["add"]), 8), L2(f["add"]) < F("-104.62"))
    check("the reading keeps its room with small values up to 100" + (" (least room %s > 0.32 bit)" % mp.nstr(f["least"], 4) if c["modules"] else ""),
          f["room"] and (f["least"] > F("0.32") or not c["modules"]))
    check("a small value beyond 100: %s; the cap on trapdoors: %s" % (mp.nstr(L2(f["long"]), 5), mp.nstr(L2(f["cap"]), 5)), L2(f["long"]) < (-378 if c["modules"] else -383) and L2(f["cap"]) < (-262.9 if c["modules"] else -264.9))
    check("hops %s, draws in a hop %s, finite samplers %s < -300" % tuple(mp.nstr(L2(f[k]), 5) for k in ("hops", "changed", "finite")),
          f["hops"] < two ** (39 if c["modules"] else 37) and f["changed"] < two ** (50 if c["modules"] else 48) and f["finite"] < two**-300 and c["normals"] <= 2**26)
    escrow = 256 * (QC + 1) * RUN * (2 * c["trap_rows"] + 1) + 128 * c["trap_rows"] * (QC + 1)
    stat = RUN * two ** F(ends) + (QS + 3 * RUN) * F(P) ** -3 + QH * two**-505 + two**-271 + two ** F("-127.9")
    stat *= mp.e ** (RUN * two ** F(iota))
    check("one key, no advantage, below " + ("-65.1" if c["modules"] else "-65.3"), L2(stat) < F("-65.1" if c["modules"] else "-65.3"))
    print("  factors in bits: large instance %s (%d a run), escrow %s; one key, no advantage: %s" % (mp.nstr(L2(c["lattice"] * RUN), 4), c["lattice"], mp.nstr(L2(escrow), 5), mp.nstr(L2(stat), 5)))

print("Controls on printed counts")
f = [figures(c) for _, c, _ in COLUMNS]
check("the ring's draws and additions", (f[0]["draws"], f[0]["adds"]) == (191935688, 185718704))
check("row 0", (f[1]["draws"], f[1]["adds"]) == (732739040, 709875912))
check("row 3", (f[3]["draws"], f[3]["adds"], COLUMNS[3][1]["small"]) == (755928776, 728300464, 5062144))
check("modules", (f[4]["draws"], f[4]["adds"]) == (229281224, 218167984))

print("Plants, each of which must fail")
row0, row3 = COLUMNS[1][1], COLUMNS[3][1]
check("three passes over the chains pass -73.3 in row 0", L2(figures(row0, passes=3)["iota"]) > F("-73.3"))
check("the last weight 12 a_21 passes the bound on one addition", L2(figures(ring(656, 728, law(21, 12), law(45, 2), law(51, 3)))["add"]) > F("-104.62"))
check("row 0 passes the exponent of a batch", L2(f[1]["iota"]) > F("-75.3"))
check("row 3 passes the ring's bound on hints, hops and ends", L2(f[3]["H"]) > F("-83.5") and f[3]["hops"] > two**37 and L2(f[3]["ends"]) > F("-130.6"))
far = figures(row3, big=2**18)
check("small values up to 2^18 leave the second level no room: %s bit, beside %s at the first level" % (mp.nstr(far["least"], 4), mp.nstr(far["first"], 4)), far["least"] < 0 < far["first"])
check("1,200 pairs pass -73.2 in row 3", L2(figures(modules(648, 1200, WIDE))["iota"]) > F("-73.2"))

print("The coin: 128 openings under one identifier cost 2^%s at the caps" % mp.nstr(L2(128 * QH * two**-512), 4))
print("Losses against the static bound on blocks, at equal numbers of sessions with T signers, in bits")
for T, N in ((2, 3), (3, 5), (7, 10), (17, 25), (67, 100)):
    stat = lambda e0, e1: L2(T * (two ** F(e1) + 3 * F(P) ** -3) / (two ** F(e0) + 2 * F(P) ** -3))
    print("  %d of %d: ring-LWE %s, rank 64 %s, statistical %s (ring) and %s (row 3), blocks under the cap %s, a guess of the set %s" % (
        T, N, *(mp.nstr(x, 3) for x in (L2(F(6 * T) / 5), L2(F(264 * T) / 263), stat("-130.7", "-130.6"), stat("-130.3", "-130.3"), L2(T), L2(sum(comb(N, j) for j in range(T)))))))
print("  escrow at the caps: ring %s, row 3 %s" % tuple(mp.nstr(L2((256 * (QC + 1) * (2 * r + 1) + 128 * r * (QC + 1) / RUN) / (256 * QC + 128 * r * (QC + 1) / RUN)), 3) for r in (32, 128)))
print("The signing layer at 2^52 sessions with 17 coins each, on the second row of Table 1 on lines")
nb = 17 * two**52
fac, add = mp.e ** ((nb * 45 * two**-55 + QS * 275 * two**-67) / 672), nb * 29 * two**-192
x = two**-128
loss = L2((F("1.16") * x ** (F(671) / 672) + two**-131) / (F("1.040") * x ** (F(1679) / 1680) + two**-130))
check("factor %s < 1.16, added term %s < -131, loss at 2^-128 %s < 0.3 bit" % (mp.nstr(fac, 5), mp.nstr(L2(add), 6), mp.nstr(loss, 3)), fac < F("1.16") and add < two**-131 and loss < F("0.3"))
check("planted: 2^55 sessions pass this factor", mp.e ** ((8 * nb * 45 * two**-55) / 672) > F("1.16"))
print("pass" if good else "FAIL")
sys.exit(0 if good else 1)
