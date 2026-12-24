"""Band opening on helpers (ideas/test-opened/stored-value-band.md): rates, bytes and rounds per signature.

Run:  python3 stored_value_band_costs.py

Steady state, batches of 32 attempts, one attempt at a time. Three helpers are counted message by message. Larger committees take
the preprocessing of an engine and add the new hand-off, so those rows are estimates. The controls return the printed
prices of Nunatak by three helpers and of helped Gyre with band opening.
"""
import sys

import numpy as np
from scipy.stats import binom

import _helped_gyre_rows as HG
import _plain_cores as plain
from _cores import Engine
from _stored_value_band import *

E, FE, PROOFS, bad = 23 / 8, 11 * 23 / 8, (260 + 2 * 232) * 32, []               # bytes of a residue and of an element of F; the three proofs of a batch
FILTER = {1: (51500, 102, 3, 1), 2: (74000, 126, 3, 2)}            # the low part in pools of four, and an estimate for both sides
adder = lambda b, top: (4 * b - 6 + 3 * top) / 8                  # bytes for one place, over all three helpers


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds:
        bad.append(name)


def low_part(cut, samples=400):
    """Over sampled t0 and c: the share of passing windows with at most 55 possible hints, and the mean and deviation of the band."""
    r, n, keep, size = np.random.default_rng(3), window(np.array(0), "w")[1], [], []
    for _ in range(samples):
        e = centre(mul(sample_in_ball(r.bytes(48)), r.integers(-4095, 4097, (K, 256)))).reshape(-1)
        lo, hi = cut + 16 * BETA, Q - cut - 16 * BETA
        up, down = 16 * (G2 - e + 1) + 8 * G - 8, 16 * (-G2 - e) + 8 * G + 37      # from up on, or up to down, a value may hint
        pr = (np.clip(hi - up, 0, None) + np.clip(down - lo + 1, 0, None)) / (hi - lo)
        law = np.zeros(56)
        law[0] = 1
        for p in pr[pr > 0]:
            law[1:], law[0] = law[1:] * (1 - p) + law[:-1] * p, law[0] * (1 - p)
        gap = np.where(e > 0, hi - up, down - lo)                 # a cut adds the arcs that hold it and are inside
        pb = (Q - hi + lo + n + np.clip(gap + 61, 0, n + 61)) / Q
        keep.append(law.sum()); size.append((pb.sum(), (pb * (1 - pb)).sum()))
    return np.mean(keep), *np.mean(size, axis=0)


def rates(b=BY, bp=BW):
    k, k2 = -(-Q // 2 ** b), -(-Q // 2 ** bp)
    ph, mw, var = low_part(k2)
    py = (window(np.array(0), "y")[1] + 2 * k + 16 * BETA) / Q
    stop_w, stop_y = binom.sf(CAP["w"], round(mw * mw / (mw - var)), 1 - var / mw), binom.sf(CAP["y"], 1280, py)
    return dict(w=(1 - (2 * k2 + 32 * BETA) / Q) ** 1536, h=ph, z=(1 - (2 * k + 16 * BETA) / Q) ** 1280, sw=1 - stop_w, sy=1 - stop_y, nw=mw, ny=1280 * py, b=b, bp=bp)


def three(T, r, order, check="vanish", filt=None, lanes=6, stages=1):
    """Signer up and down, mean helper, rounds, attempts, masks of the response and of the low part.
    check: vanish (a mask that vanishes on the bands), pool (keys on the places of one random vector a signature) or places (keys on all masks).
    filt: helpers' bytes, signer's bytes and rounds of a filter, and the sides that it reads."""
    if order == "high":                                           # the response first needs a cap of 60 on its band
        r = dict(r, sy=binom.cdf(60, 1280, r["ny"] / 1280))
    A, (fh, fs, fr, sides) = 1 / (r["w"] * r["h"] * r["z"] * r["sw"] * r["sy"]), filt or (0, 0, 0, 0)
    ran = sum(r["w"] ** (i / stages) for i in range(stages))      # stages of the low part that open in an attempt
    first = A * (1 if sides == 0 else r["w"] if sides == 1 else r["w"] * r["z"])      # attempts that open a masked value
    if order == "both":                                           # the response and the subkeys in step 2; behind a filter one lock serves both bands
        nw = ny = first
        go = first * r["sw"] * r["h"] * r["w"] if sides == 0 else 0
        up = first * (1280 * E + 96 + r["nw"] * E + 3 * FE) + (go * (r["ny"] * E + 3 * FE) if sides == 0 else first * r["ny"] * E)
    elif order == "low":
        nw, ny = first, first * r["sw"] * r["h"] * (r["w"] if sides == 0 else 1)
        up = nw * ran * ((1536 + r["nw"]) * E / stages + 3 * FE) + ny * (96 + 3 * FE + r["ny"] * E)
    else:
        ny, nw = first, first * r["sy"] * (r["z"] if sides < 2 else 1)
        up = ny * (1280 * E + 3 * FE + r["ny"] * E) + nw * (6 * FE + r["nw"] * E)
    up += A * (3 * FE + fs + 1) + 6 * FE + {"vanish": 2816 * E, "pool": 6 * E + 6 * FE, "places": 6 * E}[check]
    shown = go if order == "both" and sides == 0 else ny
    told = max(fs - 2, 0)                                         # the sums of F1 and F2 come back to each signer
    down = A * (65 + 768 + 64 + 3 * FE + 2 + 8 * T + 18 + told) + nw * ran / stages * (1536 * E + 1152 + 64 * stages) + shown * (1280 * E + 800) + ny * 64 + (r["nw"] + r["ny"] if check == "places" else 2816) * E
    att = 1280 * adder(r["b"], 3) + 1536 * adder(r["bp"], 4) + 2 * 1536 * E + 768 + 480 + 6 * (2 + stages) * FE + fh + (check == "pool") * (2 * 2816 * E + 6 * FE)
    keys = 3 * lanes * E
    my = 1280 * (adder(LOW, 5) + keys * (check == "places")) + 800 + 96 * T
    mw = 1536 * (adder(LOW, 6) + keys * (check == "places")) + 1152
    once = {"vanish": 6 * ((60 if order == "high" else CAP["y"]) + CAP["w"] + 1) * FE, "pool": 2816 * keys, "places": 0}[check]
    batch = 2 * 1280 * E + 6 * 256 * FE * stages + 6 * FE + 64 * T + PROOFS
    return up / 1e3, down / 1e3, (A * att + ny * my + nw * ran / stages * mw + once + A / 32 * batch) / 3e3, A * (1 + fr) + (2 * first + go if order == "both" else 2 * (nw * ran + ny)) + 2 + (check == "pool"), A, ny, nw * ran / stages


show = lambda x: "signer %.1f up, %.0f down; helper %.0f; %.1f rounds; %.2f attempts, %.2f and %.2f masks" % x
print("1. Controls")
for name, e, printed in (("", 2 * 1152, 61), (" with seeds for the high bits", 768, 58)):
    x = (6.4 * (1536 * adder(14, 4) + 2 * 1536 * E + e + 6 * FE) + 1.7 * (1280 * adder(16, 3) + 480 + 64) + 0.2 * (2 * 1280 * E + 6 * 256 * FE + 6 * FE + 64 * 17 + PROOFS)) / 3e3
    check("a helper of Nunatak by three helpers%s: %.1f kB (printed %d)" % (name, x, printed), abs(x - printed) < 1)
unit = lambda total, kappa: total * 1e3 * 0.181 * kappa / 136408   # bytes of one show, from a printed price of a helper
more = lambda total, kappa, bits, hand: (bits * unit(total, kappa) + hand * E) / kappa / 1e3
PASS = HG.band_pass()
x = (HG.HELPER25 * 0.181 + more(HG.HELPER25, 5, 155759 - 137077 - 1536 + 2816, 7 * 2816)) / PASS + (883 + 2816 * E + 9 * FE + 65 * E + 35) / PASS / 1e3 + (1280 * E + 9 * FE) / 1e3
check("helped Gyre with band opening at 9 of 25: %.0f kB (printed %d), and %.0f with no products for the places" % (x, HG.BAND, x - 6 * 2816 * E / 5 / PASS / 1e3), abs(x / HG.BAND - 1) < 0.01)

r = rates()
side = {"low": "low part first", "both": "both values at once", "high": "response first"}
print("2. Three helpers: window %.3f, hints %.3f, response %.3f, no stop %.4f and %.4f; bands of %.1f and %.1f places" % (r["w"], r["h"], r["z"], r["sw"], r["sy"], r["ny"], r["nw"]))
for how in ("vanish", "pool", "places"):
    for T in (3, 17):
        for order in side:
            print("   %s, T = %d, %s: %s" % (how, T, side[order], show(three(T, r, order, how))))
for how in ("vanish", "pool"):
    print("   %s, T = 17, the low part in three stages: %s" % (how, show(three(17, r, "low", how, stages=3))))
x = three(17, r, "low")
print("   form K spares a helper %.1f kB; the coordinator takes in %.2f MB at T = 17 and solves 256 systems of five equations" % (x[4] / 32 * (2 * 1280 * E + 6 * 256 * FE) / 3e3, 17 * x[0] / 1e3))
print("   other precisions at T = 17:", "; ".join("(%d, %d) %.1f and %.0f" % (b, bp, *three(17, rates(b, bp), "low")[0:3:2]) for b, bp in ((16, 15), (16, 16), (17, 15), (18, 17))))
print("   four helpers in turns send %.0f each; with no stored value the response takes %.1f kB more from a signer" % (x[2] * 3 / 4, x[5] * (1280 * E - 96) / 1e3))
print("   the tags of a vanishing mask take %.1f kB over all three, and keys on all places %.0f; a first batch makes 32 of them and 32 masks of the response: %.2f MB from each helper"
      % (6 * 153 * FE / 1e3, 2816 * 18 * E / 1e3, 32 * (6 * 153 * FE + 1280 * adder(LOW, 5) + 800 + 96 * 17) / 3e6))
VAN, MY, MW, BATCH = 6 * 153 * FE, 1280 * adder(LOW, 5) + 800 + 96 * 17, 1536 * adder(LOW, 6) + 1152, 2 * 1280 * E + 6 * 256 * FE + 6 * FE + 64 * 17 + PROOFS
ATT = 1280 * adder(BY, 3) + 1536 * adder(BW, 4) + 2 * 1536 * E + 768 + 480 + 18 * FE
print("   parts over all three, kB: attempt %.1f, masks %.1f and %.1f, batch %.0f, of which proofs %.0f" % (ATT / 1e3, MW / 1e3, MY / 1e3, BATCH / 1e3, PROOFS / 1e3))
y = three(17, r, "both")
for m in (2, 4):                                                  # later steps run for one attempt at a time
    waves = 1 / (1 - (1 - 1 / x[4]) ** m)
    made, go = waves * m, x[5]
    one, two = 3 * FE + 1 + (1536 + r["nw"]) * E + 3 * FE, 3 * FE + 1 + 1280 * E + 96 + r["nw"] * E + 3 * FE
    print("   %d attempts at once up to step 3: signer %.0f, helper %.0f, %.1f rounds; both values at once %.0f, %.0f, %.1f"
          % (m, x[0] + (made - x[4]) * one / 1e3, (made * (ATT + MW + BATCH / 32) + go * MY + VAN) / 3e3, waves * 3 + 2 * go + 2,
             y[0] + (made - y[4]) * two / 1e3, (made * (ATT + MW + MY + BATCH / 32) + VAN) / 3e3, waves * 3 + go + 2))
dealt = lambda b, top: (2 * b + top) / 8
D = (x[4] * (1280 * dealt(BY, 3) + 1536 * dealt(BW, 4) + 1536 * E + 6 * FE + 1536 * dealt(LOW, 6) + (1280 * E + 2 * 256 * FE + 2 * FE + 260 * 32) / 32) + x[5] * 1280 * dealt(LOW, 5) + VAN / 3) / 1e3
print("   fixed roles: the dealer %.0f, an evaluator %.0f; nothing carried, each attempt with items of its own: %.0f" % (D, (3 * x[2] - D) / 2, x[4] * (ATT + MW + MY + VAN + BATCH / 32) / 3e3))
D2 = D + (x[4] - x[5]) * 1280 * dealt(LOW, 5) / 1e3
print("   both values at once, fixed roles: the dealer %.0f, an evaluator %.0f; a first batch adds %.2f MB" % (D2, (3 * y[2] - D2) / 2, 32 * VAN / 3e6))
late = r["ny"] * E + 3 * FE                                       # step 5 in each attempt, in the round of step 3
up = y[0] + (y[4] - x[5]) * late / 1e3
print("   both values at once, steps 3 and 5 in one round: signer %.1f up, %.0f down; helper %.0f; %.1f rounds" % (up, y[1] + (y[4] - x[5]) * (1280 * E + 800) / 1e3, y[2], 3 * y[4] + 2))
for m in (2, 4):
    waves = 1 / (1 - (1 - 1 / y[4]) ** m)
    print("   the same, %d attempts at once: signer %.0f, helper %.0f, %.1f rounds"
          % (m, up + (waves * m - y[4]) * (two + late) / 1e3, (waves * m * (ATT + MW + MY + BATCH / 32) + VAN) / 3e3, waves * 3 + 2))
for size in (32, 64):
    k = np.arange(size + 1)
    law = binom.pmf(k, size, 1 / x[4])
    print("   one third key a batch, both values at once, nothing carried, batches of %d: helper %.0f with %d vanishing masks"
          % (size, *min(((size * (ATT + MW + MY) + BATCH + m * VAN) / np.dot(np.minimum(k, m), law) / 3e3, m) for m in range(4, 24))))
KEYS = 18 * E
print("   first batches add, MB from each helper: pool %.1f, keys on places %.2f, filter %.2f, filter with keys on places %.1f; one signature for a new set, in batches of 8 and 16: %.2f and %.2f"
      % (32 * (2816 * KEYS + MY) / 3e6, 32 * (1280 * KEYS + MY) / 3e6, 32 * (MW + MY + VAN) / 3e6, 32 * (MW + MY + 2816 * KEYS) / 3e6, *((n * (ATT + MW + MY + VAN) + BATCH) / 3e6 / (1 - (1 - 1 / x[4]) ** n) for n in (8, 16))))
print("   nine keys in place of six: %.0f kB on all places, pooled helper %.0f; all parties send less with both values at once from T = %d"
      % (2816 * 27 * E / 1e3, three(17, r, "low", "pool", lanes=9)[2], next(T for T in range(2, 60) if T * three(T, r, "both")[0] + 3 * three(T, r, "both")[2] < T * three(T, r, "low")[0] + 3 * three(T, r, "low")[2])))
r2 = rates(18, 17)
z = three(17, r2, "low")
print("   (b, b') = (18, 17) with one cap of 130, which stops %.0e: signer %.1f, helper %.0f, %.1f rounds; distance from one signer's signatures about %.2f; 2^64 attempts are 2^%.1f signatures"
      % (binom.sf(130, 2816, (r2["ny"] + r2["nw"]) / 2816), z[0], z[2] - 6 * 22 * FE / 3e3, z[3], 1 - 1 / x[4] / (3.492 * 0.1946), 64 - np.log2(x[4])))
print("   were a band of the cheater's choice harmless, top bits of about 7 a place would serve: signer %.0f" % (x[0] - x[4] * 192 * (23 - 7) / 1e3 + x[5] * 160 * 16 / 1e3))
for sides, order in ((1, "low"), (1, "both"), (1, "high"), (2, "low")):
    for how in ("vanish", "places"):
        print("3. Behind a filter on %s, %s, %s: %s" % ("the low part" if sides == 1 else "both sides", side[order], how, show(three(17, r, order, how, FILTER[sides]))))

print("4. Larger committees (estimates): signer at T = 3 and 17; helper at T = 17")
ny, TAGS, total = 1.65, 153 * FE, Engine.total
for M, h, kappa, gyre in ((13, 4, 3, HG.HELPER13), (25, 8, 5, HG.HELPER25)):
    A = 1 / PASS
    seeds, share = 32 * (h + 1), (h + 1) / M
    up = lambda T, V, cover: (A * (seeds + 1536 * E + T * FE + 49 * E) + ny * ((seeds if V else 1280 * E) + T * FE + 45 * E) + (2816 if cover else 12) * E + T * FE + (seeds if cover else 1280 * E)) / 1e3
    old = lambda T: (A * (883 + 2816 * E + T * FE + 85 * E + 35) + T * FE + 1280 * E) / 1e3
    base = gyre * 0.181 + more(gyre, kappa, 155759 - 137077 + 2816, 7 * 2816)
    unpack = lambda n: n * E * ((M - h - 1) / (M - h) + 2 / kappa + share) / 1e3
    print("   %d; %d, packed Gyre: as sketched %.0f and %.0f; %.0f | low part first, high bits by seeds %.0f and %.0f; %.0f | with the stored value %.0f and %.0f; %.0f"
          % (M, h, old(3), old(17), A * base, up(3, 0, 0), up(17, 0, 0), A * (base + unpack(308)), up(3, 1, 0), up(17, 1, 0), A * (base + unpack(308 + 1536))))
    print("   %d; %d, packed Gyre: the change of degree costs a helper %.0f for V, which spares a signer %.0f, and %.0f for the high bits" % (M, h, A * unpack(1536), up(3, 0, 0) - up(3, 1, 0), A * unpack(308)))
    for name, g in (("all seeds", None), ("keys of five", 5), ("pair keys", 2)):
        e = Engine(M, h, 2 * h + 1, g, kappa)
        Engine.total = lambda s, items, online=0.0, batch=None, per=1.0: total(s, items, 0.0, batch, per)      # the batch alone
        best = plain.best_band(e)
        Engine.total = total
        ahead, A, cap, mask = best[0], best[4], best[6], e.total([(plain.wide(e, 5, best[8][4]), 1, 1280)])[0]
        spread = 1 / kappa if g is None else (2 * h + 1) / M
        hand = ahead - (A - ny) * mask + (A * share * (1280 * E + 2 * 1536 * E + 768) + ny * share * 1280 * E + A * 3 * 17 * FE * (2 * h + 1) / M) / 1e3
        cover, places = (share * 2816 * E * (1 if g is None else 3) + 17 * (cap + 1) * FE * spread) / 1e3, 6 * E * spread * (A * 1536 + ny * 1280) / 1e3
        print("   %d; %d, cores on %s (%.0f keys, %.2f attempts): vanishing mask %.0f and %.0f; %.0f | keys on places %.0f and %.0f; %.0f; %.1f rounds"
              % (M, h, name, e.keys, A, up(3, 1, 1), up(17, 1, 1), hand + cover, up(3, 1, 0), up(17, 1, 0), hand + places, 3 * A + 2 * ny + 2))
e = Engine(25, 12, 13)
x = plain.band(e, 20, 18, 15, plain.groups(e, 15)[0], 11, 12)
print("   13 signers of 25 on cores, all seeds, kB in all: with vanishing masks %.0f, with a pool at nine keys %.0f, with nine keys on all places %.0f (printed about 1,200)"
      % (x[0] + (13 * TAGS + 2816 * E) / 1e3, x[0] + (9 + x[4]) * 2816 * E / 1e3, x[0] + x[4] * 9 * 2816 * E / 1e3))
print("   a dealt band with a vanishing mask: signer %.0f (printed 19), store %.0f (printed 65)" % (19 + 2816 * 20 / 8e3, 65 - 140 * 28 / 178 + 141 * 28 / 1e3))
print("   doors: a polynomial through 140 secret places takes %.2f MB an attempt; hashes of 20 bytes on all places of three pieces %.0f kB, and salts of 16 bytes %.1f kB from a signer"
      % (3 * 140 ** 2 * 3 * E / 1e6, 2816 * 60 / 1e3, 95 * 48 / 1e3))
print("   one wide mask only: short masks on the response leave %.0f bits, so the low part needs %.1f bits a place; on the low part %.0f, so the response needs %.1f"
      % (1280 * np.log2(342), (39168 - 1280 * np.log2(342)) / 1536, 1536 * np.log2(18), (39168 - 1536 * np.log2(18)) / 1280))
print("5. The hint gate on three helpers (estimate): a sound pass over the slots once a signature, and a MAC on the shifts for each pool of two attempts")
Ag = 5.6      # rough counts: 44 slots for a pool of two on both sides, 53 bytes for three messages of a table modulo 29, 933 for a MAC row modulo 841
att = 1280 * adder(17, 3) + 1536 * adder(16, 4) + 2 * 1536 * E + 768 + FILTER[2][0]
for name, lanes in (("one guess per attempt, 28 lanes", 28), ("guesses at a hash, 41 lanes", 41)):
    sound = 44 * (1 + 2 * lanes) * 53 + Ag / 2 * lanes * 933
    print("   %s: %.0f kB over all three, against %.0f for both masks with keys on places; helper %.0f" % (name, sound / 1e3, (1280 * adder(4, 5) + 1536 * adder(4, 6) + 2816 * 18 * E) / 1e3, (Ag * att + sound + 12000) / 3e3))
print("   a signer would send about %.1f kB" % ((Ag * 221 + 1280 * E + 12 * FE) / 1e3))
print("   with full keys in each attempt, at 32 slots: helper %.0f" % ((Ag * (att + 32 * 82 * 53 + 41 * 933) + 12000) / 3e3))
sys.exit(1 if bad else 0)
