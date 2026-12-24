"""Frazil for outside signers (proofs/outside-tables.md): bytes, rounds and work per signature.

Run:  python3 outside_tables_costs.py

The batch and the commitment are counted as in moulin_tables_costs.py, the hand-off as in outside_serac_costs.py. A helper's bytes are the mean
over helpers, whose roles turn inside one pool. The search takes the least sum of a helper's bytes and twice a signer's.
Rounds count from the message on, and for servers from the approval on. They take a batch as ready, with no wait for the next.
Of the state between batches the script counts only what the coordinator keeps for an attempt with its kits. It has no count of the pool that a signer holds, or of a helper's store.
"""
import contextlib
import io
import sys
from math import ceil, comb, log2
from pathlib import Path

import numpy as np

import _cores as CO

HERE, Q, P, bad = Path(__file__).resolve().parent, CO.Q, 60392640 * CO.Q + 1, []
FR = {"__file__": str(HERE / "moulin_tables_costs.py"), "__name__": "tables"}
with contextlib.redirect_stdout(io.StringIO()):
    exec((HERE / "moulin_tables_costs.py").read_text().split('\nprint("1. Controls")')[0], FR)
RESP, K, R1 = 3680, 33, 49 / 8      # five polynomials; an element of K at l = 260; a residue modulo P


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds:
        bad.append(name)


def schedule(p, plan):
    """Rounds of a list but for the response, Answers, masked kits and Opens, in the mean. plan: positions that a step masks and opens, or 0 for a pipeline,
    which masks two kits and opens one beyond the position that passes."""
    steps = 1 / (1 - (1 - p) ** plan) if plan else 1
    return 1 + 2 * steps + 1 / p, 1 / p, plan * steps if plan else 1 / p + 2, plan * steps if plan else 1 / p + 1


def price(M, h, slots, T, plan, early=0, size=36, depth="deep", first=0, packed=True, hand_off=True, fixed=False, only=None, kits_as=None):
    n, row, keys, out = h + 1, FR["THREE"][0], comb(M - 1, h), []
    show, size = 1 / slots if slots > 1 else (2 * h + 1) / M, first or slots * round(size / slots)
    wires, prods = ((h + slots) / slots / M, (2 * h + slots) / slots / M) if packed else (n / M, (2 * h + 1) / M)
    gates, extra = FR["GATES"][depth]
    bits, (kg, kl, kp), G, ring = FR["nonce_bits"](row["n"], gates), FR["KIT"][row["G"]], row["G"], row["n"]
    kit, products, wide8 = kg + kl + 22, sum(c * (g + extra) for (c, _), g in zip(FR["PARTS"], gates)), M + slots > 32
    K = 32 if wide8 else 33      # l = 256 over bytes, as in the check of the batch
    t16, t32, tk = (0.73e-9, 1.75e-9, 7e-9) if wide8 else (0.38e-9, 1.04e-9, 7e-9)
    t16 = t16 if M > 3 * h else t32
    big = sum(c * sum(ring - a - i > 16 for i in list(range(m)) + [0]) for a, (c, m) in enumerate(FR["PARTS"]))
    work = (bits + sum(c * x for (c, _), x in zip(FR["PARTS"], FR["FAIR"])) + 256 * ring) * keys / CO.AES + keys * (big * t32 + (1280 * 5 + 1536 * 6 - big) * t16 + 512e-9) + 2816 * 16e-6
    for T1 in range(n, min(M, h + 6) + 1):
        for T2 in sorted({n, h + 2, (3 * h + 3) // 2, 2 * h + 1, (M + 2 * h + 1) // 2, M}):
            for r in (11, 12, 13):
                test, fit = FR["chances"](row, M, h, T1, T2, r, 0)[:2]
                if fit < 0.8 or T2 < T1 or (only and only != (T1, T2, r)):
                    continue
                rounds, answers, kits, opened = (x / fit for x in schedule(test, plan))
                a, lists = answers, 1 / fit
                rounds, kits = rounds + lists * (not early), kits_as or kits
                made, used, coins = (first, first, 1) if first else (a, kits, lists)
                used = ceil(used / slots) * slots if first else used
                one = FR["ring_check"](M, h, slots, size * (products + used / made * kp), 22, size * (2816 * 7 + used / made * 40))
                cn, ck = FR["ring_check"](M, h, slots, size * products, ring, size * 2816 * 7), FR["ring_check"](M, h, slots, 256 * kp, 22, 256 * 40)
                apart = {x: cn[x] + ck[x] * used / made * size / 256 for x in cn}
                fx = one if first or one["sent"] < apart["sent"] else apart
                base = bool(first) * made * 32 * ring * ((2 * h + 1) / M - show) + made * bits * show * (1.01 if slots > 1 else 1) / 8 + used * kit * show / 8 + made / size * fx["sent"]
                commit, keeper = made * (RESP * (1 if fixed else T1 / M) + 192 * r * (1 if fixed else T2 / M)), 1 if fixed else n / M
                drawn = 4 * R1 + K + n * (8 * R1 + 2 * K)
                kit1, kit2, non2, opens, locks = R1 + drawn, 4 * R1 + G * K + n * (6 * R1 + 2 * K), 256 * 4 * R1, 4 * R1 + K, n * (6 * R1 + 2 * K)
                batches = made / size * (1 + (fx is apart) * used / made * size / 256)
                hand = hand_off * (wires * (made * 256 * R1 + used * kit1) + prods * (made * non2 + used * kit2) + keeper * (made * (64 + 2 * n * K) + coins * 64) + batches * 32 * T)
                sent = lists * 32 * n + kits * 7 + opened * opens + answers * locks + RESP * (answers if early else lists) + batches * 64
                got = lists * (105 + 96 * n + 6 * 140) + opened * 7 + answers * opens + a * (2688 + 64 * n) + answers * n * K + batches * (32 + 64 * (M + T) + 600)
                secs = made * work + used * keys * ((kit + 700 + 8 * drawn) / CO.AES + 40 * t32) + made / size * (fx["stream"] / CO.AES + fx["secs"]) + 80 * T * (hand + keeper * made * RESP) / CO.AES
                out.append(dict(up=(base + commit + hand) / 1e3, hand=hand / 1e3, sent=sent / 1e3, got=got / 1e3, rounds=rounds, secs=secs, a=a, kits=kits, profile=(T1, T2, r), size=size,
                                down=(made * (bits / 8 + fx["down"] / size) + used * kit / 8 + batches * 64 * T) / 1e3, signs=(1 - (1 - test) ** (first or 1)) * fit,
                                keep=(RESP + 2688 + 256 * 5 * R1 + n * (64 + 2 * K) + kits / a * (kit1 + kit2)) / 1e3))
    return min(out, key=lambda x: x["up"] + 2 * x["sent"])


ENG = (("3; 1, seeds", 3, 1, 1), ("4; 1, two slots", 4, 1, 2), ("5; 2, seeds", 5, 2, 1), ("7; 2, three slots", 7, 2, 3), ("10; 3, four slots", 10, 3, 4), ("13; 4, five slots", 13, 4, 5),
       ("13; 6, seeds", 13, 6, 1), ("17; 8, seeds", 17, 8, 1), ("19; 6, seven slots", 19, 6, 7), ("25; 8, nine slots", 25, 8, 9), ("25; 12, seeds", 25, 12, 1))
FOUR = [ENG[i][1:] for i in (0, 1, 5, 9)]
print("1. Controls")
own = [next(y for y in FR["rows"](M, h, 2 * h + 1, s, 0) if y["profile"][2:] == pr and "3 a step, masks ahead" in y["at"]) for (M, h, s), pr in zip(FOUR, ((2, 3, 11), (2, 3, 11), (6, 9, 12), (12, 17, 12)))]
mine = [price(M, h, s, 17, 1, hand_off=False, only=y["profile"][2:], kits_as=float(y["at"].split(" kits")[0].split()[-1])) for (M, h, s), y in zip(FOUR, own)]
check("with no hand-off and the kits of that file, the batch is what it sends before the message: %s against %s" % (["%.1f" % x["up"] for x in mine], ["%.1f" % (y["any"] - y["after"]) for y in own]),
      all(abs(x["up"] - y["any"] + y["after"]) < 0.1 for x, y in zip(mine, own)))
check("control: the hand-off moves each figure by over 2 kB", all(price(*e, 17, 1)["hand"] > 2 for e in FOUR))
g, p = np.random.default_rng(1), 0.584
pos = g.geometric(p, 400000)
def play(last, plan):
    """A list whose first pass is at position last, round by round after List: rounds, Masks and Opens."""
    rounds, masked, opened, answered = 1, 0, 0, 0
    while answered < last:
        m, o, a = masked, opened, answered
        if plan: masked, opened = (m + plan if m == a else m), (m if o == a else o)
        else: masked, opened = m + 1, m
        rounds, answered = rounds + 1, a + (o > a)
    return rounds, masked, opened


share = np.bincount(pos) / len(pos)
sim = [tuple(sum(w * np.array(play(i, k)) for i, w in enumerate(share) if i)) for k in (1, 2, 3, 0)]
meets = lambda at: all(abs(x[i] - schedule(p, k)[j]) < 0.01 for x, k in zip(sim, (1, 2, 3, 0)) for i, j in enumerate(at))
check("rounds, Masks and Opens of four schedules by simulation, %s, meet the formulas" % ["%.2f, %.2f, %.2f" % x for x in sim], meets((0, 2, 3)))
check("control: an Open for each masked kit misses the simulation", not meets((0, 2, 2)))
print("2. Schedules: helper sent/received, of it the hand-off, core-seconds; signer sent, received, rounds; attempts, kits; makers and digits")
PLANS = (("one position a step", 1, 0), ("two", 2, 0), ("pipeline", 0, 0), ("pipeline, response with each Answer", 0, 1))
for name, *e in ENG:
    for plan, k, early in PLANS:
        y = price(*e, 17, k, early)
        print("  ", name, "|", plan, "| %.0f/%.0f, %.1f, %.2g s; %.1f, %.0f, %.1f; %.2f, %.2f;" % (y["up"], y["down"], y["hand"], y["secs"], y["sent"], y["got"], y["rounds"], y["a"], y["kits"]), y["profile"], flush=True)
show = lambda xs: ["%.0f; %.1f, %.1f" % (x["up"], x["sent"], x["rounds"]) for x in xs]
four = lambda *a, **k: [price(*e, 17, *a, **k) for e in FOUR]
base = four(2)
print("3. Two positions a step, beside 3; 1, 4; 1, 13; 4 and 25; 8: helper; signer, rounds")
print("   the file:", show(base), "; three signers:", show([price(*e, 3, 2) for e in FOUR]))
for name, k in (("bundles of one value", dict(packed=False)), ("batches of nine", dict(size=9)), ("short circuits", dict(depth="shallow")), ("one fixed set of makers, a keeper", dict(fixed=True))):
    print("  ", name + ":", show(four(2, **k)))
print("   a first batch of three on short circuits, kB sent/received, core-seconds, signs with:", ["%.0f/%.0f, %.2g, %.2f" % (z["up"], z["down"], z["secs"], z["signs"]) for z in (price(*e, 17, 3, depth="shallow", first=3, only=y["profile"]) for e, y in zip(FOUR, base))])
print("   a batch of 36: MB sent, core-minutes:", ["%.2f, %.2g" % (y["up"] * y["size"] / y["a"] / 1e3, y["secs"] * y["size"] / y["a"] / 60) for y in base], "; the coordinator keeps, kB an attempt with its kits:", ["%.0f" % y["keep"] for y in base])
wire, prod = RESP + 128 * R1 + 4 * R1 + K, 128 * 4 * R1
print("   enrolment, kB: from each of h + 1 helpers %.1f, from each of 2h + 1 %.1f" % (wire / 1e3, prod / 1e3))
print("4. Servers that hold the key and run Frazil on approvals, at 3.2 and 4 rounds after the approval with a batch ready, mean over servers")
for name, M, h, s in ENG:
    res = FR["rows"](M, h, 2 * h + 1, s, 0)
    for x in res:
        x["mean"] = x["any"] - x["after"] * (1 - (2 * h + 1) / M)
    print("  ", name, ["%.0f" % FR["pick"](res, at, "mean")["mean"] for at in (3.2, 4)], flush=True)
QH, QS = 2.0 ** 128, 2.0 ** 67
print("5. Terms of the layer at 2^128 calls and 2^67 attempts, kits and coins, log2:", {k: round(log2(x), 1) for k, x in dict(calls=QH * 2.0 ** -254, number=QS / P ** 4, verdict=2 * QS * 2.0 ** -256, commitments=QH * (2 * QH + 12 * QS) * 2.0 ** -512).items()})
sys.exit(1 if bad else 0)
