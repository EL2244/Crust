"""Frazil for outside signers (proofs/outside-tables.md): the figures of section 6 beside Table 2, what speaks against three levers there, and the work on KMAC of section 5.

Run:  python3 outside_tables_more_costs.py   (a few seconds)

All prices come from price() of outside_tables_costs.py, with its units and its search, for 17 signers. This file adds schedules that are played round by round
and first batches whose nonces each lie in one slot. KMAC runs at 0.45 GB/s, the rate for one lane in coverings_adaptive_work.py.
With no Open, a Mask also sends four residues, an Answer has one value of K for each keeper, and a kit has a row for each keeper and cell and one more product
for each keeper. Pools are taken to lose nothing by pairing attempts and kits on their keepers, so these bytes are the least that the lever adds.
All rows of wires, counted as in price(), bound from above what seeds shared with each signer can save.
Far ends and lacks take geometry() of moulin_tables_constants.py. For 64 cells k_0 is 2, which keeps the arc above the level.
"""
import sys
from math import exp, log, log2, prod, sqrt
from pathlib import Path

import numpy as np

HERE, bad = Path(__file__).resolve().parent, []
src = (HERE / "outside_tables_costs.py").read_text().split('\nprint("1. Controls")')
src = '\nprint("1. Controls")'.join(src[:-1])
for old, new in (("bool(first) * made * 32 * ring * ((2 * h + 1) / M - show) + made * bits", "SPREAD * bool(first) * made * 32 * ring * ((2 * h + 1) / M - show) + (made if SPREAD else ceil(made / slots) * slots) * bits"),
                 ("drawn = 4 * R1 + K + n * (8 * R1 + 2 * K)", "drawn = 4 * R1 + n * 8 * R1 + OPEN * (K + n * 2 * K)"),
                 ("4 * R1 + G * K + n * (6 * R1 + 2 * K), 256 * 4 * R1, 4 * R1 + K, n * (6 * R1 + 2 * K)",
                  "4 * R1 + (G * K + n * (6 * R1 + 2 * K) if OPEN else n * (G * K + 12 * R1)), 256 * 4 * R1, 4 * R1 + OPEN * K, n * (6 * R1 + (1 + OPEN) * K)"),
                 ("made * (64 + 2 * n * K)", "made * (64 + (1 + OPEN) * n * K)"),
                 ("+ 80 * T * (hand + keeper * made * RESP) / CO.AES", "+ 80 * T * (hand + keeper * made * RESP) / CO.AES / SLOW"),      # these streams are counted on KMAC already
                 ("[0], FR)", "[0].replace('+= 8 * (slots - 1)', '+= 8 / SLOW * (slots - 1)'), FR)")):      # blinds in further slots read no new block
    assert src.count(old) == 1, old
    src = src.replace(old, new)
OT = {"__file__": str(HERE / "outside_tables_costs.py"), "__name__": "costs", "SPREAD": 1, "OPEN": 1, "SLOW": 1}
exec(src, OT)
FR, CO, ENG, FOUR, closed = OT["FR"], OT["CO"], OT["ENG"], OT["FOUR"], OT["schedule"]
FR["SLOW"], ROW3, BITS = 1, FR["THREE"][0], FR["nonce_bits"]


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds:
        bad.append(name)


def play(last, plan, opens=True):
    """Rounds, Answers, Masks and Opens of a list whose first pass is at position last. A round reads the state before it.
    plan: positions in a step, 0 for a pipeline, or "late" for two positions and a pipeline from the first refusal on."""
    rounds, masked, opened, answered = 1, 0, 0, 0
    while answered < last:
        m, o, a = masked, opened, answered
        if plan == 0 or (plan == "late" and a): masked, opened = m + 1, min(m, o + 1)
        else: masked, opened = (m + (2 if plan == "late" else plan) if m == a else m), (m if o == a else o)
        if not opens: opened = masked
        rounds, answered = rounds + 1, a + (o > a)
    return np.array([rounds, answered, masked, opened])


played = lambda p, plan: tuple(sum(p * (1 - p) ** (i - 1) * play(i, plan, OT["OPEN"]) for i in range(1, 60)))
OT["schedule"] = played


def price(*a, row=ROW3, **k):
    """price() under the switches SPREAD, OPEN and SLOW, on a row of constants."""
    sw = {x: k.pop(x.lower(), 1) for x in ("SPREAD", "OPEN", "SLOW")}
    OT.update(sw); FR["SLOW"], FR["THREE"][0], aes = sw["SLOW"], row, CO.AES
    FR["nonce_bits"], CO.AES = lambda n, g: BITS(n, g) - 1280 * (row["row"] == "2s"), aes / sw["SLOW"]
    try: return OT["price"](*a, **k)
    finally: CO.AES = aes


ROW2S = dict(next(r for r in FR["TWO"] if r["row"] == "2s"), p=1)
ALL, show = [e[1:] for e in ENG], lambda xs: ["%.0f; %.1f, %.1f" % (x["up"], x["sent"], x["rounds"]) for x in xs]
less = lambda xs, ys, key="up", f="%.1f": [f % (x[key] - y[key]) for x, y in zip(xs, ys)]
print("Rows:", [e[0] for e in ENG], "; four settings: 3; 1, 4; 1, 13; 4 and 25; 8. An entry is kB from a helper; from a signer, rounds")
print("1. Controls")
check("played round by round, one, two and three positions a step and the pipeline meet the formulas of outside_tables_costs.py", all(np.allclose(played(p, k), closed(p, k)) for p in (.55, .584) for k in (1, 2, 3, 0)))
check("control: the late pipeline meets none of them", not any(np.allclose(played(.584, "late"), closed(.584, k), atol=.05) for k in (1, 2, 3, 0)))
two, pipe = ([price(*e, 17, k) for e in ALL] for k in (2, 0))
stored = [x.split("| ")[2].split("/")[0] for x in (HERE / "outside_tables_costs.out").read_text().splitlines() if "| two |" in x or "| pipeline |" in x]
check("the columns two and pipeline are those of outside_tables_costs.out", ["%.0f" % x["up"] for pair in zip(two, pipe) for x in pair] == stored)
check("control: with no Open they are not", ["%.0f" % price(*e, 17, k, open=0)["up"] for e in ALL for k in (2, 0)] != stored)

print("2. Two positions, and a pipeline after the first refusal")
late = [price(*e, 17, "late") for e in ALL]
print("  ", show(late)); print("   rounds", ["%.2f" % x["rounds"] for x in late], "; kB more than two positions a step, from a helper", less(late, two), "and from a signer", less(late, two, "sent", "%.2f"))

print("3. Two positions a step")
print("   a batch of about 36, MB sent and core-minutes:", ["%.2f, %.3g" % (y["up"] * y["size"] / y["a"] / 1e3, y["secs"] * y["size"] / y["a"] / 60) for y in two])
print("   for a signature the coordinator takes in, MB:", ["%.2f" % ((M * y["up"] + 17 * y["sent"]) / 1e3) for (M, _, _), y in zip(ALL, two)], "; it sends", ["%.2f" % ((M * y["down"] + 17 * y["got"]) / 1e3) for (M, _, _), y in zip(ALL, two)])
print("   the coordinator keeps for an attempt with its kits, kB:", ["%.0f" % y["keep"] for y in two])
print("   a signer keeps for an attempt w* on 14 bits a place, its digest and two commitments for each keeper, kB:", ["%.1f" % ((1536 * 14 / 8 + 64 + 64 * (h + 1)) / 1e3) for _, h, _ in ALL])
first = lambda e, n, **k: price(*e, 17, 3, depth="shallow", first=n, only=price(*e, 17, 2)["profile"], **k)["up"]
print("   a first batch of three on short circuits, kB in the four settings: spread over the slots", ["%.0f" % first(e, 3) for e in FOUR], "; each nonce in one slot", ["%.0f" % first(e, 3, spread=0) for e in FOUR],
      "; with all slots filled and handed off", ["%.0f" % first(e, -(-3 // e[2]) * e[2], spread=0) for e in FOUR])
print("   work on KMAC at 0.45 GB/s over the work on AES:", ["%.1f" % (price(*e, 17, 2, slow=CO.AES / 3.6e9)["secs"] / y["secs"]) for e, y in zip(ALL, two)])

print("4. Levers")
for name, row in (("128 cells of row 3", ROW3), ("32 cells of row 2s", ROW2S)):
    print("   no Open, kB that a helper sends over the pipeline on the same", name, less(*([price(*e, 17, 0, open=o, row=row) for e in ALL] for o in (0, 1)), f="%.0f"), flush=True)
R1, tag = OT["R1"], lambda M, slots: 32 if M + slots > 32 else 33
wires = [(h + s) / s / M * (y["a"] * 256 * R1 + y["kits"] * (5 * R1 + tag(M, s) + (h + 1) * (8 * R1 + 2 * tag(M, s)))) / 1e3 for (M, h, s), y in zip(ALL, two)]
print("   all rows of wires at two positions a step, kB from a helper", ["%.1f" % w for w in wires], "; % of its bytes", ["%.1f" % (100 * w / y["up"]) for w, y in zip(wires, two)])
text, K = (HERE / "moulin_tables_constants.py").read_text(), dict(q=CO.Q, np=np, exp=exp, log=log, sqrt=sqrt, prod=prod, P=OT["P"], FILTER=1250)
exec(text[text.index("SMALL, LARGE"):text.index("DIGITS = ")] + text[text.index("def geometry"):text.index("def lost")], K)
SEEDS = sorted({OT["comb"](M, h) for M, h, _ in ALL})
far = {n: [K["geometry"](r, s) for s in SEEDS] for n, r in (("row 3", K["ROW"]["3"]), ("row 2s in three rounds", (3,) + K["ROW"]["2s"][1:]), ("row 3 on 64 cells", K["ROW"]["3"][:9] + (64, 2, 9.13)))}
for n, g in far.items():
    print("   %s, from %d to %d seeds: log2 of the far end for an attempt %.1f to %.1f, for a key (2Q, Q = 2^65) up to %.1f; lack up to %.1f; mean pass %.3f to %.3f"
          % (n, SEEDS[0], SEEDS[-1], g[0]["wrap"], g[-1]["wrap"], 66 + max(x["wrap"] for x in g), log2(max(x["lack"] for x in g)), g[0]["mean"], g[-1]["mean"]))
check("row 3 meets the 2^-160 of Lemma 6 of proofs/frazil.md", max(x["wrap"] for x in far["row 3"]) < -160)
check("control: on 64 cells no setting meets it", min(x["wrap"] for x in far["row 3 on 64 cells"]) > -160)
sys.exit(1 if bad else 0)
