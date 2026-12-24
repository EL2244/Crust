"""Rime with earned responses beside Glaze at 17 of 17 on ML-DSA-87's verifier (ideas/test-split/rime-earned.md, the first two items under Table 2).

Run: python3 earned_rivals_87.py   (a few seconds)
kB sent; received for each signer and later signature, with pools and spare sessions or commitments ready. The figures are counts of bytes on modelled rates of passing.
Earned responses: the rows that rime_earned_costs.py stores, with the loss that each aims at and that script checks. Its rows for 2^64 attempts take draws within 2^-68 for an attempt.
Glaze: dealt keys and a sampled share of passing formats, and row 226 is a price with no build. These are the counts of glaze_joined_prices.py and glaze_tossed_sizes.py on the rows for 2^64 signatures,
of _glaze_sized.py on the rows for 2^44 attempts, and of sized_samples_levers.py for a set that signs often.
"""
import json
import sys
from math import log2
from pathlib import Path

import _glaze_sized as sized
import glaze_tossed_sizes as tossed
from _sized_samples import often

KEYS, checks = ("wider", "narrower"), []
ROWS = json.loads((Path(__file__).resolve().parent / "_rime_earned_rows.json").read_text())
OURS = {"2^44 attempts, two bits lost": "two|17|17|sample", "2^44 attempts, at the level": "level|17|17|sample", "2^64 attempts, at the level": "level|17|17|sample|64"}
cell = lambda x: "%.1f; %.1f; %.0f" % (*x, sum(x))


def check(name, holds):
    checks.append(bool(holds))
    print("ok  " if holds else "FAIL", name)


print("earned responses: row | key: kB sent; received; both, attempts, log2 signatures, bits given to the proof")
ours = {}
for name, tail in OURS.items():
    rows = [ROWS[key + "|" + tail] for key in KEYS]
    ours[name] = [(r["kB"], r["down"]) for r in rows]
    print("  %s | %s" % (name, " | ".join("%s: %s, %.1f, %.1f, %.1f" % (key, cell(x), r["attempts"], r["la"] - log2(r["attempts"]), r["L"]) for key, r, x in zip(KEYS, rows, ours[name]))))

long = [next(r for r in tossed.ROWS + tossed.ADDED if r.no == no) for no in (206, 226)]
short = [next(r for r in sized.ROWS if r.no == no) for no in (53, 63)]
for r in long:
    tossed.MASS[r.no] = {h: tossed.mass(r, h) for h in r.honest}
toss, toss_short = tossed.best("I", 13), sized.layout_of(*sized.TOSSED)
pair = lambda x: (x["sent"], x["got"], x["rounds"])
levers = lambda y: (y["cost"][0] / 1e3, y["cost"][1] / 1e3, y["rounds"])
glaze = {"2^64 signatures, joined": [pair(tossed.price(r, k=r.k)) for r in long],
         "2^64 signatures, tossed": [pair(tossed.tossed_price(r, toss)) for r in long],
         "2^44 attempts, joined": [pair(sized.price(r)) for r in short],
         "2^44 attempts, tossed": [pair(sized.price(r, tossed=toss_short)) for r in short],
         "2^44 attempts, on samples with levers": [levers(often(r, 7.5, js=range(1, 6), lever=True)) for r in short]}
print("Glaze, rows 206 and 226, and 53 and 63: form | key: kB sent; received; both, rounds")
for name, rows in glaze.items():
    print("  %s | %s" % (name, " | ".join("%s: %s, %.1f" % (key, cell(x[:2]), x[2]) for key, x in zip(KEYS, rows))))
print("  log2 signatures in 2^44 attempts: " + ", ".join("%s %.1f" % (key, 44 - log2(sized.price(r)["attempts"])) for key, r in zip(KEYS, short)))

print("Glaze less earned responses, kB sent; both directions (a positive figure is a lead of earned responses)")
lead = {(a, b, key): (g[0] - x[0], g[0] + g[1] - sum(x)) for a in ours for b in glaze if a[:4] == b[:4] or "signatures" in b for key, x, g in zip(KEYS, ours[a], glaze[b])}
for a in ours:
    print("  %s: %s" % (a, " | ".join("%s: %s" % (b, ", ".join("%s %+.1f; %+.0f" % (key, *lead[a, b, key]) for key in KEYS)) for b in glaze if (a, b, KEYS[0]) in lead)))

near, far, plain = list(OURS)[:2], list(OURS)[2], [b for b in glaze if "levers" not in b]
late, lever = [b for b in plain if "signatures" in b], list(glaze)[-1]
check("both directions together, at 2^44 attempts: a lead on both keys over the joined and the tossed form", all(lead[a, b, key][1] > 0 for a in near for b in plain for key in KEYS))
check("both directions together, at 2^64: a lead on the narrower key, and none over the tossed form on the wider", all(lead[far, b, "narrower"][1] > 0 for b in late) and lead[far, late[1], "wider"][1] < 0)
check("bytes sent: no lead over the tossed form on the wider key, and none at 2^64", all(lead[a, b, "wider"][0] < 0 for a in near for b in plain if "tossed" in b) and all(lead[far, b, key][0] < 0 for b in late for key in KEYS))
check("bytes sent on the narrower key at 2^44 attempts: a lead over the rows for 2^64 signatures", all(lead[a, b, "narrower"][0] > 0 for a in near for b in late))
check("the tossed row for 2^44 attempts sends less than the row at two bits lost, and under 1.5 kB more than the row at the level", lead[near[0], "2^44 attempts, tossed", "narrower"][0] < 0 < lead[near[1], "2^44 attempts, tossed", "narrower"][0] < 1.5)
check("samples with levers take fewer bytes in both directions together on the wider key, and more on the narrower", all(lead[a, lever, "wider"][1] < 0 < lead[a, lever, "narrower"][1] for a in near))
check("the tossed proof keeps its budget of %.2f nats on both rows for 2^64 signatures" % tossed.BUDGET, all(tossed.added(r, toss["test"], toss["call"]) <= tossed.BUDGET for r in long))
bare = ROWS["wider|two|17|17|none"]
check("control seen to fail: with no key check the wider key takes %.0f kB in both directions, and has no lead over the tossed form" % (bare["kB"] + bare["down"]),
      bare["kB"] + bare["down"] > max(sum(glaze[b][0][:2]) for b in plain if "tossed" in b))
print("%d of %d checks hold" % (sum(checks), len(checks)))
sys.exit(0 if all(checks) else 1)
