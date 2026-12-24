"""What bound sessions add to Rime with earned responses, and what copied credits cost in the bound.

Run: python3 earned_copies_costs.py
Rows are those of rime_earned_costs.py. The bytes of a session grow by handles and tags, and the model of a row already pays a refinement for each attempt.
The rounds of a row hold with spare sessions ready. A new set has none, so its count adds three rounds for each session, or two if the Commits were made ahead. No wait for credit is counted.
"""
import json
from math import log2
from pathlib import Path

import _rime_earned as RE

R = json.load(open(Path(__file__).resolve().parent / "_rime_earned_rows.json"))
ROWS = {2: "rated||13|13|sample|44|1.25", 10: "narrower|two|17|17|sample", 12: "narrower|two|13|19|none", 14: "narrower|two|17|25|groups 5"}
ALL = list(ROWS.values()) + ["rated||9|9|sample|44|1.25", "rated||17|17|sample|44|1.25", "stock||13|13|sample", "rated||7|10|sample", "rated||11|13|sample", "stock 87|two|13|13|sample", "stock 87|level|17|17|sample",
                             "wider|two|17|17|sample", "narrower|level|25|25|sample", "narrower|two|13|19|groups 3", "narrower|level|17|25|groups 5", "wider|level|17|25|groups 5"]
PRINTED = {2: (395, 400, 1.0), 10: (41.9, 48, 2.0), 12: (84.8, 89, 2.0), 14: (511, 518, 2.0)}
LISTED = {2: 205.0}  # the price of this row's instance in security/margins.md; the field P of rows on rated widths is 204, the level at which the search sizes them
checks = []
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name)
def load(n): r = dict(R[ROWS[n]]); r["at"] = tuple(r["at"]); r["pick"] = tuple(r["pick"]); return r
def added(T, fixed):
    """Bytes for a session. Sent: the next handle, and tags at Open and Refine, and at Reveal for a fixed set. Received: the own handle, the list of handles and two sums of tags, less the tags that Sign held."""
    return 32 + 32 * (T - 1) * (3 if fixed else 2), 32 * (T + 1) + 64 - (0 if fixed else 32 * (T - 1))
def lost(r, copies): return RE.exact(dict(r, D=r["D"] / (1 + copies * 16 * r["D"] / 2.0 ** 44)))["mlwe"]

if __name__ == "__main__":
    print("row; kB sent, received as printed; bound; added in %; bits lost at 0, 2^24, 2^30, 2^32, 2^34, 2^36 copied credits; with no credit left (Q = Q_a)")
    for n in ROWS:
        r = load(n); up, down = (x * r["sessions"] / 1e3 for x in added(r["T"], r["N"] == r["T"])); base = lost(r, 0)
        print("%d; %.1f, %.1f; %.1f, %.1f; %.1f, %.1f; %s; %.1f" % (n, r["kB"], r["down"], r["kB"] + up, r["down"] + down, 100 * up / r["kB"], 100 * down / r["down"],
              ", ".join("%.2f" % lost(r, c) for c in (0, 2 ** 24, 2 ** 30, 2 ** 32, 2 ** 34, 2 ** 36)), RE.exact(dict(r, D=1))["mlwe"]))
        check("row %d returns its printed bytes and loss" % n, abs(r["kB"] - PRINTED[n][0]) < .5 and abs(r["down"] - PRINTED[n][1]) < .5 and abs(base - PRINTED[n][2]) < .06)
        check("row %d: filler is under 0.1%% of an attempt" % n, (1 - r["ok"]) * 231 / r["b"] < 1e-3)
        room = LISTED.get(n, r["P"]) - 203.8 - RE.exact(dict(r, D=1))["mlwe"]
        print("   room over ML-DSA-65's level at Q = Q_a: %.1f bits; Q_a is reached at 2^%.1f copied credits; received with no saving at Sign: %.1f%%" % (room, log2((r["D"] - 1) * 2.0 ** 44 / (16 * r["D"])), 100 * (32 * r["T"] + (96 if r["N"] == r["T"] else 64)) * r["sessions"] / 1e3 / r["down"]))
    share = sorted(100 * added(r["T"], r["N"] == r["T"])[0] * r["sessions"] / 1e3 / r["kB"] for r in map(R.get, ALL))
    print("bytes sent rise by %.2f to %.1f%% over the 16 rows; pairs of honest parties at 19 and 25: 2^%.1f, 2^%.1f" % (share[0], share[-1], log2(171), log2(300)))
    r = load(14); print("a new set on row 14: %.0f rounds, or %.0f with Commits ahead" % (r["rounds"] + 3 * r["sessions"], r["rounds"] + 2 * r["sessions"]))
    check("a control: a row with half its price loses more", lost(dict(load(14), D=57), 0) > 2.2)
    print("%d of %d checks hold" % (sum(checks), len(checks)))
