"""Rime with earned responses on ML-DSA-65, for a fixed set of T signers under 2^44 attempts: what the attempts of Table 7 in proofs/rime-earned.md count.

Run: python3 rime_earned_attempts.py
Each row is priced again at its stored shape (_rime_earned_rows.json), on the model of rime_earned_costs.py. An attempt passes all T tests with chance p = share / M^T, where the share
holds the attempts that reach the tests, and the verifier accepts a response with chance c. The share and c are rates of the model. A session opens K attempts. The model answers one
passing attempt on each of four slots, and the specification has no slots. The bounds on local nonces count 1 / p, and tour.md, map.md and Table 7 give the count on four slots.
Part 2 sets the model beside the runs in benchmarks/rows/rime-earned.jsonl, at the two sizes that the crate has. The standard errors in brackets leave out the spread between keys.
Part 3 gives the spread of a mean in Table 11 there, for sessions that sign independently.
"""
import json
import sys
from math import exp, sqrt

import rime_earned_costs as RC

S, model, good = json.loads(RC.STORE.read_text()), {}, []
print("1. T | M; M^T; share; c | attempts for a pass of all tests; for a signature, one at a time | K | in sessions: on four slots; with none | stored")
for T in (9, 11, 13, 17):
    j = ("rated", "", T, T, "sample", 44, 1.25)
    old = S[RC.name(j)]
    r = RC.row(*j, first=old)
    p, c, K = r["live"] * exp(-T * r["lm"]), r["c"], r["K"]
    model[T] = p, c, K / (1 - (1 - p * c) ** K)
    print("%d | %.4f; %.1f; %.3f; %.3f | %.1f; %.1f | %d | %.1f; %.1f | %.1f" % (T, exp(r["lm"]), exp(T * r["lm"]), r["live"], c, 1 / p, 1 / (p * c), K, r["attempts"], model[T][2], old["attempts"]))
    good.append(r["ask"] == 4 and abs(r["attempts"] / old["attempts"] - 1) < .001)
print("ok  " if all(good) else "FAIL", "each row returns its stored count")
x = RC.row("rated", "", 17, 17, "sample", 45, 1.25, first=old)["attempts"]
good.append(x / old["attempts"] > 1.05)
print("ok  " if good[-1] else "FAIL", "control: for 2^45 attempts the shape at 17 of 17 takes %.0f" % x)

runs, rows = {}, [json.loads(x) for x in (RC.STORE.parent / "../../../benchmarks/rows/rime-earned.jsonl").read_text().splitlines()]
for v in rows:
    s = v["setting"]
    if s.get("row") in (1, 2) and s.get("format") == 65 and v["what"] in ("accept", "attempts", "responses", "sessions"):
        runs.setdefault((s["t"], s.get("check", "short")), {})[v["what"]] = v["value"], v["runs"]
print("2. T, check of the key | signatures | chance of a pass: run; p | signatures over responses: run; c | attempts: run; the model with no slots, and its excess")
for (T, check), v in sorted(runs.items()):
    (a, tried), (y, n), (p, c, z) = v["accept"], v["attempts"], model[T]
    print("%d, %s | %d | %.5f (%.5f); %.5f | %.2f; %.2f | %.1f (%.1f); %.1f, %+.0f%%" % (T, check, n, a, sqrt(a * (1 - a) / tried), p, 1 / v["responses"][0], c, y, y * sqrt((1 - 1 / v["sessions"][0]) / n), z, 100 * (z / y - 1)))
x = [sqrt((1 - 1 / v["value"]) / v["runs"]) for v in rows if v["what"] == "sessions" and "check" not in v["setting"]]
print("3. deviation of a mean over the signatures of a run, on the %d rows of Table 11: %.1f to %.1f%%" % (len(x), 100 * min(x), 100 * max(x)))
sys.exit(0 if all(good) else 1)
