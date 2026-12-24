"""The rate of Combine on row 14 of proofs/rime-earned.md under a key that cheaters widen to the norm 19,000 (section 4 of proofs/rime-earned-renewal.md).

Run: python3 earned_renewal_widened.py   (under a minute)
The rate is that of the model of hints and of the bound on z in _rime_earned.py, which adds one deviation to all places of a part. So the added vector is spread evenly over one part.
"""
import json
import sys
from math import hypot, sqrt
from pathlib import Path

import _rime_earned as RE

checks = []
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)
r = json.loads((Path(__file__).resolve().parent/"_rime_earned_rows.json").read_text())["narrower|two|17|25|groups 5"]
pick, own = next(p for p in RE.PICKS if list(p[:2]) == r["pick"]), [sqrt(60*320)*x for x in r["pair"]]      # the honest key, as rime_earned_costs.py prices it on groups
def rate(first=0.0, second=0.0):
    """The chance that the responses to an attempt combine, with further deviations on the two parts."""
    return RE.hint_rate(87, r["sa"], r["sb"], r["sr"], r["m"], tuple(r["filt"]), pick, hypot(round(own[1], -2), second))*RE.box(87, r["s1"], hypot(own[0], first)) - .005
base = rate()
check("control: with no widening the model returns the stored rate, %.4f (%.4f)" % (base, r["c"]), abs(base - r["c"]) < 1e-4)
print("norm | deviation and rate, spread over the second part | over the first part")
for norm in (9500, 19000, 38000):
    d2, d1 = norm*sqrt(59/2048), norm*sqrt(59/1792); print("  %d | %.0f; %.4f | %.0f; %.4f" % (norm, d2, rate(second=d2), d1, rate(first=d1)))
fall = base - rate(second=19000*sqrt(59/2048))
check("at the norm 19,000 the rate falls by %.3f, under 0.03; control seen to fail: the norm 38,000" % fall, 0 < fall < .03 < base - rate(second=38000*sqrt(59/2048)))
print("%d of %d checks hold" % (sum(checks), len(checks)))
sys.exit(0 if all(checks) else 1)
