"""What jointly secret polynomials of the nonce gain and cost, if each attempt pays for them (ideas/test-hidden/glaze.md, The other middle roads).

Run: python3 reject-partly-joint.py   (seconds)
Gain: the bound on attempts for free inputs, by free() in part 3 of reject.py at the best cut, with the shift shortened by the ratios
that reject.out prints, read at both ends of their rounding. The discount stays that of the whole shift. A bound under 1 is void.
Cost: the measured bytes of a session that makes joint nonces at 17 of 25, spread evenly over its attempts and 11 polynomials, beside
Glaze's attempt (its cells and its share of a measured pool). The rows are those of benchmarks/rows. The even spread is a low
count for few polynomials, which would bear the fixed part of a session alone.
Check: at the cut 8 the whole shift returns the bounds of reject.out. Control: a shift longer by 1% does not.
"""
import json
import re
from math import exp
from pathlib import Path

HERE = Path(__file__).resolve().parent
text, R = (HERE / "reject.py").read_text(), {"__file__": str(HERE / "reject.py")}
exec(text.split("# ---- 1. Boxes")[0] + "check = lambda *a: None\nphi =" + text.split("\nphi =")[1].split("def clipped")[0], R)
stored = (HERE / "reject.out").read_text()
bound = lambda t, ratio: max(1, exp(max(R["free"](t, k / 100, b0=ratio * R["b0"]) for k in range(500, 850))))


def rows(name, what, **setting):
    lines = map(json.loads, (HERE.parents[2] / "benchmarks" / "rows" / (name + ".jsonl")).read_text().splitlines())
    return [(x["setting"], x["value"]) for x in lines if x["what"] == what and all(x["setting"].get(k) == v for k, v in setting.items())]


printed = [float(re.search(r"^  %d \| +([\d.]+) +\S+ \| +[\d.]+ +[\d.]+ \| +[\d.]+ +[\d.]+$" % t, stored, re.M).group(1)) for t in (13, 17)]
meets = lambda ratio: all(abs(exp(R["free"](t, b0=ratio * R["b0"])) / x - 1) < 1e-4 for t, x in zip((13, 17), printed))
ok = meets(1) and not meets(1.01)
block, batch = (x[1] / x[0]["batch"] / 11e3 for x in (rows("block-sessions-ring", "bytes-first", t=17)[0],
                                                     rows("moulin-unaided", "bytes-first", t=17, batch=32, key="standard", products=None)[0]))
glaze = [(v / s["pool"] + 192 * s.get("cell-bits", 10)) / 1e3 for s, v in rows("glaze", "bytes-pool", coins="engine")]
print("kB for one polynomial and attempt: %.0f in blocks of 238, %.0f in batches of 32; Glaze's attempt: %.1f to %.1f" % (block, batch, min(glaze), max(glaze)))
print("an attempt with one joint polynomial, in blocks, over Glaze's attempt: %.0f to %.0f" % (1 + block / max(glaze), 1 + block / min(glaze)))
print("bound with no joint polynomial: %.0f attempts at 13 signers, %.0f at 17" % (bound(13, 1), bound(17, 1)))
print("key part on the joint polynomials | count, ratio | the bound falls by a factor of: 13 signers; 17 | least factor in bytes | MB for the joint part at the bound, in blocks: 13; 17")
for name in ("stock deviation", "any deviation", "any deviation, hints moved"):
    for r, ratio in zip((1, 2, 3, 6), map(float, re.search("^      %s: (.*)$" % name, stored, re.M).group(1).split(", "))):
        ends = [bound(t, 1) / bound(t, ratio + d) for t in (13, 17) for d in (0.0005, -0.0005)]
        ok = ok and (r > 1 or max(ends) < 1 + block / max(glaze))
        print("%s | %d, %.3f | %.3g to %.3g; %.3g to %.3g | %.0f | %.2g; %.2g" % (
            name, r, ratio, *ends, 1 + r * block / max(glaze), *(bound(t, ratio) * r * block / 1e3 for t in (13, 17))))
print("a signature in blocks with all polynomials joint: %.1f MB" % (rows("block-sessions-ring", "bytes-later", t=17)[0][1] / 1e6))
print("all checks and controls hold" if ok else "A CHECK OR A CONTROL FAILS")
