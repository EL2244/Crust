#!/usr/bin/env python3
"""steps.py: measures the steps of a test in the reductions (Proof/Leak/Bounds/*/{OmuFast,GuessSharp})
and writes lean/Sylvanite/Spec/ParSteps.lean."""
import json, os, pathlib, re, subprocess
from concurrent.futures import ThreadPoolExecutor
ROOT = pathlib.Path(__file__).resolve().parents[2]; L = ROOT / "lean"
par = {k: int(v) for k, v in re.findall(r"abbrev (\w+) : Nat := (\d+)", (L / "Sylvanite/Spec/Par.lean").read_text())}
env = dict(l.split("=", 1) for l in subprocess.run([ROOT / "tools/lk", "env", "env"], capture_output=True, text=True).stdout.splitlines() if "=" in l)
if os.environ.get("BUILT"): env["LEAN_PATH"] = os.environ["BUILT"] + ":" + env["LEAN_PATH"]  # another build of the tree
jobs = [(s, f) for s in json.load(open(ROOT / "params/suites.json"))["suites"] for f in ("OmuFast", "GuessSharp")]
below = ["Sylvanite.Spec.ParSteps"] + [f"Sylvanite.Proof.Leak.Bounds.{s['name']}.{f}" for s, _ in jobs for f in ("OmuServe", "Guess")]
subprocess.run([*os.environ.get("BUILD", "tools/lk build").split(), *below], cwd=ROOT, capture_output=True, check=True)
run = lambda j: subprocess.run(["lean", f"Sylvanite/Proof/Leak/Bounds/{j[0]['name']}/{j[1]}.lean"], cwd=L, env=env, capture_output=True, text=True).stdout
up = lambda x, k: -(-x // k) * k
m = {}
for (s, f), out in zip(jobs, ThreadPoolExecutor(3).map(run, jobs)):
    t = "T" * (s["tau"] - 1); slope = dict(fast_test=(10, 75), fast_judge=(2, 2), quick=(205, 270))
    found = re.findall(r"\.(fast_test|fast_judge|quick|fast_long|quick_long)(\d*): ⟨(?:\d+\*l)?\+(\d+),", out); assert len(found) > 10, (s["name"], f, out[:300])
    for n, k, v in found:
        key = n + t * (n != "fast_judge"); m[key] = max(m.get(key, 0), int(v) - (slope[n][len(t)] << int(k) if k else 0))
D, F = par["digestBytes"], par["fpBytes"]; test, tags, judge, quick = 32 + D, 65 * (24 + D), 40 + D + F, 72 + 2 * D + F
v = dict(stepsTest=up(m["fast_test"], 1000), stepsTestT=up(m["fast_testT"], 10000), stepsLong=up(m["fast_long"], 1000), stepsLongT=up(m["fast_longT"], 10000),
         stepsJudge=up(m["fast_judge"], 256), stepsQuick=up(m["quick"], 10 ** 5), stepsQuickT=up(m["quickT"], 10 ** 6), stepsQuickLong=up(m["quick_long"], 10 ** 5),
         stepsQuickLongT=up(m["quick_longT"], 10 ** 5), bytesTest=test, bytesTags=tags, bytesJudge=judge, bytesQuick=quick)
base = lambda s, h, b: s + 697 * b + 2642 * h; rest = 698 * (D + F + 2) + 350; J = base(v["stepsJudge"] + 256, 1, judge + 256)
v["rateTest"] = up(base(v["stepsTest"] + 1280, 1, test + 256) + J + D * (54 + 697 * 8) + rest, 10 ** 5)
v["rateTestT"] = up(base(v["stepsTestT"] + 9600, 66, test + tags + 67 * 128) + J + D * (154 + 697 * 138) + rest, 10 ** 6)
v["rateLong"] = up(base(v["stepsLongT"], 66, test + tags + 67 * 65536) + J + 4 * 65535 * 698 + D * 47 + rest, 10 ** 7)
v["priceTest"], v["priceTestT"] = -(-(v["rateTest"] + 9 * 10 ** 7) >> 25), -(-(v["rateTestT"] + v["stepsQuickT"] + 9 * 10 ** 7) >> 26)
DOC = dict(priceTest="The prices of Spec/Cost/Sharp, in units of 2^25 (2^26) steps.", stepsTest="Steps of a test and of its verdict in omu.rs, without (with) tags, and for long strings.", stepsQuick="The same in guess.rs.",
           bytesTest="Bytes hashed, besides the inputs.", rateTest="Steps of a test with its hash calls.")
o = "/-! Measured costs of the reductions. Written by tools/gen/steps.py; do not edit. -/\nnamespace Sylvanite.Par\n\n"
for k, x in v.items(): o += ("/-- %s -/\n" % DOC[k] if k in DOC else "") + f"abbrev {k} : Nat := {x}\n"
(L / "Sylvanite/Spec/ParSteps.lean").write_text(o + "\nend Sylvanite.Par\n"); print(m, v)
