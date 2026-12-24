"""Times the six configurations of Section H on one core, and prints medians over seven recursive steps.
Then times the merge of the padded-message prototype of the page on unlinkable re-proofs in the same way.

Build this crate first (run.sh does), and the program reprove in REPROOF below. Then: python3 time.py > time.out
"""
import os
import re
import subprocess
from statistics import median

COUNT = os.path.join(os.environ.get("CARGO_TARGET_DIR", "target"), "release", "count")
REPROOF = "../../../zero-knowledge/statistical-unlinkability/prototype"
REPROVE = os.environ.get("REPROVE", REPROOF + "/target/release/reprove")
TWO_SLOTS = "1:2:1:0:20:12,51,1,1,9,0,480,6,12,56,19,5,12,28,18"
CONFIGURATIONS = [  # shape, inputs, application calls
    ("140,26,20,16,110,564,OT,13", 1, 0),
    ("172,22,18,13,110,523,OTT,9", 1, 0),
    ("252,23,33,17,150,1604,OT,12", 1, 830),
    ("236,22,36,15,177,1475,OO,19", 2, 0),
    ("268,24,27,12,198,1353,OTTT,5", 2, 0),
    ("252,24,39,15,212,1891,OO,19", 2, 300),
]
STEPS = 7

cpu = [l.split(":")[1].strip() for l in open("/proc/cpuinfo") if l.startswith("model name")][0]
print(f"{cpu}, one core, medians of {STEPS} steps, in ms")
print("shape inputs application | prove: total, witness and deferred claim, commitment, g | verify")
for shape, inputs, app in CONFIGURATIONS:
    out = subprocess.run([COUNT, shape, str(inputs), str(app), str(STEPS)], capture_output=True, text=True, check=True,
                         env=dict(os.environ, RAYON_NUM_THREADS="1")).stdout
    steps = [l for l in out.splitlines() if l.startswith("rerand")]
    field = lambda name: median(float(re.search(name + r" ([0-9.]+)", l).group(1)) for l in steps)
    checks = [float(x) for x in re.findall(r"check true +([0-9.]+) ms", out)][1:]
    assert len(steps) == len(checks) == STEPS
    total, deferral = field("total"), field("deferral")
    print(f"{shape} {inputs} {app} | {total:.0f}, {deferral:.0f} ({100 * deferral / total:.0f}%), "
          f"{field('commit'):.0f}, {field('pin g'):.0f} | {median(checks):.1f}", flush=True)

out = subprocess.run([REPROVE, TWO_SLOTS], capture_output=True, text=True, check=True,
                     env=dict(os.environ, RAYON_NUM_THREADS="1", REPS=str(STEPS))).stdout
step = re.search(r"inputs 2 step (\d+) ms check ([0-9.]+) ms", out)
print(f"padded-message prototype, two inputs | prove {step.group(1)} | verify {step.group(2)}")
