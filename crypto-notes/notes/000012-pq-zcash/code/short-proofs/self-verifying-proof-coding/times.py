"""Sets the measured times of the four variants side by side, from ../../systems/build-timings/*.out."""

import os
import re

FOLDER = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../systems/build-timings")


def read(name):
    text = open(f"{FOLDER}/{name}.out").read()
    mean = lambda key: sum(v := [float(x) for x in re.findall(rf"^{key}: (\S+)", text, re.M)]) / len(v)
    wide = float(re.search(r"^500 payments: (\S+)", text, re.M).group(1))
    keys = ["before approval", "after approval", "rerandomize and seal", "verify mergeable", "verify block"]
    return [mean(k) for k in keys] + [wide]


base = read("seeded")
print("variant    before after close s | verify ms | 500 payments s | against 81 kB: wallet, close, 500 payments")
for name in ["seeded", "johnson", "cube-root", "unique"]:
    b, a, c, v, w, n = read(name)
    ratios = (b + a) / (base[0] + base[1]), c / base[2], n / base[5]
    print(
        f"{name:10} {b:.2f} {a:.2f} {c:.2f} | {1e3 * v:.0f} {1e3 * w:.0f} | {n:.1f} | "
        + " ".join(f"{r:.2f}" for r in ratios)
    )
print("variant    two ten-year-old notes s | memory MB: one payment in a new process, 500 payments")
for name in ["seeded", "johnson", "cube-root", "unique"]:
    text = open(f"{FOLDER}/{name}.out").read()
    old = float(re.search(r"^2054 lookups: before approval ([\d.]+),", text, re.M).group(1)) + read(name)[1]
    cold = max(int(x) for x in re.findall(r"^start [\d.]+,.* memory (\d+) MB", text, re.M))
    wide = re.search(r"^500 payments: .* memory (\d+) MB", text, re.M).group(1)
    print(f"{name:10} {old:.2f} | {cold} {wide}")
