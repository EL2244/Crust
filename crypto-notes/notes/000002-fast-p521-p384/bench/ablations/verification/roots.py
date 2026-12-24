#!/usr/bin/env python3
"""roots.py [RESULTS]: the quotients that the text quotes from results/MACHINE/roots.csv, in time on Intel's cores and in cycles on the others."""
import csv, glob, os, sys
top = sys.argv[1] if len(sys.argv) > 1 else os.path.dirname(os.path.abspath(__file__)) + "/../results"
T = {}
for path in sorted(glob.glob(top + "/*/roots.csv")):
    machine = path.split("/")[-2]
    for r in csv.DictReader(open(path)):
        t = T.setdefault((r["curve"], "detected" if r["backend"] == "detected" else "general"), {}).setdefault(machine, {})
        t[r["form"]] = float(r["ns" if machine.endswith(("lake", "rapids")) else "cycles"])
        t["cycles " + r["form"]] = float(r["cycles"])
for name in "further", "programs":                      # a claim over a verification; a doubling by TWICE
    for path in glob.glob(f"{top}/*/{name}.csv"):
        machine = path.split("/")[-2]
        R = {(r["curve"], r["backend"], r["op"], r["form"]): r for r in csv.DictReader(open(path)) if r["scenario"] == "warm"}
        unit = "ns" if machine.endswith(("lake", "rapids")) else "cycles"
        for (curve, backend), by in T.items():
            b = {"detected": ("detected", "ifma"), "general": ("words" if "neoverse" in machine else "mulx",) * 2}[backend][name == "programs"]
            if machine in by and (curve, b, "call", "claim") in R:
                by[machine]["claim"] = float(R[curve, b, "call", "claim"][unit]) / float(R[curve, b, "call", "verification"][unit])
            if machine in by and (curve, b, "doubling", "code") in R:
                by[machine]["doubling"] = float(R[curve, b, "doubling", "code"]["cycles"])


def show(curve, backend, name, f, digits=2, needs="verify"):
    print(f"| {name} |", " | ".join(f"{f(t):.{digits}f}" if needs in t else "" for t in T[curve, backend].values()), "|")


for curve, forms, base in ("P-384", ("branch", "lossy"), "exact"), ("P-521", ("ten limbs", "halves"), "eleven limbs"):
    print(f"\n| {curve} |", " | ".join(T[curve, "detected"]), "|")
    for side in (1, 2) if curve == "P-384" else (4, 8):
        show(curve, "detected", f"cycles of a step, {base} in {side}", lambda t: t[f"cycles {base} in {side}"], 0)
        for form in forms:
            show(curve, "detected", f"step, {form} over {base} in {side}", lambda t: t[f"{form} in {side}"] / t[f"{base} in {side}"])
    for backend in "detected", "general":
        some = next(iter(T[curve, backend].values()))
        for form in (f for f in some if " in " in f and " of " in f and not f.startswith("cycles")):
            show(curve, backend, f"{form} over decompress, {backend}", lambda t: t[form] / t["decompress of " + form.split()[-1]])
    one, two = ("branch in 1 of 1", "lossy in 2 of 2") if curve == "P-384" else ("halves in 4 of 1", "halves in 4 of 2")
    show(curve, "detected", f"a pair over one root ({two}, {one})", lambda t: 2 * t[two] / t[one])
    show(curve, "detected", f"thousand cycles: one root ({one})", lambda t: t["cycles " + one] / 1e3, 1)
    show(curve, "detected", f"thousand cycles: a pair ({two})", lambda t: t["cycles " + two] / 500, 1)
    show(curve, "general", f"a pair ({two}) over one root of decompress, general", lambda t: 2 * t[two] / t["decompress of 1"])
    for backend in "detected", "general":
        show(curve, backend, f"speed of even parity over verification, {backend}", lambda t: t["verify"] / t["verify_even"])
        mixed = (curve, backend) == ("P-521", "general")    # roots in IFMA beside a call in general registers are no case
        if not mixed: show(curve, backend, f"the same with the root replaced ({one}; estimate)", lambda t: t["verify"] / (t["verify_even"] - t["decompress of 1"] + t[one]))
        for pair in ("decompress of 2", two)[:2 - mixed]:
            show(curve, backend, f"speed of a claim with a pair of roots ({pair}; estimate) over verification, {backend}",
                 lambda t: 1 / (t["claim"] + 2 * t[pair] / t["verify"]), needs="claim")
            show(curve, backend, f"a pair ({pair}) in doublings, {backend}", lambda t: 2 * t["cycles " + pair] / t["doubling"], 0, "doubling")
    show(curve, "general", "thousand cycles: decompress of 1, general", lambda t: t["cycles decompress of 1"] / 1e3, 1)
    show(curve, "detected", "decompress: a pair over one, detected", lambda t: 2 * t["decompress of 2"] / t["decompress of 1"])
