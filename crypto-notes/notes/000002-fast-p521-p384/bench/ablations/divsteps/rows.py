#!/usr/bin/env python3
"""rows.py steps.txt times.txt > divsteps.csv: medians over the runs, and for each form its best order"""
import collections, csv, statistics, sys
out = csv.writer(sys.stdout, lineterminator="\n")
out.writerow("comparison curve backend op form base scenario cycles ns ratio spread runs how".split())
NAME = dict(half="half-delta", flag="half-delta; thirteen instructions", word="period three; both signs in a word", byte="period three; byte")
def row(comparison, curve, backend, op, form, base, v, b, how):
    m = statistics.median(v)
    out.writerow([comparison, curve, backend, op, form, base, "warm", f"{m:.2f}" if m < 10 else f"{m:.1f}" if m < 1000 else round(m), "",
                  f"{m / statistics.median(b):.4f}", f"{(max(v) - min(v)) / m:.3f}", len(v), how])
steps, T = collections.defaultdict(list), collections.defaultdict(list)
for form, order, cycles in map(str.split, open(sys.argv[1])): steps[form, order].append(float(cycles))
steps = {form: min((v for k, v in steps.items() if k[0] == form), key=statistics.median) for form in NAME}
for name, curve, op, cycles in map(str.split, open(sys.argv[2])): T[name, curve, op].append(float(cycles))
assert all(len(T[f"{form}{bare}:{order}", curve, op]) == len(T["code:0", curve, op]) > 0 for form in NAME for bare in ("", "-bare")
           for order in range(9) for curve in ("P-384", "P-521") for op in ("inversion", "batch")), "runs are missing"
best = lambda form, curve, op: min((v for k, v in T.items() if k[0].split(":")[0] == form and k[1:] == (curve, op)), key=statistics.median)
for form in NAME: row("step", "", "x86-64", "step", NAME[form], NAME["half"], steps[form], steps["half"], "six steps in a loop; best of three searched orders")
for curve in "P-384", "P-521":
    for form in NAME:
        row("rule", curve, "ifma", "inversion", NAME[form], "the code", best(form, curve, "inversion"), T["code:0", curve, "inversion"], "best of nine orders")
        row("batch", curve, "ifma", "batch", NAME[form], "without vector instructions", best(form, curve, "batch"), best(form + "-bare", curve, "batch"), "best of nine orders")
        row("batch", curve, "ifma", "batch", NAME[form] + "; without vector instructions", "without vector instructions", *[best(form + "-bare", curve, "batch")] * 2, "best of nine orders")
        row("scatter", curve, "ifma", "inversion", NAME[form], "the other search", *sorted((T[f"{form}:{n}", curve, "inversion"] for n in (7, 8)), key=statistics.median, reverse=True), "two searches of the whole loop")
    three = min(best("byte", curve, "inversion"), best("word", curve, "inversion"), key=statistics.median)
    half, batch = best("half", curve, "inversion"), statistics.median(best("half", curve, "batch"))
    fit = [x - batch + 18 * batch / 51 if curve == "P-384" else x - 25 * batch / 51 for x in half]        # the loop makes one turn more than there are batches
    row("gain", curve, "ifma", "inversion", "half-delta", "best period three", half, three, "18 or 24 batches of 51 steps")
    row("gain", curve, "ifma", "inversion", "half-delta; fitted batches", "best period three", fit, three, "computed for 17 batches of 52 steps or 24 of 50")
    row("gain", curve, "ifma", "inversion", "thirteen instructions", "half-delta", best("flag", curve, "inversion"), half, "best of nine orders")
    row("rule", curve, "ifma", "inversion", "the code", "the code", *[T["code:0", curve, "inversion"]] * 2, "as in asm/")
    for form, name in ("the code", "code:0"), ("the code; without vector instructions", "code-bare:0"):
        row("batch", curve, "ifma", "batch", form, "the code; without vector instructions", T[name, curve, "batch"], T["code-bare:0", curve, "batch"], "as in asm/")
    for b, op in [(b, "inversion") for b in ("ifma", "ifma128", "mulx")] + [("ifma", "pair256"), ("ifma", "pair512")]:
        row("order", curve, b, op, "generator's order", "the code", T["plain-" + b, curve, op], T[b, curve, op], "PLAIN=1")
    row("order", curve, "ifma", "inversion", "generator's order; over one found on the core", "best order", T["byte:0", curve, "inversion"], best("byte", curve, "inversion"), "best of nine orders")
    for op, form in ("two", "one after the other"), ("pair256", "as one; 256 bits"), ("pair512", "as one; 512 bits"):
        row("pair", curve, "ifma", "two inversions", form, "one inversion", T["ifma", curve, op], T["ifma", curve, "inversion"], "one of six in a chain; modulo p and n")
    row("divide", curve, "ifma", "division", "DIVIDE", "one inversion", T["ifma", curve, "divide"], T["ifma", curve, "inversion"], "one of six in a chain; modulo p")
    for b in "ifma", "programs", "ifma128", "avx2", "mulx", "portable":
        name = "ifma without routines" if b == "programs" else b
        for call in "keygen", "sign", "ecdh":
            row("call", curve, name, call, "whole call", "whole call", *[T[b, curve, call]] * 2, "back to back")
            row("share", curve, name, call, "one inversion", "whole call", T[b, curve, "inversion"], T[b, curve, call], "timed apart")
        if b == "programs": continue
        row("backend", curve, b, "inversion", "inversion", "ifma", T[b, curve, "inversion"], T["ifma", curve, "inversion"], "one of ten in a chain; modulo p")
        bits = int(curve[2:])
        row("power", curve, b, "inversion", f"{bits} squarings", "inversion", [bits * x for x in T[b, curve, "squaring"]], T[b, curve, "inversion"], "from a chain of SQR on one element")
        for form, v in ("full count", T[b, curve, "full"]), ("leaves at g = 0", T[b, curve, "early"]), ("checked candidate; compiled C", T["checked", curve, "early"]):
            row("public", curve, b, "inversion", form, "full count", v, T[b, curve, "full"], "one of 32 random numbers; modulo p")
    refused = T["checked", curve, "refused"]
    out.writerow(["refused", curve, "portable", "inversion", "checked candidate; compiled C", "", "warm", "", "", "", "", len(refused), f"{min(refused):.0f} to {max(refused):.0f} of about 199000 random numbers; modulo p or n"])
