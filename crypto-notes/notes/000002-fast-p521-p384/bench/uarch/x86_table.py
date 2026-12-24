#!/usr/bin/env python3
"""Writes the table of README.md between the comments "prices" from results/prices-CORE.csv."""
import csv, os, re

HERE = os.path.dirname(os.path.abspath(__file__))
CORES = {"cascade-lake": "Cascade Lake", "ice-lake": "Ice Lake", "granite-rapids": "Granite Rapids", "zen-3": "Zen 3", "zen-4": "Zen 4", "zen-5": "Zen 5"}
data = {c: {(r["test"], r["mode"]): float(r["cycles_each"]) for r in csv.DictReader(l for l in open(f"{HERE}/results/prices-{c}.csv") if l[0] != "#")} for c in CORES}
show = lambda x: f"{round(x, 1):g}" if x < 30 else f"{x:.0f}"
rate = lambda d, t: 1 / d[t, "throughput"]
wide = lambda f: lambda d: ", ".join(x for x in (attempt(f, d, b) for b in (128, 256, 512)) if x)


def attempt(f, *args):
    try:
        return show(f(*args))
    except KeyError:
        return ""


beyond = lambda first, alone, then, tail="": wide(lambda d, b: max(0, d[f"{first}>{then}{tail}_{b}", "latency"] - d[f"{alone}_{b}", "latency"] - d[f"{then}_{b}", "latency"]))
ROWS = [("*per cycle*", None),
        ("zeroing xor (issue width)", lambda d: show(rate(d, "zero")))] + [
        (k, lambda d, k=k: show(rate(d, k))) for k in ("add", "mulx", "shlx", "shld", "bzhi")] + [
        ("adcx, adox and shlx together", lambda d: show(1 / d["adcx+adox+shlx", "mix"]))] + [
        (n, wide(lambda d, b, k=k: rate(d, f"{k}_{b}"))) for k, n in dict(madd="vpmadd52luq", mul="vpmuludq", add="vpaddq", shift="vpsrlq", shuffle="vpshufd", align="valignq", load="vector load", store="vector store").items()] + [
        ("vpmadd52luq and vpaddq, one to one", wide(lambda d, b: 1 / d[f"madd+add_{b}", "mix"])),
        ("*latency, cycles*", None),
        ("mulx: low word, high word", lambda d: show(d["mulx_low", "latency"]) + ", " + show(d["mulx_high", "latency"]))] + [
        (n, wide(lambda d, b, k=k: d[f"{k}_{b}", "latency"])) for k, n in dict(madd_sum="vpmadd52luq", mul="vpmuludq", add="vpaddq", align="valignq", permt2="vpermt2q").items()] + [
        ("vpermq (256, 512)", wide(lambda d, b: d[f"perm_{b}", "latency"])),
        ("beyond the sum: vpmadd52luq, vpaddq", beyond("madd", "madd_sum", "add", ">sum")), ("beyond the sum: vpmadd52luq, vpsrlq", beyond("madd", "madd_sum", "shift", ">sum")),
        ("beyond the sum: vpmuludq, vpaddq", beyond("mul", "mul", "add")), ("beyond the sum: vpmuludq, vpsrlq", beyond("mul", "mul", "shift")),
        ("store, then load of the same width", wide(lambda d, b: d[f"whole_{b}", "forward"])),
        ("store, then load of its high half (256, 512)", wide(lambda d, b: d[f"high_half_{b}", "forward"])),
        ("two stores, then a load across them", wide(lambda d, b: d[f"across_two_stores_{b}", "forward"])),
        ("*cycles an instruction*", None),
        ("FMA on normal numbers", wide(lambda d, b: d[f"fma_normal_{b}", "subnormal"])),
        ("FMA with a subnormal factor", wide(lambda d, b: d[f"fma_operand_{b}", "subnormal"])),
        ("vmulpd with a subnormal result", wide(lambda d, b: d[f"mul_result_{b}", "subnormal"]))]
lines = ["| | " + " | ".join(CORES.values()) + " |", "|---" + "|--:" * len(CORES) + "|"]
lines += [f"| {name} | " + " | ".join((f(data[c]) or "–") if f else "" for c in CORES) + " |" for name, f in ROWS]
path = f"{HERE}/README.md"
text = open(path).read()
open(path, "w").write(re.sub(r"(?s)<!-- prices -->.*<!-- /prices -->", lambda m: "<!-- prices -->\n" + "\n".join(lines) + "\n<!-- /prices -->", text))
