#!/usr/bin/env python3
"""report.py OUT: statistics of the raw timings in OUT, into bench/results.json, which writeup/gen.py reads."""
import bisect, collections, json, pathlib, re, statistics as st, sys

out, root = pathlib.Path(sys.argv[1]), pathlib.Path(__file__).resolve().parents[3]
COLS = {"base": "x86-64", "v3": "AVX2", "v4": "AVX-512 CPU", "sv4": "all AVX-512", "a64": "aarch64", "a64sha3": "aarch64+sha3",
        "node": "node", "nodea64": "node, aarch64", "chrome": "Chrome", "firefox": "Firefox"}
SUITES = ["P192T", "V192", "V192T", "B192"]
q = lambda v, p: sorted(v)[round(p * (len(v) - 1))]
read = lambda n: (out / n).read_text().strip() if (out / n).exists() else ""
res = {"code": read("code"), "unit": "microseconds", "versions": [read("version-" + n) for n in ("rustc", "node", "nodea64", "chrome", "firefox")],
       "cpu": {}, "noise": {}, "sizes": {}, "wasm_files": {}, "peak_heap": {}, "profile": {}, "times": {}}
for k in ("x86", "a64"):
    res["cpu"][k] = {f: m[1] for f in ("Vendor ID", "Model name", "CPU family", "Model", "BogoMIPS") if (m := re.search(rf"^\s*{f}:\s+(.*)$", read("cpu-" + k), re.M))}
for l in read("size").splitlines():
    n, raw, br = l.split(); res["wasm_files"][n] = {"bytes": int(raw), "brotli": int(br)}
checks, bad, part = {}, [], {}
for c in COLS:
    runs, cal = {}, []
    for kind, f in [(k, f"{c}.{p}.{i}") for k, p in (("core", "core"), ("primitives", "primitives"), ("apps", "tokens"), ("apps", "passwords")) for i in "12"] + [("keys", f"keys.{s}.{i}") for s in SUITES for i in "12" if c == "v3"]:
        for r in (l.split("\t") for l in read(f).splitlines()):
            if len(r) == 2:
                s, n = r[0].split(" size ")
                if res["sizes"].setdefault(s, {}).setdefault(n, int(r[1])) != int(r[1]):
                    if n != "wasm memory": bad.append(f"size differs: {c} {r[0]}")
                    res["sizes"][s][n] = max(res["sizes"][s][n], int(r[1]))
            elif len(r) == 5:
                runs.setdefault(r[0], []).append([float(x) for x in r[4].split(",")]); cal += map(float, r[3].split(","))
                if checks.setdefault(r[0], r[1]) != r[1]: bad.append(f"checksum differs: {c} {r[0]}")
                part[r[0]] = kind
                if kind != "keys": res["peak_heap"].setdefault(r[0], {})[c] = int(r[2])
    if not runs:
        bad.append(f"missing: {c}"); continue
    for n, passes in runs.items():
        if len(set(map(len, passes))) != 1: bad.append(f"samples differ: {c} {n}")
        best = [min(x) for x in zip(*passes)]
        res["times"].setdefault(n, {})[c] = {"median": round(st.median(best), 2), "p10": q(best, .1), "p90": q(best, .9), "mean": round(st.mean(best), 2),
            "samples": len(best), "passes": len(passes), "pass medians": [round(st.median(p), 2) for p in passes]}
    res["noise"][c] = {"calibration p10": q(cal, .1), "median": st.median(cal), "p90": q(cal, .9),
        "pass spread": round(st.median(max(t[c]["pass medians"]) / min(t[c]["pass medians"]) - 1 for t in res["times"].values() if c in t), 4)}
T, Z = res["times"], res["sizes"]
cols = list(COLS)
main = [c for c in cols if c not in ("sv4", "a64sha3")]
bad += [f"missing: {c} {n}" for n, t in T.items() for c in {"core": cols, "keys": ["v3"]}.get(part[n], main) if c not in t and c in res["noise"]]
# The share of the samples in V192 Blind that fall into the Keccak permutations.
for c, prog in {"v3": "x", "a64": "a64", "node": None, "nodea64": None}.items():
    hits = collections.Counter()
    if prog:
        sym = [(int(a, 16), n) for a, k, n in (l.split(" ", 2) for l in read(f"bin/{prog}.sym").splitlines()) if k in "tT"]
        at, zero = [a for a, _ in sym], next((a for a, n in sym if n.startswith("sylvanite_final::calibrate")), 0)
        for x in read("profile-" + c).split():
            i = bisect.bisect(at, int(x) + zero); hits[sym[i - 1][1] if 0 < i < len(at) else "?"] += 1
    else:
        for l in read("profile-" + c).splitlines():
            n, k = l.split("\t"); hits[n] += int(k)
    if not hits:
        bad.append(f"missing: profile {c}"); continue
    share = lambda w: round(sum(k for n, k in hits.items() if w in n) / hits.total(), 3)
    res["profile"][c] = {"samples": hits.total(), "four-lane Keccak": share("f1600x4"), "all Keccak": share("f1600")}
res["problems"] = bad
blind = T.get("V192 blind", {})
bad += [f"passes differ: {c}" for c, v in blind.items() if v["passes"] != blind["v3"]["passes"]] if "v3" in blind else ["missing: v3 V192 blind"]
row = lambda v: "{\n" + ",\n".join(f" {json.dumps(a)}: {json.dumps(b)}" for a, b in v.items()) + "}" if isinstance(v, dict) else json.dumps(v)
open(root / "bench/results.json", "w").write("{" + ",\n".join(f"{json.dumps(k)}: {row(v)}" for k, v in res.items()) + "}\n")
