"""Runs rates.c and the prototype's wallet proof on one core, and prints medians. Its output is rates.out.

Build ../../shared/escrow-ledger-seal first (with --features w512). Then: taskset -c 2 python3 rates.py > rates.out
"""
import os, re, subprocess
from statistics import median
out = lambda c: subprocess.run(c.split(), capture_output=True, text=True, check=True).stdout
os.chdir(os.path.dirname(os.path.abspath(__file__)))
os.makedirs("bin", exist_ok=True)
out("clang -O3 -march=native rates.c -o bin/rates")
print("#", re.search(r"model name\s*: (.*)", open("/proc/cpuinfo").read()).group(1) + ", one core, medians of five runs")
runs = [dict(l.split() for l in out("bin/rates").splitlines()) for _ in range(5)]
assert all(r["encodings_correct"] == r["keel_correct"] == "1" for r in runs)
for k in runs[0]:
    print(k, median(float(r[k]) for r in runs))
assert all(r[k] == "1" for r in runs for k in r if k.endswith("_correct"))
# the prototype with a key per proof and 59 positions: proving without the grind, the check of an upload, and deriving a record
leaf = [out("../../shared/escrow-ledger-seal/target/release/leaf 1 34 0 65535 90 8 2 5") for _ in range(5)]
mid = lambda *ps: round(median(sum(float(re.search(p, t).group(1)) for p in ps) for t in leaf), 1)
print("wallet_proof_ms", mid(r"no grind. ([\d.]+)"))
print("upload_check_ms", mid(r"ses ([\d.]+)", r"verify ([\d.]+)"))
print("record_us", mid(r"rec us ([\d.]+)"))
