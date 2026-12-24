"""Work on coverings with streams from Keccak (proofs/seed-engine-coverings-adaptive.md), in the model of coverings_costs.py.

Run:  python3 coverings_adaptive_work.py      (about two minutes)
The model is run three times: as printed, and with streams at 0.45 GB/s (KMAC on one lane, as the engine's file counts it and unit_rates.py measures it) and at the rate on four lanes in the engine's rows (section 4 of cores_engine.out).
"""
import contextlib
import io
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROWS = [(s, 25, 8, d) for s in ("Frazil", "Serac", "Yedoma") for d in (8, 9, 10, 11)] + [(s, 21, 8, 8) for s in ("Frazil", "Serac", "Yedoma")] + [(s, 34, 11, d) for s in ("Frazil", "Serac") for d in (14, 15)] + [("Serac", 20, 8, 8)]
if len(sys.argv) == 1:
    from _cores import AES
    four = float(re.search(r"in the rows on Keccak [\d.]+ and ([\d.]+)", (HERE / "cores_engine.out").read_text())[1])
    out = [[float(y) for y in subprocess.run([sys.executable, __file__, x], capture_output=True, text=True, check=True).stdout.split()] for x in ("1", "10.37", "%.2f" % (AES / 8e9 / four))]
    for i, (s, M, f, d) in enumerate(ROWS):
        print("%s, %d holders, f = %d, d = %d: %.0f kB sent; core-seconds on AES %.3g, at 0.45 GB/s %.3g, at %.2f GB/s %.3g" % (s, M, f, d, out[0][2 * i], out[0][2 * i + 1], out[1][2 * i + 1], four, out[2][2 * i + 1]))
    got = ["%.0f; %.2g" % (out[0][2 * i], out[0][2 * i + 1]) for i in (0, 2, 6, 8, 10, 16, 18)]
    ok = got == ["22; 47", "32; 2.4", "54; 2", "46; 91", "73; 3.4", "38; 44", "68; 41"]
    print("ok  " if ok else "FAIL", "control: the first run returns seven cells of coverings_costs.out:", got)
    sys.exit(not ok)
r = float(sys.argv[1])
# Terms that draw no stream stay at the rate of AES: products in a kit, the second form of a low mask, and further sharings and blinds that come from pieces already drawn.
SAME = {"moulin_cores_costs.py": [("+ 49 + 7000)", f"+ 49 + 7000 / {r})")],
        "coverings_costs.py": [("8 * (s.slots - 1) * (s.M if flat else 2 * s.M + 1) * s.keys * el", f"8 * (s.slots - 1) * (s.M / {r} if flat else s.M / {r} + s.M + 1) * s.keys * el"),
                               ("8 * (slots - 1) * (M if flat else 2 * M + 1) * keys * el", f"8 * (slots - 1) * (M / {r} if flat else M / {r} + M + 1) * keys * el"),
                               ("2 * read * s.low", f"(1 + 1 / {r}) * read * s.low"), ("256 * n * (1 + ON['low'])", f"256 * n * (1 + ON['low'] / {r})")],
        "exact_seeds_costs.py": [("(1.5 if slots > 1 else 1)", f"(1 + 0.5 / {r} if slots > 1 else 1)"), ("* T * slots", f"* T * (1 + (slots - 1) / {r})"),
                                 ("blinds = k * (", f"blinds = (k - 1) * (1 - 1 / {r}) * (not flat) * (EB + 1.6 * EP) + (1 + (k - 1) / {r}) * (")]}
read = Path.read_text


def patched(path, *a, **k):
    text = read(path, *a, **k)
    for old, new in SAME.get(path.name, []):
        assert text.count(old) == 1, old
        text = text.replace(old, new)
    return text


Path.read_text = patched
import _cores
import _rounding_costs
_cores.AES /= r
_rounding_costs.AES /= r
src, old = (HERE / "coverings_costs.py").read_text().split('\nprint("\\n2. Serac')[0], """text = (HERE / "moulin_tables_costs.py").read_text().split('\\nprint("1. Controls")')[0]"""
assert src.count(old) == 1 and "7e-9" in (HERE / "moulin_tables_costs.py").read_text()
space = {"__file__": str(HERE / "coverings_costs.py"), "__name__": "part"}
with contextlib.redirect_stdout(io.StringIO()):
    exec(src.replace(old, old + '.replace("7e-9", "%g")' % (7e-9 * r)), space)      # the price of a whole element holds its stream
for s, M, f, d in ROWS:
    T, low, big = 2 * f + 1, d > f, M > 25
    if s == "Frazil": x = space["tables"](M, f, d, T, 0, low, big); print(x["kB"], x["secs"])
    elif s == "Serac": x = space["serac"](space["Cover"](M, f, d, T, low=low, hide=big), **(dict(at=8.4) if big else {})); print(x["kB"], x["secs"])
    else: x = space["yedoma"](d, T=M, M=M); print(x[0], x[4])
