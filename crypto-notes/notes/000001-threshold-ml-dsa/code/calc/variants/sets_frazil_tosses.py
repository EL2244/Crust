"""Frazil on whitened streams: the work that the pieces upsilon add when they come from Keccak (proofs/other-sets-machinery.md, section 4, and the paragraph on work in proofs/other-sets-frazil.md).

Run: python3 sets_frazil_tosses.py   (seconds)
The layout is that of specs/frazil.md, section 13: for each seed, eight bytes for a kit, and in two rounds 128 blocks of 16 bytes for an attempt. Each slot of a batch
reads one run for its kits and one for its attempts, and each seed takes one more key for a batch. The other work is that of sets_frazil_costs.py with streams at
1.3 times the time of AES, and it also reads the unused places of these pieces in section 4 there, as the crate does. The rates of AES, Keccak and keys are the estimates of that model.
ML-DSA-65 takes the rows of proofs/frazil.md, and the other sets those of proofs/other-sets-frazil.md. The rows of the crate are one run of four batches for each form.
"""
import json
import re
import sys
from math import ceil, comb
from pathlib import Path

from _sets_frazil import MAIN2, MAIN3, forms
from _sets_frazil_costs import CO, LABEL, pick, rows
from _sets_profile import BY_SET

HERE = Path(__file__).resolve().parent
a, b, c = map(float, re.search(r"KECCAK = \[\], (\S+) / (\S+) / (\S+)", (HERE / "sets_frazil_costs.py").read_text()).groups())
KECCAK, PAGE, KIT, ATTEMPT = a / b / c, 1088, 8, 128 * 16      # the time of a stream on Keccak over that on AES; bytes
SIZES = (("7 of 10", 10, 3, 7, 4), ("9 of 13", 13, 4, 9, 5), ("13 of 19", 19, 6, 13, 7), ("17 of 25", 25, 8, 17, 9), ("17 sign, 8", 17, 8, 17, 1), ("25 sign, 12", 25, 12, 25, 1))
BASE = dict(digits=(11, 12, 13), most=6)      # the choices of the rows on ML-DSA-65, as in the controls of sets_frazil_costs.py


def best(name, form, *size):
    own = (MAIN3 if form == 3 else MAIN2, BASE) if name == 65 else (forms(name, form), {})
    return pick(rows(own[0], BY_SET[name], *size, slow=1.3, **own[1]), 3.2 if form == 3 else 2.15)


def added(x, M, f, slots, two, attempt=ATTEMPT):
    """Seconds for a signature: by the bytes read, and with each run filled up to whole pages."""
    batches, rate = x["a"] / x["size"], CO.AES / 8 / KECCAK
    kits, attempts = x["kits"] / batches / slots, two * x["size"] / slots
    pages = slots * PAGE * (ceil(KIT * kits / PAGE) + ceil(attempt * attempts / PAGE))
    return [comb(M - 1, f) * batches * (y / rate + LABEL) for y in (slots * (KIT * kits + attempt * attempts), pages)]


print("Added work in core-seconds and as a share of the rest, by bytes and by whole pages | the rest. Three rounds at 3.2, then two rounds at 2.15")
rest = {}
for name in (87, 65, 44):
    for label, M, f, T, slots in SIZES:
        out = []
        for form in (3, 2):
            x = best(name, form, M, f, T, slots)
            y, rest[name, label, form] = added(x, M, f, slots, form == 2), x["secs"]
            out.append("%.2g (%.1f%%), %.2g (%.1f%%) | %.2g" % (y[0], 100 * y[0] / x["secs"], y[1], 100 * y[1] / x["secs"], x["secs"]))
        print(f"   ML-DSA-{name}, {label}: " + " || ".join(out), flush=True)
stored = re.search(r"ML-DSA-87, 17 of 25, 8: -\d+ .*\| (\S+), (\S+)", (HERE / "sets_frazil_costs.out").read_text()).groups()
same = stored == tuple("%.2g" % rest[87, "17 of 25", form] for form in (3, 2))
print("check: the rest at 17 of 25 on ML-DSA-87 is that of sets_frazil_costs.out, %s and %s:" % stored, "ok" if same else "FAIL")

found = {}
for r in map(json.loads, (HERE.parents[2] / "benchmarks/rows/frazil.jsonl").read_text().splitlines()):
    s = r["setting"]
    if (s["t"], s["n"], s["batch"]) == (13, 19, 35):
        found[s["rounds"], s["streams"], r["what"]] = r
ms = {k[:2]: r["value"] * r["runs"] / found[k[0], k[1], "bytes-attempt"]["runs"] for k, r in found.items() if k[2] == "cpu-party-mean-offline"}
more = {form: ms[form, "whitened"] / ms[form, "aes"] for form in (3, 2)}
read = more[2] / more[3] - 1
print("The crate at 13 of 19 (benchmarks/rows/frazil.jsonl), ms before the message for an attempt made, on AES and whitened: three rounds %.0f and %.0f, two rounds %.0f and %.0f"
      % tuple(ms[form, s] for form in (3, 2) for s in ("aes", "whitened")))
print("   The option adds %.0f%% and %.0f%%. If whitening slows the rest alike in both forms, these pieces add %.0f%% in two rounds" % (100 * more[3] - 100, 100 * more[2] - 100, 100 * read))
x = best(65, 2, 19, 6, 13, 7)
near = lambda blocks: all(2 / 3 < y / x["secs"] / read < 4 / 3 for y in added(x, 19, 6, 7, True, 16 * blocks))
print("check: both counts lie within a third of this share:", "ok" if near(128) else "FAIL", "| control: with 64 or 256 blocks for an attempt they must not:", "FAIL" if near(64) or near(256) else "ok")
sys.exit(0 if same and near(128) and not near(64) and not near(256) else 1)
