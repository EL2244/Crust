"""Yedoma for large groups beside helped Gyre, Gyre and the plain form on cores, which leave the hash alone and take no encryption, dealer or outside helper.

Run:  python3 exact_large_rivals.py

It serves "Where it leads" in ideas/across/large-groups.md and section 5 of proofs/exact-on-large.md. Entries are kB that the busiest party
sends for a later signature, one attempt at a time, beside a third corrupt. Yedoma's rows are read from exact_large_costs.out. Helped Gyre and
Gyre are priced by the models of gyre/helped.py and gyre/engine.py at the same sizes, with f + 1 signers for helped Gyre. All are counts, and
reuse and band opening in helped Gyre are sketches. The plain form on cores serves up to 31 holders, so it stands among 25 alone, in three stages
with nine signers in turns among 17: on packed pair keys (nunatak_plain_costs.out) and on seeds and slots (cores_joined_costs.out).
"""
import re
import sys
from pathlib import Path

HERE, bad = Path(__file__).resolve().parent, []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name)
    bad.extend([] if holds else [name])


def part(name, mark):
    space = {}
    exec((HERE.parent / name).read_text().split(mark)[0], space)
    return space


def read(name, pattern, after=None):
    text = (HERE.parent / name).read_text()
    return [float(x.replace(",", "")) for x in re.search(pattern, text.split(after)[1] if after else text, re.M).groups()]


H, G = part("gyre/helped.py", '\ncheck("136,408'), part("gyre/engine.py", '\nprint("T of N')
FORMS = (("short", {}), ("short", {"share": H["SPENT"]}), ("band", {}))


def helped(n, f):
    """Short masks, reuse and band opening, for a party that helps and signs."""
    return [sum(H["signature"](form, n, f, H["slots"](n, f), f + 1, **more)[:2]) / 1e3 for form, more in FORMS]


def gyre(m, f):
    """Short masks among m members, as in the first table of gyre/engine.py."""
    (values, plain, p, always, last), b, tag = G["SETTINGS"]["short masks"], G["B"], (m - 1) * G["TAG"]
    ahead = G["batch"](m, f, b * values, b * (values + plain), 10, b * (values + plain))[0] / b / p
    return (ahead + (1 + (1 / p - 1) / b) * tag + sum(G["opening"](m, x) for x in always) / p + last * G["V"]) / 1e3


yedoma = lambda n, f, keys: read("variants/exact_large_costs.out", r"^\(%d, %d, %d\) (\d+);" % (n, f, keys))[0]
cell = lambda name, i: read("gyre/helped.out", r"^%s: %s([\d,]+)" % (name, r"[\d,]+; " * i))[0]
check("the model of helped Gyre returns its rows at 9 of 25 and 34 of 100; control, one slot more does not",
      all(round(x) == cell(name, i) for i, (n, f) in ((2, (25, 8)), (3, (100, 33))) for x, name in zip(helped(n, f), ("short masks", "with reuse", "band opening")))
      and round(sum(H["signature"]("short", 100, 33, 18, 34)[:2]) / 1e3) != cell("short masks", 3))
stored = lambda t, n: read("gyre/engine.out", r"^%d of %d, .*\n  short masks, 1 at once: .* a signature (\S+) MB" % (t, n))[0]
check("the model of Gyre returns its rows at 17 of 25 and 67 of 100; control, the row among 10 does not meet that among 25",
      round(gyre(25, 8) / 1e3, 2) == stored(17, 25) and round(gyre(100, 33) / 1e3, 2) == stored(67, 100) and round(gyre(10, 3) / 1e3, 2) != stored(17, 25))

PLAIN = [read("variants/nunatak_plain_costs.out", r"^ +8 corrupt of 25, packed, keys of 2, nine in turns among 17 \|[^|]*\| (\d+)/")[0],
         read("variants/cores_joined_costs.out", r"^ +8 corrupt among 25, 9 slots, 9 in turns among 17 \|[^|]*\| (\d+)/", "\n3. The hash left alone")[0]]
print("holders, corrupt | Yedoma: pair keys; keys of three | helped Gyre: short masks; reuse; band | Gyre | the plain form: pair keys; seeds | over Yedoma on pair keys: helped Gyre as built; the least of these")
lead = {}
for n, f in ((25, 8), (34, 11), (50, 16), (64, 21), (100, 33)):
    rivals, plain = helped(n, f) + [gyre(n, f)], PLAIN if n == 25 else []
    lead[n] = min(rivals + plain) / yedoma(n, f, 2)
    print("   %d, %d | %.0f; %.0f | %.0f; %.0f; %.0f | %.0f | %s | %.1f; %.1f" % (n, f, yedoma(n, f, 2), yedoma(n, f, 3), *rivals, "; ".join("%.0f" % x for x in plain) or "-", rivals[0] / yedoma(n, f, 2), lead[n]))
check("Yedoma on this engine sends least of these among 50, 64 and 100; control, among 25 it does not", min(lead[n] for n in (50, 64, 100)) > 1 > lead[25])
sys.exit(1 if bad else 0)
