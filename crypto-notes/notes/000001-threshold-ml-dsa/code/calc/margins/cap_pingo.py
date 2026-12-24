"""Pingo's bounds with no cap on hash calls (proofs/hash-query-cap.md, section Pingo).

Run: python3 cap_pingo.py
Part 1 adds up the small terms inside each coefficient of Q_h. Part 2 writes the terms in Q_h of each theorem afresh and
compares their sum with the entry in _data. Part 3 reads the margins on the terms of part 2, at three counted calls for each
permutation and with the honest calls inside the squares, and gives the count of calls at which each bound reaches 1.
Part 4 reads the entry on dealt masks with and without the collision of eight calls on hashed notes.
"""
import copy
import os
from math import log2

import _margins as mg

HERE = os.path.dirname(os.path.abspath(__file__))

FILES = [os.path.join(HERE, "_data", n + ".json")
         for n in ("yardstick", "short-keys", "rime-gyre", "hidden", "aggregates-seeds", "explored", "further")]
instances, designs = mg.load(FILES)
pricers = {name: mg.Pricer(instances, designs, m) for name, m in mg.models().items()}
CLASSICAL = ("core", "rough", "gates")
two = lambda x: 2.0 ** x

print("Part 1. log2 of the sum of the parts, against the coefficient of Q_h in the theorem")
BASE = 2 * two(-253) + 2 * two(-256) + 2 * two(-384) + two(-430) + two(-439)
for name, parts, printed in (
        ("seeds and private draws (Game 2)", 2 * two(-256) + two(79 - 512), -254.9),
        ("engine, at 2^128 runs", 15 * two(-256) + two(2 * 128 - 512), -252),
        ("check, plain form", BASE, -251.8),
        ("check, late binding", BASE + two(-256), -251.7),
        ("check, bound form", BASE + 2 * two(-256) + two(80 - 384) + two(-439.5), -251.6),
        ("check, full form", BASE + 3 * two(-256) + two(80 - 384) + two(-431), -251.5),
        ("matrix seed and salt, adaptive keys", two(-256) + two(-512), -255.9),
        ("levels of honest proofs, at 2^64 blocks", 9 * 17 * two(64 - 508), -430)):
    print("  %-42s %8.2f <= %6.1f  %s" % (name, log2(parts), printed, "ok" if log2(parts) <= printed + 1e-9 else "OVER"))
for name, parts in (("plain", (-256, -254.9, -252, -251.8)), ("full, reset", (-255, -252, -251.5)),
                    ("full, adaptive", (-255.9, -254.9, -252, -251.5)), ("full, reset and adaptive", (-255.9, -256, -252, -251.5))):
    x = log2(sum(map(two, parts)))
    print("  all terms for one key, %-24s %8.2f <= -250.6  %s" % (name, x, "ok" if x <= -250.6 else "OVER"))
x = 72 + log2(17) + 257 * log2(16401 * 0.15 / two(9 + 43))  # a foreign leaf that meets (R1): one leaf for each attempt and place
print("  foreign leaf, no call is counted           %8.0f <=  -9000  %s" % (x, "ok" if x <= -9000 else "OVER"))


def terms(form):
    """The terms in Q_h: (log2 expression, factor). Qx stands in the linear terms and Qy in the squares. The stop at the bytes of
    step 1 is read at 2^-320, which also bears a number over 16 of these bytes."""
    old = "(1 - 2**-14)*(1 + Qa + log2(2**Qy + 2**(Qa + 6)) - 6000)"
    if form == "static":  # pingo.md section 6 (fm = 1), resets-glaze.md Theorem 1 (fm = 2), glaze-bound-late.md Theorem 1 (fm = 3)
        once, key = {"guess": "pick"}, {"keygen": "G", "guess": "pick"}
        return [("Qx + log2(N*(2**G + 1)) - 512", once), ("Qx + (log2(N) - 256 if bd else -255)", once),
                ("2*Qy - (510 if bd else 511)", once), ("-999 if bd else Qx - 320", once),
                ("-999 if bd else log2(3) + 2*Qy - 513", once), ("Qx - 255 if bd else Qx + log2(2**-256 + 2**-254.9)", key),
                ("2*Qy - 511 if bd else -999", key), ("Qx - 252", key), ("2*Qy - 512", key),
                ("Qx - (251.5 if fm == 3 else 251.6 if bd else 251.8)", key), (old, key, True)]
    once, run, key = {}, {"keygen": "Rk"}, {"keygen": "Rk", "check": "ck"}  # pingo-adaptive.md and glaze-bound-late.md, Theorems 2
    return [("Qx + log2(2**nid + 2**nrun) - 512", once), ("Qx - 255", once), ("2*Qy - 511", once), ("Qx - 320", once),
            ("log2(3) + 2*Qy - 513", once), ("Qx - 255.9", run), ("Qx - 254.9", key), ("Qx - 252", key), ("2*Qy - 512", key),
            ("Qx - (251.5 if bd else 251.7)", key), (old, key, True)]


def entry(name, cell):
    return next(d for d in designs if d["id"] == name and d["model"] == "ROM" and not mg.is_strong(d) and all(d["setting"].get(k) == v for k, v in cell.items()))


def restated(d, scale, honest=True):
    """The entry with the terms above, at 2^scale counted calls for each call that the attacker pays."""
    e = copy.deepcopy(d)
    e["let"].setdefault("pick", "0")
    e["let"]["Qx"] = "Qh + %r" % scale
    e["let"]["Qy"] = "log2(2**Qx + 2**own)" if honest else "Qx"
    e["hash"] = [{"log2": t[0], "under": t[1], "under_renyi": len(t) > 2, "short": "hash calls"}
                 for t in terms("adaptive" if "late" in d["id"] else "static")]
    return e


def hashes(d, q, over):
    p = pricers["core"]
    env = p.env(d, q, over)
    return mg.lsum([mg.ev(h["log2"], env) + mg.total(h.get("under"), env) for h in d["hash"]])


ROWS = [("ramp, plain form", "pingo", {"T": 17}, {}), ("ramp, bound form", "pingo", {"T": 17}, {"fm": 2}),
        ("ramp, full form", "pingo", {"T": 17}, {"fm": 3}), ("ramp, guess of the set", "pingo", {"T": 17}, {"Ad": 1}),
        ("ramp, 2^10 key generations", "pingo", {"T": 17}, {"G": 10}), ("stock pieces, plain form", "pingo-stock", {"T": 5}, {}),
        ("stock pieces, guess of the set", "pingo-stock", {"T": 5}, {"Ad": 1}),
        ("adaptive, full form, 17 of 25", "pingo-late", {"T": 17}, {"bd": 1}),
        ("adaptive, full form, stock pieces", "pingo-late", {"T": 5}, {"bd": 1}),
        ("adaptive, late binding alone", "pingo-late", {"T": 17}, {"bd": 0}),
        ("the same among 2^20 hosts", "pingo-late", {"T": 17}, {"bd": 0, "H": 20}),
        ("the full form among 2^20 hosts", "pingo-late", {"T": 17}, {"bd": 1, "H": 20})]

print("Part 2. log2 of all terms in Q_h at 2^180, 2^186 and 2^225 calls; the distance to the entry's sum at 2^225")
for name, i, cell, over in ROWS:
    d = entry(i, cell)
    e = restated(d, 0, honest=False)
    gap = hashes(d, 225, over) - hashes(e, 225, over)
    print("  %-36s %7.1f %7.1f %7.1f  %.3f  %s" % (name, *(hashes(e, q, over) for q in (180, 186, 225)), abs(gap), "ok" if abs(gap) < 0.001 else "MISMATCH"))

print("Part 3. Margins in Core, Rough and Gates: entry; restated; log2 of the calls at which the bound reaches 1; control, the bound cut at 2^180 calls")
worst = 0.0
for name, i, cell, over in ROWS:
    d = entry(i, cell)
    a, b = mg.row(d, pricers, over, parts=False), mg.row(restated(d, log2(3)), pricers, over, parts=False)
    worst = max([worst] + [abs(a[m]["margin"] - b[m]["margin"]) for m in CLASSICAL])
    cost = lambda m: pricers[m].m.hash_cost
    print("  %-36s %s; %s; %s; %s" % (name, " ".join("%+5.1f" % a[m]["margin"] for m in CLASSICAL),
                                      " ".join("%+5.1f" % b[m]["margin"] for m in CLASSICAL),
                                      " ".join("%5.1f" % (b[m]["void"] - cost(m)) for m in CLASSICAL),
                                      " ".join("%+5.1f" % (min(a[m]["level"], 180 + cost(m)) - a[m]["base"]) for m in CLASSICAL)))
print("largest move of a margin: under %.3f bit  %s" % (worst + 0.001, "ok" if worst < 0.05 else "OVER"))

room = []
for name, i, cell, over in ROWS:
    d = entry(i, cell)
    for m in CLASSICAL:
        base, lo, hi = pricers[m].level(d, over)[0], 0.0, 100.0
        while hi - lo > 0.25:
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if base - pricers[m].level(restated(d, mid), over)[0] < 0.05 else (lo, mid)
        room.append(lo)
print("log2 of the factor on Q_h in these terms that moves a margin by 0.05 bit: %.0f to %.0f" % (min(room), max(room)))

print("Part 4. Dealt masks with Q_h^8 2^-1807 for each key: margins and next terms in Core, Rough and Gates, before and after")
print("  the term at 2^186 and at 2^222.8 calls: 2^%.0f, 2^%.1f" % (8 * 186 - 1807, 8 * 222.8 - 1807))
worst = 0.0
for d in designs:
    if d["model"] == "ROM" and d["id"] == "pingo-dealt":
        moved, d = [], dict(d, hash=[h for h in d["hash"] if h["log2"] != "8*Qh - 1807"])
        for extra in ("8*Qh - 1807", "8*Qh - 1480"):  # the second is a control
            e = copy.deepcopy(d)
            e["hash"].append({"log2": extra, "under": {"keygen": "G"}, "short": "eight calls"})
            a, b = mg.row(d, pricers), mg.row(e, pricers)
            moved.append(max([abs(a[m]["margin"] - b[m]["margin"]) for m in a] + [abs(a[m]["added"][0] - b[m]["added"][0]) for m in a if a[m]["added"]]))
        worst = max(worst, moved[0])
        print("  %-20s %2d of %2d: moved by %.3f; control moved by %.1f" % (d["id"], d["setting"]["T"], d["setting"]["N"], *moved))
print("largest move: under %.3f bit  %s" % (worst + 0.001, "ok" if worst < 0.05 else "OVER"))
