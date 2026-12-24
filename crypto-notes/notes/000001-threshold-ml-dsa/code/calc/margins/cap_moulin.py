"""Numbers of the section on unaided Moulin and Graupel in proofs/hash-query-cap.md.

Run: python3 cap_moulin.py
Part 1 gives, for each constant that holds a term in Q_h, the largest Q_h at which it stands.
Part 2 reads Theorem A past the cap. Part 3 adds all such terms to the entries of the margins and compares.
Logarithms are to base 2, and d = Q_h 2^-512.
"""
import copy
import json
import sys
from math import exp, log2
from multiprocessing import Pool
from pathlib import Path

import _margins as margins

ok = True


def chk(name, cond, val):
    global ok
    ok &= bool(cond)
    print(("pass " if cond else "FAIL ") + name + ": " + val)


def seen(name, failed, val):
    global ok
    ok &= bool(failed)
    print(("seen " if failed else "MISSED ") + name + ": " + val)


t = lambda x: 2.0 ** x
RUN, CT, QC, NM, QP = t(64), t(38), t(22) + 1, t(72), t(72)
P = 16476570255361


def reach(printed, rest, per_query):
    """The largest log2 Q_h with rest + Q_h per_query <= 2^printed."""
    return log2((t(printed) - rest) / per_query)


d, cut = t(-512), t(-900)
lemma1 = 2 * t(128 - 513) + 2 * t(76 - 257) + 255 * RUN * CT * t(-256) + 255 * RUN * t(-256) + t(-900)
ring, module = t(-130.74), t(-130.37)
nonces = t(64 - 511) + t(64 - 512)
ROWS = [  # name, constant, the rest of it, the part for one query, the claim in the text
    ("1 Lemma 1, static and adaptive", -146.001, lemma1, CT * d + cut, 319),
    ("1 the same in Graupel, with zero keys", -146, lemma1 + RUN * t(-248), CT * d + cut, 319),
    ("2 Chan, commitments and masks", -146, t(-146.001), 2 * d, 354),
    ("3 late committees", -183, 255 * RUN * t(-256) + RUN * t(-248) + 2 * t(128 - 513) + t(-900), (NM + 2) * d + cut, 247),
    ("4 Lemma 1 under state reset", -179, t(76 - 256) + QP * QP * t(-513) + t(-900), CT * d + cut, 293),
    ("4 Chan of Graupel under state reset", -146, 255 * RUN * (CT + 1) * t(-256) + t(-179) + RUN * t(-248), d, 293),
    ("5 seed openings, static", -271, (QC + 1) * t(-294), QC * d, 217),
    ("5 seed openings, adaptive", -271, 0, QC * d, 218),
    ("5 seed openings on modules", -269, 4 * (QC + 1) * t(-294), QC * d, 219),
    ("5 seed openings in row 4 on sizes", -270, 76 / 32 * (QC + 1) * t(-294), QC * d, 218),
    ("5 seed openings, lattice commitment", -182.9, (QC + 1) * t(-294) + QC * QC * 128 * (QC + 1) * t(-257), QC * d, 306),
    ("6 Theorem C, a run", -130.7, ring + t(-161.8) + nonces + t(-226), 7 * d, 367),
    ("6 Theorem C under state reset", -130.7, ring + t(-161.8) + nonces + t(-1017), 134 * d, 367),
    ("6 Theorem M, also under state reset", -130.3, module + t(-151.9) + nonces, 134 * d, 367),
    ("6 row 2 on sizes, also under state reset", -130.5, t(-130.52) + t(-150.7) + nonces, 134 * d, 367),
    ("6 row 4 on sizes, also under state reset", -130.4, t(-130.408) + t(-151.9) + nonces, 134 * d, 367),
    ("7 there and back", -130.6, ring + 2 * t(-161.8) + t(-265) + t(-300) + t(-383) + nonces, 9 * d, 346),
    ("7 there and back on modules", -130.3, module + 2 * t(-151.9) + t(-262.9) + t(-300) + t(-378) + nonces, 9 * d, 346),
    ("7 there and back in row 2 on sizes", -130.3, t(-130.52) + 2 * t(-150.7) + t(-262.9) + t(-300) + t(-378) + nonces, 9 * d, 346),
    ("7 there and back in row 4 on sizes", -130.3, t(-130.408) + 2 * t(-151.9) + t(-262.9) + t(-300) + t(-378) + nonces, 9 * d, 346),
    ("7 ends of Game 3 in Graupel", -130.7, ring + t(-161.8) + t(-265) + t(-383) + nonces, 3 * d, 346),
    ("7 Eng of Graupel under adaptive corruption", -161.7, t(-161.8) + t(-300), d, 346),
    ("8 Trap' of Graupel under state reset", -293, t(-294), 5 * d, 215),
]
print("Part 1. Largest Q_h at which a constant stands")
for name, printed, rest, per, claim in ROWS:
    r = reach(printed, rest, per)
    chk(name, r >= max(claim, 180), f"2^{r:.1f}, claimed 2^{claim}")
keys = 3 * t(-256) + (4 * RUN + NM + 1) * d
chk("seeds of hosts fit under Q_h 2^-254", keys < 3.1 * t(-256) and 3.1 * t(-256) + d < t(-254) and 3 * t(-256) + (10 * RUN + NM + 1) * d < t(-254), f"{keys / t(-256):.6f} 2^-256")
every = QC + 9 * RUN + 134 + NM + 2 + cut / d
chk("all terms together, times factors under 2", 2 * every < t(80), f"2^{log2(2 * every):.2f} d")
seen("control, seed openings at 2^219", (QC + 1) * t(-294) + QC * d * t(219) > t(-271), "over 2^-271")
seen("control, Trap' at 2^216", t(-294) + 5 * d * t(216) > t(-293), "over 2^-293")

e = (639 / 640) ** 2 * (4095 / 4096) * (449 / 450)
chk("the powers over a term in Graupel", e > 0.994 and 512 * 0.006 < 4, f"{e:.4f}")

print("Part 2. Theorem A and the term for one key, with all advantages zero")


def floor_a(q, a=2**14, qs=t(60)):
    x = (1 + t(-178)) * t(-254) + t(2 * q - 513) + 0.0  # Q_s Q_h 2^-5360 lies under the range of a float
    x = t(-200) + exp(qs * t(-87.4)) * (1.0022 * x ** (511 / 512) + t(-139))
    return exp(QC * (a - 1) * t(-43.5) + QC * t(-88.5)) * x ** (1 - 1 / a)


def one_key(q):
    mac = (t(60) + 2 * RUN + 2 + 3 * t(22)) / P**3
    return RUN * t(-130.7) + t(-271) + QC * t(q - 512) + exp(RUN * t(-75.78)) * (mac + floor_a(q) + RUN * t(-300))


chk("control, Theorem A at 2^180", -139 < log2(floor_a(180)) < -138.9, f"2^{log2(floor_a(180)):.2f}")
for q, a, b in ((186, -138.5, -65.6), (192, -128.7, -65.6), (215, -82.8, -65.6)):
    chk(f"at 2^{q}", log2(floor_a(q)) < a and log2(one_key(q)) < b, f"term of Theorem A 2^{log2(floor_a(q)):.2f}, one key 2^{log2(one_key(q)):.2f}")

print("Part 3. Margins with the term 2^80 d added under the factor for keys and key generations")
HERE = Path(margins.HERE) / "_data"
FILES = [str(HERE / (f + ".json")) for f in ("yardstick", "short-keys", "rime-gyre", "hidden", "aggregates-seeds", "explored", "further")]
SCOPE = ("moulin-unaided", "moulin-unaided-adaptive", "moulin-unaided-modules", "moulin-unaided-lopsided",
         "moulin-unaided-lattice-commitment", "block-sessions", "block-sessions-ring", "graupel-keygen")
instances, designs = margins.load(FILES)


def patched(bits):
    out = copy.deepcopy(designs)
    for e in out:
        if e["id"] in SCOPE and e["model"] == "ROM":
            names = {**e["counts"], **e.get("let", {})}
            under = {k: k for k in ("K", "Gk" if "Gk" in names else "G") if k in names}
            e.setdefault("hash", []).append({"short": "terms past the cap", "log2": f"Qh + {bits} - 512", "under": {**under, "sizes": "log2(N)"}})
    return out


models = margins.models()
sides = {k: (v, {n: margins.Pricer(instances, v, m) for n, m in models.items()}, margins.Pricer(instances, v, models["gates"], root_rule=True))
         for k, v in (("printed", designs), ("added", patched(80)), ("control", patched(325)))}


def find(side, ident, cell, oracle, strong):
    return next((e for e in sides[side][0] if e["id"] == ident and e["model"] == oracle and margins.is_strong(e) == strong
                 and all(e["setting"].get(k) == v for k, v in cell.items())), None)


def figures(side, ident, cell, counts, strong):
    e = find(side, ident, cell, "ROM", strong)
    r = margins.row(e, sides[side][1], counts)
    root = sides[side][2].level(e, counts)[3]
    values = [r[m]["margin"] for m in r] + [r[m]["added"][0] for m in r if r[m]["added"]] + [root]
    calls = max(r[m]["void"] - models[m].hash_cost for m in r)
    next_calls = max(r[m]["added"][3] - models[m].hash_cost for m in r if r[m]["added"])
    return values, calls, next_calls, r["gates"]["margin"]


rows = [r for f in FILES for r in json.load(open(f)).get("rows", []) if r["id"] in SCOPE]


def forms(row):
    base, cell = row.get("counts", {}), row.get("cell", {})
    out = [("", row["id"], base, False)]
    out += [(", strong", row["id"], base, True)] if find("printed", row["id"], cell, "ROM", True) else []
    out += [(", " + k, row["id"], {**base, **row[k]}, False) for k in ("fewer", "restarts") if k in row]
    out += [(", " + k, row[k].get("id", row["id"]), {**base, **row[k].get("counts", {})}, False) for k in ("stricter", "adaptive") if k in row]
    out += [(", premise %d" % (i + 1), row["id"], {**base, **w["counts"]}, False) for i, w in enumerate(row.get("without", []))]
    return [(row["name"] + tag, ident, cell, counts, strong) for tag, ident, counts, strong in out]


def compare(job):
    name, ident, cell, counts, strong = job
    a, calls, next_calls, gates = figures("printed", ident, cell, counts, strong)
    b = figures("added", ident, cell, counts, strong)[0]
    return name, gates, calls, next_calls, max(abs(x - y) for x, y in zip(a, b))


def rest(row):
    base, cell = row.get("counts", {}), row.get("cell", {})
    e = find("printed", row["id"], cell, "QROM", False)
    r = margins.row(e, sides["printed"][1], base, False) if e and "quantum" in row else {}
    gates = lambda side: margins.row(find(side, row["id"], cell, "ROM", False), sides[side][1], base, False)["gates"]["margin"]
    return max([r[m]["void"] - models[m].hash_cost for m in r], default=0.0), gates("printed") - gates("control")


with Pool() as pool:
    done = pool.map(compare, [job for row in rows for job in forms(row)], 1)
    more = pool.map(rest, rows, 1)
for name, gates, calls, next_calls, move in done:
    print(f"     {name}: gates {gates:+.1f}, read up to 2^{calls:.1f} calls, the next term up to 2^{next_calls:.1f}, moves by {move:.3f}")
most, most_next, worst = (max(x[i] for x in done) for i in (2, 3, 4))
quantum, moved = (max(x[i] for x in more) for i in (0, 1))
chk("no figure moves by 0.05 bit", worst < 0.05, f"largest move {worst:.3f}")
chk("margins are read below 2^215 calls, next terms below 2^256", most < 215 and most_next < 256, f"2^{most:.1f}, 2^{most_next:.1f}")
chk("quantum margins are read below the cap", quantum < 180, f"2^{quantum:.1f}")
seen("control, a term of 2^325 d", moved > 0.05, f"moves a margin by {moved:.1f}")
print("pass" if ok else "FAIL")
sys.exit(0 if ok else 1)
