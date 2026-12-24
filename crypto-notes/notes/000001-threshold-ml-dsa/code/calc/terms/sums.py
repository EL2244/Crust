"""Figures of proofs/sums.md, lower-bounds/two-votes.md, varve-quantum-erasure.md and varve-terms.md that no other output prints.

Run: python3 sums.py
Inputs: margins/tables.out, security/ladder-t0-time.out, and the entries of security/varve-quantum-erasure.py and
security/varve-terms.py, read in the models of the margins at their stored prices. The script stops if a figure of a page is not met.
"""
import contextlib
import io
import re
from math import ceil, e, log2
from pathlib import Path

CALC = Path(__file__).resolve().parent.parent


def load(name):
    """The names of a script of calc/, run with its output discarded."""
    names = {"__file__": str(CALC / name), "__name__": "loaded"}
    with contextlib.redirect_stdout(io.StringIO()):
        exec(compile((CALC / name).read_text(), name, "exec"), names)
    return names


def show(label, got, page):
    """Prints the computed figures, and stops unless they are those of the page."""
    print(f"  {label}: " + ", ".join(str(x) for x in got))
    assert list(got) == list(page), (label, got, page)


up = lambda x: min(0, ceil(x - 0.05))  # rounded up, as in the margins
one = lambda x: round(x, 1)

print("sums.md, section 2: the solver for the low bits under the roots of route (c), in gates")
key = float(re.search(r"^\| gates \| ([\d.]+) ", (CALC / "margins/tables.out").read_text(), re.M)[1])
row = re.findall(r"^ML-DSA-65 \| .*", (CALC / "security/ladder-t0-time.out").read_text(), re.M)[1]
exact, stream = (float(re.findall(r"2\^([\d.]+)", row)[i]) for i in (1, 4))
show("stock key; exact and streaming solver", [key, exact, stream], [203.8, 101.6, 60.7])
show("streaming: log2 of the plateau, and of Q_h from which two and four runs are void",
     [one(stream - key), one(key - stream), one((key - stream) / 3)], [-143.1, 143.1, 47.7])
show("exact: the same", [one(exact - key), one(key - exact), one((key - exact) / 3)], [-102.2, 102.2, 34.1])
levels = [(167 / 2, 193 / 2), (150 / 4, 177 / 4)]  # Table 1 of the page, core-SVP and gates, under the roots
show("void above the levels of two and four runs: streaming; exact",
     [(key - t) / k > max(x) for t in (stream, exact) for k, x in zip((1, 3), levels)], [True, True, True, False])
show("Theorem 3: D_2 from which beta_2 reaches (q - 1)/2", [(8380417 - 1) // 2 - 1900742], [2289466])

print("two-votes.md, Proposition 2 at N = 100, f + 1 = 34")
show("bits in the mean; bits under a cap of 89 J runs; log2 of e^-89, which bounds (1 - 1/J)^(89 J)",
     [one(log2(34)), one(log2(89 * 34)), one(-89 * log2(e))], [5.1, 11.6, -128.4])
assert all(89 * j * log2(1 - 1 / j) < -89 * log2(e) for j in range(2, 35))

print("varve-quantum-erasure.md: Theorems 1 and 2 at the counts of Table 1, depths 2^40 and 2^64")
erase = load("security/varve-quantum-erasure.py")
entry, pricers, lsum = erase["entry"], erase["pricers"], erase["margins"].lsum
DEPTHS = ("q40", "q64")


def sized(n, form="plain", early="attacker"):
    """The entry of the script at another size: its terms are written in N."""
    base = erase["base"]
    erase["base"] = lambda name, _: dict(base(name, 25), setting=dict(base(name, 25)["setting"], N=n, T=n - (n - 1) // 3))
    d = entry(n, form, early=early)
    erase["base"] = base
    return d


def figures(n, form):
    """Levels, the two online errors, and log2 of the plateaus before the cap at 1."""
    d = sized(n, form)
    env = pricers["q40"].env(d, None, {})
    loss = {"mldsa-65": env["Nsig"], "mldsa-87": env["Np"], "mlkem-1024": env["S"] + env["K"]}
    return ([pricers[m].level(d)[0] for m in DEPTHS], [pricers["q40"].online(x) for x in (d, sized(n, form, "all"))],
            [lsum([x + pricers[m].adv(k, env["Hn"] + 21) for k, x in loss.items()]) for m in DEPTHS])


table = {form: {n: figures(n, form) for n in range(10, 129)} for form in ("plain", "first")}
line = lambda x: [one(v) for v in x[0]] + [up(v) for v in x[1] + x[2]]
show("log2 of the honest calls at 10, 25, 100", [one(pricers["q40"].env(entry(n), None, {})["Hn"]) for n in (10, 25, 100)], [41.6, 44.3, 48.3])
show("Theorem 1 at 10, as in Table 1: levels, online errors, plateaus", line(table["plain"][10]), [188.5, 180.9, -147, -134, -125, -125])
show("Theorem 2 at 100, as in Table 1", line(table["first"][100]), [122.2, 99.0, -90, -66, -53, -35])
show("Theorem 1 at 37", line(table["plain"][37]), [159.4, 136.1, -128, -84, -93, -78])
show("Theorem 2 at 128", line(table["first"][128]), [96.3, 74.0, -64, -40, -26, -8])
start = lambda form, part, i, test: 1 + max(n for n, x in table[form].items() if not test(x[part][i]))
show("Theorem 1: parties from which the levels are under 128", [start("plain", 0, i, lambda x: x < 128) for i in (0, 1)], [56, 42])
show("Theorem 1: parties from which the plateaus and the second online error reach 1",
     [start("plain", 2, i, lambda x: x >= 0) for i in (0, 1)] + [start("plain", 1, 1, lambda x: x >= 0)], [93, 83, 88])
show("Theorem 2: parties from which the levels are under 128", [start("first", 0, i, lambda x: x < 128) for i in (0, 1)], [94, 70])

print("varve-terms.md, Table 3: 17 of 25, 2^15 terms, first and second column")
terms = load("security/varve-terms.py")
pricers = terms["pricers"]
rows = lambda t: {"one seed": (terms["classical"]("varve-secret", 25, 15, t), ["gates"]), "sealed": (terms["classical"]("varve-keys-secret", 25, 15, t), ["gates"]),
                  "(b)": (terms["squared"](25, 15, t), DEPTHS), "(c) first": (terms["split"](25, 15, t, True), DEPTHS), "(c) second": (terms["split"](25, 15, t, False), DEPTHS),
                  "(a) seeds": (terms["rooted"]("varve-secret", 25, 15, t), DEPTHS), "(a) sealed": (terms["rooted"]("varve-keys-secret", 25, 15, t), DEPTHS)}
cols = [rows(True), rows(False)]
first, rooted = ("one seed", "sealed", "(b)"), ("(a) seeds", "(a) sealed")
show("first three rows: most online error", [up(max(pricers[c[r][1][0]].online(c[r][0]) for r in first)) for c in cols], [-142, -130])
flat = lambda d, m: pricers[m].bound(dict(d, hash=[]), pricers[m].env(d, None, {})["Hn"] + pricers[m].m.hash_cost, {})[0]
show("plateau of the classical rows and of (b)", [up(max(flat(c[r][0], m) for c in cols for r in rs for m in c[r][1])) for rs in (first[:2], first[2:])], [-120, -105])
show("rows (a): log2 of the work at which the levels are reached", sorted({pricers[m].level(c[r][0])[1] for c in cols for r in rooted for m in DEPTHS}), [21])
show("rows (a): bounds at this work, seeds and sealed message", [up(pricers[m].bound(c[r][0], 21, {})[0]) for c in cols for r in rooted for m in DEPTHS],
     [-72, -66, -71, -64, -65, -59, -65, -59])
show("rows (a): online errors", [up(pricers["q40"].online(c[r][0])) for c in cols for r in rooted], [-88, -85, -81, -81])
lost = {True: [], False: []}
for c in cols:
    for r, (d, models) in c.items():
        more = dict(d, let=dict(d["let"], Nb=d["let"]["Nb"] + " + 1"))
        for m in models:
            if r in rooted or pricers[m].level(d)[2] == "mldsa-65":
                lost[r in rooted].append(pricers[m].level(d)[0] - pricers[m].level(more)[0])
show("bits lost as N_b doubles, least and most: levels that ML-DSA-65 sets; rows (a)",
     [one(g(lost[k])) for k in (False, True) for g in (min, max)], [0.6, 1.0, 0.1, 0.5])
print("all figures of the pages are met")
