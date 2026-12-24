"""Where a sum of lattice terms over offers or sessions reaches 1, for proofs/flurry.md, flurry-quantum.md, nilas.md, range-keys.md,
security/ladder.md, ladder-local.md, ideas/test-skipped/nilas.md and lean/GUIDE.md.

Run: python3 offers.py
Prices are read from the outputs of margins/, and advantages follow the linear rule of security/margins.md, so all figures are
estimates. Each line gives log2 of the value and the figure that the pages print. "under" must hold within one bit.
Controls: at the prices of ML-DSA-87, or with the count of offers left out, no figure that reads them is met, and in 2^40 layers
the search among challenges alone ends each sum later.
"""
import re
from math import comb, log2
from pathlib import Path

CALC = Path(__file__).resolve().parent.parent
add = lambda *xs: max(xs) + log2(sum(2.0 ** (x - max(xs)) for x in xs))


def cells(name, label):
    text = (CALC / name).read_text(encoding="utf-8")
    return [x.split()[0] if x.split() else "" for x in re.search(rf"^\| {re.escape(label)} \|.*", text, re.M).group().split("|")]


def met(x, kind, shown):
    return shown - 1 <= x < shown if kind == "under" else round(x, kind) == shown


# Prices in hash calls. A call is 1 in Core, 2^18 gates, or 2^21 gates beside a quantum sieve (security/margins.md, Table 1).
MODELS = {"Core": (4, 0), "Gates": (7, 18), "quantum sieve": (8, 21), "quantum Core": (5, 0)}
price = lambda label: {m: float(cells("margins/tables.out", label)[i]) - call for m, (i, call) in MODELS.items()}
MLWE, SIS, MSIS, KEM = map(price, ("ML-DSA-65, MLWE", "ML-DSA-65, SelfTargetMSIS", "ML-DSA-65, MSIS", "ML-KEM-1024, MLWE"))
WIDE = {m: float(cells("margins/quoted.out", "Flurry's key after hints")[i]) - call for m, (i, call) in MODELS.items()}
CHALLENGES = log2(comb(256, 49)) + 49
for name, p in (("MLWE", MLWE), ("SelfTargetMSIS", SIS), ("MSIS", MSIS), ("ML-KEM-1024", KEM), ("MLWE-G of Flurry", WIDE)):
    print(f"{name}, price in calls:", ", ".join(f"{m} {x:.1f}" for m, x in p.items()))
print(f"challenges: 2^{CHALLENGES:.2f}")

MLWE87 = price("ML-DSA-87, MLWE")
W, D = 128, 40


def figures(mlwe, u):
    """(label, value, kind, printed figure, whether it reads mlwe, whether it reads u), for 2^u offers."""
    sis = lambda m: add(W - SIS[m], W + (2 + D if m.startswith("quantum") else 0) - CHALLENGES)  # a search at its upper price, 4 D Q
    pair = lambda m: add(W - mlwe[m], sis(m))  # one offer, and one identity key of ML-DSA-65
    k = log2(1.007)
    for m, both, calls, at in (("Core", 181, 141, -13), ("Gates", 186, 146, -18), ("quantum sieve", 171, 131, -3)):
        yield f"Nilas, range keys, {m}: offers times calls at which the MLWE terms reach 1", mlwe[m] - k, 0, both, 1, 0
        yield f"Nilas, range keys, {m}: the calls for 2^40 offers", mlwe[m] - k - u, 0, calls, 1, 1
        yield f"Nilas, range keys, {m}: the terms at 2^128 calls and 2^40 offers", W + k + u - mlwe[m], 0, at, 1, 1
    for m, calls in (("Core", 211), ("Gates", 209)):
        yield f"Nilas on ML-DSA-87, {m}: the calls for 2^40 offers", MLWE87[m] - k - u, 0, calls, 0, 1
    for m, each, at, end in (("Core", -53.0, -12, 52), ("Gates", -57.8, -17, 57), ("quantum sieve", -42.8, -2, 42)):
        yield f"Flurry, {m}: one MLWE term", W - mlwe[m], 1, each, 1, 0
        for name, one, factor in (("the MLWE terms", W - mlwe[m], 1.64), ("Theorem A", pair(m), 1.61), ("Theorem A", pair(m), 1.64)):
            yield f"Flurry, {m}: {name} at 2^40 offers, factor {factor}", one + log2(factor) + u, 0, at, 1, 1
            yield f"Flurry, {m}: offers from which this passes 1", -one - log2(factor), 0, end, 1, 0
    yield "Flurry, quantum Core: offers from which the MLWE terms pass 1", mlwe["quantum Core"] - W - log2(1.64), 0, 36, 1, 0
    for m, shown in (("Core", -45), ("Gates", -50), ("quantum sieve", -35)):
        kem = 30 + add(W - KEM[m], W + (2 + D if m.startswith("quantum") else 0) - 256)
        whole = add(7 + pair(m), 1 + kem, log2(1.01) + add(W - MSIS[m], u + W - WIDE[m], sis(m)))
        yield f"Flurry, {m}: Theorem B, 128 identity keys (2^{7 + pair(m):.2f}), 2^30 terms of ML-KEM", whole, "under", shown, 1, 0
    yield "Flurry, quantum sieve: one SelfTargetMSIS term", sis("quantum sieve"), 0, -50, 0, 0
    yield "Flurry, quantum sieve: queries at which 25 identity keys pass 1, depth 2^40", W - pair("quantum sieve") - log2(25), 0, 166, 1, 0
    yield "the search: queries, or offers times queries, at which it passes 1, depth 2^40", CHALLENGES - 40, 0, 185, 0, 0
    yield "the search: the same at depth 2^64", CHALLENGES - 64, 0, 161, 0, 0
    yield "the search: offers at 2^128 queries in 2^64 layers, factor 1.64", CHALLENGES - 64 - W - log2(1.64), 0, 33, 0, 0


print("\nAt 2^128 calls unless a line seeks the calls, and 2^40 layers for quantum calls")
rows = list(figures(MLWE, 40))
for label, x, kind, shown, *_ in rows:
    print("ok  " if met(x, kind, shown) else "FAIL", f"{label}: {x:.2f} | {'under ' if kind == 'under' else ''}{shown}")
value = lambda part: next(x for label, x, *_ in rows if part in label)

ends = re.findall(r"D=2\^(\d+): .* void from ([\d.]+) .* void from ([\d.]+)", (CALC / "security/quantum-flurry.out").read_text())
shallow, deep = min(float(x) for d, *xs in ends if d == "40" for x in xs), min(map(float, ends[3][1:]))
print(f"\nleast entries of the columns 'void from' in proofs/flurry-quantum.md: {shallow} at depth 2^40, {deep} in the row at depth 2^64")
assert len(ends) == 6 and value("25 identity keys") < shallow and value("depth 2^64") < deep

print("\ncontrol: the search alone, against the MLWE terms")
for label, x, part in (("offers at 2^128 quantum calls in 2^40 layers", CHALLENGES - W - D - log2(1.64), "quantum sieve: offers from"),
                       ("classical calls, two a try, for 2^40 offers", CHALLENGES + 1 - 40, "Gates: the calls"),
                       ("quantum calls in 2^40 layers for 2^40 offers", CHALLENGES - D - 40, "quantum sieve: the calls")):
    print(f"{label}: {x:.1f}, against {value(part):.1f}")
    assert x > value(part) + 10

good = sum(met(*r[1:4]) for r in rows)
other = [met(*r[1:4]) for r in figures(MLWE87, 40) if r[4]]
once = [met(*r[1:4]) for r in figures(MLWE, 0) if r[5]]
print(f"\ncheck: {good} of the {len(rows)} figures are met")
print(f"controls: at the price of MLWE-87, {sum(other)} of {len(other)}; with one offer, {sum(once)} of {len(once)}")
assert good == len(rows) and not any(other) and not any(once)
