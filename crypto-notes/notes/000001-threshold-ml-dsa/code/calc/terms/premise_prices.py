#!/usr/bin/env python3
"""Numbers that Lean statements put on advantages, against plain searches and against the linear rule of
security/margins.md at the counts of each statement, for lean/GUIDE.md, lean/TIES.md and these statements.

    python3 premise_prices.py

A number under the chance of a search leaves out each adversary that runs the search. A number under the linear rule
asks more than the prices of the margins give. Lattice prices are core-SVP, with one call as one step.
"""
import importlib
import re
import sys
from functools import lru_cache
from math import comb, log2, sqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent.parent.parent / "lean"
sys.path.insert(0, str(HERE.parent / "margins"))
lwe = importlib.import_module("_coresvp").lwe

bad = []


def check(name, ok):
    print(f"  {name}: {'ok' if ok else 'FAIL'}")
    bad.extend([name] * (not ok))


def span(xs):
    return f"{min(xs):.1f} to {max(xs):.1f}"


@lru_cache(None)
def price(v1, v2, model, k=8, l=7, q=8380417):
    """Price of MLWE on k by l polynomials, at the variances v1 of the secret and v2 of the error."""
    return min(a["bits"] for a in lwe(256 * l, log2(q), [(sqrt(v1), 256 * l), (sqrt(v2), 256 * k)], model).values())


def add(*logs):
    return log2(sum(2.0**x for x in logs))


ball = {65: log2(comb(256, 49)) + 49, 87: log2(comb(256, 60)) + 60}
classical = lambda calls, space, per_try=1: calls - log2(per_try) - space
quantum = lambda depth_calls, space: 2 + depth_calls - space
kem1024 = {m: price(1, 1, m, 4, 4, 3329) for m in ("classical", "quantum")}
msis87 = {"classical": 253.5, "quantum": 230.0}  # security/margins.md, Table 2
target87 = {"classical": 265.4, "quantum": 240.9}  # SelfTargetMSIS, security/margins.md, Table 2

print("Searches: log2 of the number in the statement, and of the chance of the search at its caps")
# file, text that holds the number, what is searched, number, chance
SEARCHES = [
    ("Rime/Statement/Further.lean", "2^-73", "challenges of ML-DSA-65", -73, quantum(150, ball[65])),
    ("Rime/Statement/Further.lean", "2^-102", "32 bytes", -102, quantum(150, 256)),
    ("Rime/Estimates/Statement.lean", "2^-103", "32 bytes", -103, quantum(150, 256)),
    ("Rime/AdaptiveNumbers/Statement.lean", "Reads (1 / 2 ^ 97)", "challenges of ML-DSA-65", -97, classical(128, ball[65], 2)),
    ("Rime/AdaptiveNumbers/Statement.lean", "(1 / 2 ^ 116) 87 56", "32 bytes", -116, classical(128, 256)),
    ("Rime/Mldsa87/Masked/Statement/Number.lean", "(1 / 2 ^ 75)", "challenges of ML-DSA-87", -75, quantum(150, ball[87])),
    ("Rime/Mldsa87/Masked/Statement/Number.lean", "(1 / 2 ^ 102)", "32 bytes", -102, quantum(150, 256)),
    ("Rime/Mldsa87/Stamped/Statement/Small.lean", "(1 / 2 ^ 80)", "challenges of ML-DSA-87", -80, quantum(150, ball[87])),
    ("Rime/Mldsa87/Stamped/Statement/Small.lean", "(1 / 2 ^ 102)", "32 bytes", -102, quantum(150, 256)),
    ("Graupel/Witness/LossSpec.lean", "late (2 ^ (-128 : ℝ))", "challenges of ML-DSA-65", -128, classical(84, ball[65], 2)),
    ("Graupel/Witness/LossSpec.lean", "late (2 ^ (-139 : ℝ))", "challenges of ML-DSA-65", -139, classical(84 + log2(9), ball[65], 2)),
    ("Graupel/Witness/LossSpec.lean", "quantumBound (2 ^ 90)", "challenges of ML-DSA-65", -128, quantum(90, ball[65])),
    ("Graupel/Witness/LossSpec.lean", "quantumBound (2 ^ 88)", "32 bytes among 2^38", -128, quantum(88, 256 - 38)),
    ("Graupel/Witness/LossSpec.lean", "2 ^ (1.21 : ℝ) * 2 ^ (-103 : ℝ)", "challenges of ML-DSA-65", -103, quantum(120, ball[65])),
    ("Graupel/Adaptive/Keygen/Statement/BackCosts.lean", "size y.1 (2 ^ 84) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p (2 ^ (-128 : ℝ))", "challenges of ML-DSA-65", -128, classical(84, ball[65], 2)),
    ("Graupel/Adaptive/Keygen/Statement/Made.lean", "s 1 (2 ^ (-128 : ℝ))", "32 bytes", -128, classical(128, 256)),
    ("Graupel/Keygen/Quantum/Joins/Statement/Resharing.lean", "IND-CCA at 2 ^ (-126)", "32 bytes", -126, quantum(128, 256)),
    ("ties/Refine/MoulinMajorityFull/KeyOnly/Statement.lean", "KeyOnlyBelow 0 1 (1 / 2 ^ 92)", "challenges of ML-DSA-65", -92, classical(129, ball[65], 2)),
    ("ties/Refine/MoulinMajorityFull/KeyOnly/Statement.lean", "(1 / 2 ^ 92) (1 / 2 ^ 84)", "32 bytes among 2^39", -84, classical(129, 256 - 39)),
    ("ties/Refine/MoulinMajorityFull/KeyOnly/Statement.lean", "KeyOnlyBelow (2 ^ 160) 1 (1 / 2 ^ 56)", "challenges of ML-DSA-65", -56, quantum(160, ball[65])),
    ("MoulinMajority/StandardKem/Joined.lean", "0 (1 / 2 ^ 59) (kemTerm k M (1 / 2 ^ 90))", "challenges of ML-DSA-65", -59, quantum(164, ball[65])),
    ("MoulinMajority/StandardKem/Joined.lean", "0 (1 / 2 ^ 59) (kemTerm k M (1 / 2 ^ 90))", "32 bytes", -90, quantum(164, 256)),
    ("MoulinUnaided/Statement/Active.lean", "advantage `2^-76`", "32 bytes", -76, classical(180, 256)),
    ("Glaze/Witness/Chain.lean", "st := bits 98", "challenges of ML-DSA-65", -98, classical(128, ball[65], 2)),
    ("Glaze/Witness/Chain.lean", "prf := bits 127", "32 bytes", -127, classical(128, 256)),
    ("Pingo/Bound/Witness/Chain.lean", "2 ^ 12 * bits 98", "challenges of ML-DSA-65", -98, classical(128, ball[65], 2)),
    ("Nilas/Statement/Number.lean", "≤ 1 / 2 ^ 62", "challenges of ML-DSA-65", -62, quantum(161, ball[65])),
    ("AllLive/Statement/Numbers.lean", "Qh ≤ 2 ^ 96", "challenges of ML-DSA-65", -128, classical(96, ball[65], 2)),
    ("AllLive/Statement/Numbers.lean", "Qh ≤ 2 ^ 96", "32 bytes", -128, classical(96, 256)),
    ("Ml87/Pingo/Rate/Witness.lean", "≤ 2⁻¹ ^ 96", "challenges of ML-DSA-87", -96, classical(128, ball[87], 2)),
]
for file, text, what, number, chance in SEARCHES:
    check(f"{file}, {what}: {number}, {chance:.2f}", text in (LEAN / file).read_text() and chance <= number)
check("control: 2^-99 at 2^128 calls, and 2^-128 at depth times calls 2^120, lie under the search among challenges",
      classical(128, ball[65], 2) > -99 and quantum(120, ball[65]) > -128)

print("Readings that the statements give beside their numbers, in log2")
mlwe65 = price(20 / 3, 20 / 3, "classical", 6, 5)
for name, value, page in (
        ("Graupel, lattice attacks at 2^84 calls", 84 - mlwe65, -97),
        ("Graupel in turns, the search at 2^128 calls and 2.1 bits of loss", 2.1 + classical(128, ball[65], 2), -96.3),
        ("Nilas, 2^40 terms of MLWE at 2^128 calls", 40 + 128 - mlwe65, -13),
        ("Glaze, its hidden piece at 2^128 calls", 128 - price(7.2**2, 1.47**2, "classical", 6, 5), -55),
        ("late approval, calls and depth times calls at which the search reaches 2^-128", ball[65] + 1 - 128, 98),
        ("the same in superposition", ball[65] - 2 - 128, 95),
        ("Pingo, the search at 2^180 calls", classical(180, ball[65], 2), -46),
        ("Freshet, work at which the rule gives 2^-128", mlwe65 - 128, 53)):
    check(f"{name}: {value:.2f}, printed {page}", abs(value - page) < 0.5)

print("Rime at ML-DSA-87, masked form: log2 of the linear rule, at 2^120 calls and at the calls that Lean counts for a solver")
work = lambda t, n, w: 200 * (n + comb(n, t - 1) + 1) ** 2 + 5 * w
masked, on_bytes = [], []
for m in re.finditer(r"⟨(\d), (\d), \.(?:gauss (\d+) (\d+)|uniform), (\d+),", (LEAN / "Rime/Mldsa87/Model/Rows.lean").read_text()):
    t, n, K = int(m[1]), int(m[2]), int(m[5])
    w = (2 * n + 24) * (K + 1)
    g, k = work(t, n, w), max(2, t)
    own = lambda x: log2(2 * g * (g + k + 1) + 2 * (w + 3 * (K + 1) * x * 481)) + 93
    masked.append(dict(n=n, v=(int(m[3]) / 256, int(m[4]) / 256) if m[3] else (2, 2), kem=add(120, log2(g * (g + 2)) + 93),
                       key=add(120 + log2(2 * k - 1), own(9)), target=add(120 + log2(2 * k - 1), own(16))))
    wide = lambda x: add(119 + log2(k + 1), log2(2 * (112 * (g * (g + k + 1) + 1) + 2 * (w + 3 * (K + 1) * x * 481))) + 93)
    on_bytes.append(dict(masked[-1], kem=add(119 + log2(3), log2(4 * g * (g + 2) + 2) + 93), key=wide(9), target=wide(16)))
check("48 rows", len(masked) == 48)
print(f"  calls of a solver of ML-KEM-1024: {span([r['kem'] for r in masked])}; prices {kem1024['classical']:.1f}, {kem1024['quantum']:.1f}")
for model in ("classical", "quantum"):
    kem = [r["kem"] - kem1024[model] for r in masked]
    key = [r["key"] - price(*r["v"], model) for r in masked]
    print(f"  {model} sieve: ML-KEM-1024 {120 - kem1024[model]:.1f}, {span(kem)}; MLWE {span(key)}; "
          f"SelfTargetMSIS {span([r['target'] - target87[model] for r in masked])}")
    check("MLWE and SelfTargetMSIS under -75", max(key) <= -75 and max(r["target"] for r in masked) - target87[model] <= -75)
    check("MSIS under -75, identity keys under -102", max(r["target"] for r in masked) - msis87[model] <= -75 and 121 - price(2, 2, model) <= -102)
    over = [r["n"] for r, x in zip(masked, kem) if x > -102]
    check(f"ML-KEM-1024 over -102 at {len(over)} rows", not over if model == "classical" else len(over) == 10 and min(over) == 6 and max(kem) < -95)

for model in ("classical", "quantum"):
    kem = [r["kem"] - kem1024[model] + 102 for r in on_bytes]
    key = [r["key"] - price(*r["v"], model) + 75 for r in on_bytes]
    over = [sum(x > 0 for x in xs) for xs in (kem, key)]
    print(f"  on bytes, {model} sieve: ML-KEM-1024 up to {max(kem) - 102:.1f}, over -102 at {over[0]} rows; MLWE up to {max(key) - 75:.1f}, over -75 at {over[1]} rows")
    check("as printed, in groups of six or more", over == ([0, 0] if model == "classical" else [13, 10])
          and all(r["n"] >= 6 for r, x, y in zip(on_bytes, kem, key) if max(x, y) > 0))
    check("SelfTargetMSIS and MSIS under -75", max(r["target"] for r in on_bytes) - msis87[model] <= -75)

print("Rime at ML-DSA-87, stamped form: prices of the instances on columns, and log2 of the calls that each number allows")
sheets = []
for m in re.finditer(r"line ((?:\d+ )+)\[([\d, ]+)\],\s*[^\n]*\], \d+, \d+, \((\d+), (\d+)\), \(\d+, \d+\), \((\d+), (\d+)\)",
                     (LEAN / "Rime/Mldsa87/Proof/Figures/NumSpec.lean").read_text()):
    a = list(map(int, m[1].split()))
    t, n, K, columns = a[0], a[1], a[4], 8 * len(m[2].split(","))
    g = work(t, n, 2 * (2 * K + columns) + (n + 7) * (K + 1))
    w = (2 * n + 28) * (K + columns + 1)
    own = lambda c, more: log2(c * g * (g + max(2, t) + 1) + 2 * more) + 93
    P, Z = (int(m[3]), int(m[4])), (int(m[5]), int(m[6]))
    sheets.append(dict(piece=(a[2] / 256, a[3] / 256), column=(a[15], a[16]), second=tuple(x / 1000 for x in P), first=tuple(x / 1000 for x in Z),
                       second_wider=tuple(4 * x / 1000 for x in P), first_wider=tuple(9 * x // 10 / 1000 for x in Z),
                       calls=add(120 + log2(K + 9), own(K + 9, (w + 8 * K + 8) * (K + 8) + 4 * (2 * K + 4) * (K + 8))),
                       named=add(120 + log2(max(3, t)), own(3, 2 * w + 28 * K + 32)),
                       kem=add(120, log2(g * (g + 2)) + 93)))
    wide = lambda c, more: add(119 + log2(max(c, t) + 1), log2(2 * (56 * c * (g * (g + max(2, t) + 1) + 1) + 4 * more)) + 93)
    sheets[-1].update(bytes_calls=wide(K + 10, (w + 8 * K + 8) * (K + 8) + 4 * (2 * K + 4) * (K + 8)), bytes_named=wide(4, 2 * w + 28 * K + 32),
                      bytes_kem=add(119 + log2(3), log2(4 * g * (g + 2) + 2) + 93))
check("nine rows", len(sheets) == 9)
print(f"  calls of a solver: on columns {span([s['named'] for s in sheets])}, on a piece {span([s['calls'] for s in sheets])}, of ML-KEM-1024 {span([s['kem'] for s in sheets])}")
room, wide_room = {}, {}
for name, number, calls in (("first", -250, "named"), ("second", -210, "named"), ("column", -155, "named"), ("first_wider", -250, "named"),
                            ("second_wider", -210, "named"), ("piece", -80, "calls")):
    for model in ("classical", "quantum"):
        p = [price(*s[name], model) for s in sheets]
        room[name, model] = [x + number - s[calls] for x, s in zip(p, sheets)]
        wide_room[name, model] = [x + number - s["bytes_" + calls] for x, s in zip(p, sheets)]
        print(f"  {name}, {model} sieve: price {span(p)}, allows {span([x + number for x in p])}, room {span(room[name, model])}, on bytes {span(wide_room[name, model])}")
short = {k for k, v in room.items() if min(v) < 0}
check("at the widths of the table only 2^-210 and 2^-80 lie under the rule, and only with a quantum sieve", short == {("second", "quantum"), ("piece", "quantum")})
check("the wider second summand leaves 32 bits or more on both summands", min(room["first_wider", "quantum"] + room["second_wider", "quantum"]) >= 32)
check("on bytes the same two, by up to 14 and 8 bits, and 25 bits of room with the wider summand",
      {k for k, v in wide_room.items() if min(v) < 0} == short and min(wide_room["second", "quantum"]) > -14 and min(wide_room["piece", "quantum"]) > -8
      and min(wide_room["first_wider", "quantum"] + wide_room["second_wider", "quantum"]) >= 25)
check("ML-KEM-1024 under -102, SelfTargetMSIS under -80, on bytes too",
      max(s["bytes_kem"] for s in sheets) - kem1024["quantum"] <= -102 and max(s["bytes_calls"] for s in sheets) - target87["quantum"] <= -80)

print("Scan for one form, a named advantage or Hard with a power of 2 on one line: each file that has it is read above")
NUMBER = r"(?:1 / 2 \^ \d+|2⁻¹ \^ \d+|2 \^ \(-[\d.]+)"
PREMISE = re.compile(r"\b(?:adv[A-Z]\w*|\w*Adv|mlwe\w*|stmsis\w*|msis\w*|selfTarget|euf|cca|prf|forge|hardness|keyOnly\w*)\b[^→∧≤]*≤ " + NUMBER + r"[^→∧≤+]*→"
                     r"|\bHard\w* [^→∧]*\(" + NUMBER)
READ = {file for file, *_ in SEARCHES} | {
    "Rime/Mldsa87/Masked/Statement/Stock.lean", "Rime/Mldsa87/Masked/Statement/BytesNumber.lean",
    "Rime/Mldsa87/Proof/HashBytes/WitSpec.lean", "ties/Refine/RimeStamped/Statement/OuterBound.lean",
    "ties/Refine/AllLive/Statement/Asked.lean", "ties/Refine/AllLive/Statement/Ends.lean", "ties/Refine/AllLive/Statement/Headed.lean",
    "Common/Ladder/Witness/Classes.lean",  # a loss in bits, with no count of calls
}
code = lambda text: re.sub(r"--.*", "", re.sub(r"/-.*?-/", "", text, flags=re.S))
stated = lambda path: any(w in str(path) for w in ("Statement", "Spec", "Claim", "Numbers", "Witness", "Model", "Main"))
found = {str(p.relative_to(LEAN)) for p in LEAN.rglob("*.lean")
         if stated(p.relative_to(LEAN)) and ".lake" not in p.parts and "Rust" not in p.parts
         and any(PREMISE.search(l) for l in code(p.read_text()).split("\n") if not re.match(r"\s*(theorem|lemma|have|obtain|exact|refine)\b", l))}
print("  not read: " + (", ".join(sorted(found - READ)) or "none"))
check("none", not found - READ)
check("control: the scan finds planted lines", all(PREMISE.search(l) for l in (
    "advTarget S A ≤ 1 / 2 ^ 128 → chance A ≤ x", "Hard U A (1 / 2 ^ 102) δ →", "mlwe a b + stmsis65 c ≤ 2⁻¹ ^ 96 →")))
print("failed: " + ", ".join(bad) if bad else "all checks hold")
sys.exit(bool(bad))
