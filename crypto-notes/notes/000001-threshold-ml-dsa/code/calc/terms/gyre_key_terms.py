#!/usr/bin/env python3
"""The terms on the key in the bounds on majority Gyre, at the counts where pages give sizes of the other terms.

Run: python3 gyre_key_terms.py
Pages: lean/GUIDE-moulin.md, proofs/gyre-links.md (section 6), security/margins.md and the comments on the totals in lean/Gyre.
Prices are those of margins/tables.out under the linear rule, and a search among challenges is priced as in proofs/quantum-lift.md, section 7.
Counts of calls are those of the named Lean definitions. All figures are base-2 logarithms, and each line ends with ok if it meets the figure that the pages print, as copied here.
"""
import re
import sys
from math import comb, log2
from pathlib import Path

CALC = Path(__file__).resolve().parents[1]
NOTE, good = CALC.parents[1], True


def show(label, values, printed, digits=0):
    global good
    met = [round(v, digits) for v in values] == printed
    good &= met
    print(f"{label}: {', '.join(f'{v:.2f}' for v in values)}; {'ok' if met else 'MISSED'}")


def row(name):
    line = next(x for x in (CALC / "margins/tables.out").read_text().splitlines() if x.startswith(f"| {name} |") and x.count("|") > 7)
    return [x.strip() for x in line.split("|")]


KEY, KEY_CORE, KEY_SIEVE = (float(row("ML-DSA-65, MLWE")[i]) for i in (7, 4, 8))
MASKS, MASKS_SIEVE = (float(row("Gyre's masks")[i]) for i in (6, 7))
TRIES = -log2(float(re.search(r'"accept": ([\d.]+)', (CALC / "gyre/circuit.out").read_text())[1]))
CHALLENGES = log2(comb(256, 49)) + 49
CALL, QUANTUM_CALL = 18, 21  # gates
print(f"prices: key {KEY}, {KEY_CORE} in Core, {KEY_SIEVE} with a quantum sieve; masks {MASKS}, {MASKS_SIEVE}; challenges {CHALLENGES:.1f}; attempts for a signature {TRIES:.2f}")

print("== classical queries, 2^128 calls")
one, own = 128 + CALL - KEY, 128 + CALL - MASKS
show("one term on the key, in gates and in Core; one at the masks' width", [one, 128 - KEY_CORE, own], [-58, -53, -142])
show("2^10 key generations, 2^67 attempts: signer, MLWE-65, masks' width", [10 + one, 77 + one, 77 + own], [-48, 19, -65])
show("the calls from which these 2^77 terms of MLWE-65 pass 1", [KEY - CALL - 77], [109])
show("key generations times attempts, and signatures under one key generation, at which MLWE-65 reaches 1", [-one, -one - TRIES], [58, 55])
show("masks' width at 2^64 signatures, for each key generation", [64 + TRIES + own], [-75])

print("== the solvers' own steps (Cost.Gyre.steps at 814 passes, 2^13 steps a permutation, messages of 2^20 bits, 72 gates a step)")
price = lambda n: 2**13 * (n // 1088 + 2)
steps = log2(208 * 814**2 * (2**28 + 10 * 2**13) + 2**27 + 2 * price(2**20 + 2**14)) + log2(72)
plateau = lambda keys, tries, level, each=steps: keys + 2 * tries + each - level
n = 64 + TRIES
show("MLWE-65 at 2^10 key generations: 2^67 attempts, 2^64 signatures, the same under one budget of 2^40 steps",
     [plateau(10, 67, KEY), plateau(10, n, KEY), plateau(10, n, KEY, 40 + log2(72))], [1.4, 0.3, -14.8], 1)
show("one budget at 2^67 attempts", [plateau(10, 67, KEY, 40 + log2(72))], [-14])
show("key generations from which it passes 1 at 2^64 signatures", [-plateau(0, n, KEY)], [9.7], 1)
show("level of the cell at 2^10 key generations, and the solvers' own gates", [KEY - n - 10, n + steps], [127.4, 127.6], 1)
show("masks' width and signer at 2^10 key generations", [plateau(10, n, MASKS), 10 + n + steps - KEY], [-84, -66])

print("== quantum queries, q = d = h = 2^96")
Q = 2**96


def many(parties, moves, nines):
    """Calls of the solvers for the key and for links (Gyre.Party.Many.Lifted.ByCircuits), both with the reads of the table, at as many frames as moves."""
    busy = 16 * (parties + 2)**2
    a, h = 300 * 2 * moves, (2**23 + 32 * parties) * (nines + moves)
    return (2**27 * (parties + 1) + 16 * busy) * (a + 2) + 6 * (h + Q), busy * (a + 2) + 2 * h + 2 * Q


def single(parties, moves, nines):
    """Calls of the solvers for the key with one record (Gyre.Own.OneOnBytes), with the reads of the table."""
    return 2**27 * 8 * (parties + 2)**2 * ((parties + 140) * 2 * moves + 2) + 6 * (256 * (parties + 2)**2 * (nines + moves) + Q)


search = lambda calls: 2 * log2(calls) - CHALLENGES
gates = lambda calls: log2(5 * Q * 2**QUANTUM_CALL + calls * 2**CALL)
kem = lambda members, seeds, calls: log2(4 * members) + seeds + 2 * log2(calls) - 256
four = lambda calls, signatures: [2 + search(calls), 2 + signatures + TRIES + gates(calls) - KEY_SIEVE, 2 + signatures + TRIES + gates(calls) - MASKS_SIEVE]
total = lambda *x: log2(sum(2**v for v in x))
key, link = many(2**10, 2**55, 2**77)
show("control, 2^55 moves: calls for key and links, KEM at 25 and 128 members", [log2(key), log2(link), kem(25, 30, link), kem(128, 30, link)], [103, 101, -17, -15])
e, m, w = four(key, 46)
show("for each key generation: signer in the solver's calls", [e], [-17])
show("signer at the adversary's own queries, MLWE-65 and masks' width at 2^46 signatures", [2 + search(Q), m, w], [-31, -20, -95])
show("key generations that leave nothing, on MLWE-65 and without", [-total(e, m), -e], [17, 17])
show("one record at 17 of 25: calls, and the three terms", [log2(single(25, 2**55, 2**77)), *four(single(25, 2**55, 2**77), 46)], [103, -17, -20, -95])
void = 256 - 30 - log2(4 * 25)
show("void from d q: KEM at 25 members and 2^30 link seeds, on bytes and on typed inputs", [void, void + 1], [219, 220])
show("free depth, void from: KEM at 25 members, hash above 25 members, search at one key generation", [void / 2, 214 / 2, (CHALLENGES - 2) / 2], [110, 107, 112])
show("key generations from which the search comes before the KEM", [CHALLENGES - 2 - void], [4])
nines = 2**55 * 25 * 4.5e6 / 9  # 4.5 MB received by each of 25 members for a signature (README.md)
key, link = many(2**10, 2**64, nines)
show("2^64 moves, many records among 2^10 parties: calls, signer, MLWE-65, masks' width", [log2(key), *four(key, 55)], [110, -3, -4, -80])
show("one record", [log2(single(25, 2**64, nines)), *four(single(25, 2**64, nines), 55)], [112, 0, -2, -78])
show("KEM at 25 members: 2^30 and 2^40 link seeds; 2^40 among 2^20 parties", [kem(25, 30, link), kem(25, 40, link), kem(25, 40, many(2**20, 2**64, nines)[1])], [-14, -4, 25])
print("== typed inputs (Gyre.Records.Typed.Lifted.Total), priced at the adversary's own queries")
links, term = log2(50) + 30 + 2 * 96 - 256, 96 + QUANTUM_CALL
show("links, signer for each key generation, key generations at which it passes the links", [links, 1 + search(Q), links - 1 - search(Q)], [-28, -32, 4])
show("MLWE-65: one term; NG N at which the terms pass the links and 1", [term - KEY_SIEVE, links - 1 - term + KEY_SIEVE, KEY_SIEVE - term - 1], [-75, 45, 74])
show("2^20 keys and 2^64 attempts: signer, MLWE-65, masks' width", [21 + search(Q), 85 + term - KEY_SIEVE, 85 + term - MASKS_SIEVE], [-12, 10, -65])
typed = (2**27 * (2**10 + 1) + 256 * (2**10 + 2)**2) * (2**60 + 2) + 5 * Q  # Gyre.Records.Typed.Lifted.Joins at Corner
show("in the solver's calls, and with ten evaluations for a query: calls and signer", [log2(typed), 1 + search(typed), log2(typed + 10 * Q), 1 + search(typed + 10 * Q)], [99, -27, 100, -24])
typed = 2**27 * 8 * 27**2 * (2**64 + 2) + 5 * Q  # Gyre.Keyed.Typed.Lifted.Joins at 17 of 25
show("one record at 2^64 moves: calls and signer", [log2(typed), 1 + search(typed)], [104, -17])

print("== pages: a passage that gives these sizes of the other terms also gives those on the key")
plain = lambda text: re.sub(r"\$\x60|\x60\$|[{}\x60 ]", "", text)
SIZES = {r"are2\^-1\d\dwithshortmasks": r"2\^-48", r"2\^-70\.7": r"2\^-58", r"KEM.{0,400}2\^-17(?![\d.])": r"amongchallenges|4eisnear",
         r"linksgive2\^-28": r"2\^-32", r"(linksgive|KEMcometo)about2\^-25": r"2\^-24"}
untold = lambda text, then="": [s for s, key in SIZES.items() if re.search(s, plain(text)) and not re.search(key, plain(text + then))]
pages = [NOTE / "lean/GUIDE-moulin.md", *NOTE.glob("proofs/gyre*.md"), *NOTE.glob("ideas/test-opened/*.md")]
pages += [p for d in ("lean/Gyre", "lean/ties/Refine/Gyre") for p in (NOTE / d).rglob("TOPS.txt")]
read = lambda p: "".join(re.findall(r"(?ms)^##+ Majority Gyre.*?(?=^#|\Z)", p.read_text())) if p.name.startswith("GUIDE") else p.read_text()
parts = [(p, x, y) for p in pages for lines in [[x for x in read(p).splitlines() if x]] for x, y in zip(lines, lines[1:] + [""])]  # a paragraph with the next
parts += [(p, x, "") for p in (NOTE / "lean/Gyre").rglob("*.lean") if "Statement" in str(p) for x in re.findall(r"/-[-!].*?-/", p.read_text().replace("\n", " "))]
found = sorted({str(p.relative_to(NOTE)) for p, x, y in parts if untold(x, y)})
show("passages that do not" + "".join(" " + f for f in found), [len(found)], [0])
show("control: sizes that the scan meets", [sum(any(re.search(s, plain(x)) for _, x, _ in parts) for s in SIZES)], [5])
show("control: planted passages that it finds", [sum(bool(untold(x)) for x in ("The terms of the KEM dominate, at $\x602^{-17}\x60$", "near \x602 ^ -70.7\x60"))], [2])
sys.exit(0 if good else 1)
