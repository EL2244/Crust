"""Cells of Table 2 in security/ladder.md for designs that hide the key in MPC or FHE, beside those that ladder-rows.py prints.

Run: python3 ladder-rows-hidden.py
Each line is headed by the row's name. Core losses are read at an advantage of 2^-128, and residual terms at 2^128 classical
hash queries with all advantages at zero. Formulas and constants are those of the theorem that a comment names, and a few
figures are read from the stored output of another script. All figures are base-2 logarithms, rounded to nearest.
Rough parts: the constant in a term O(Q_h) is read as 1, and cycles are seconds at 3.8 GHz, the highest clock of the
processor of the benchmarks.
"""
import json
import re
import sys
from math import exp, log2
from pathlib import Path

CALC = Path(__file__).resolve().parents[1]
q, P, Q = 8380417, 240 * 8380417 * 2**13 + 1, 2.0**128
two = lambda x: 2.0**x
loss = lambda f: 128 + log2(f(two(-128)))
show = lambda row, *cells: print(row + " | " + "; ".join(f"{name} {x:.2f}" for name, x in cells))
stored = lambda path, pattern: [float(x) for x in re.search(pattern, (CALC / path).read_text()).groups()]
rows = lambda name, what: [r["value"] for r in map(json.loads, (CALC.parents[1] / f"benchmarks/rows/{name}.jsonl").read_text().splitlines()) if r["what"] == what]
FAIL_RATE = two(-174.8)  # of ML-KEM-1024
RESHARING = 128 * 127 + 2 * 128 * 128  # ciphertexts of a resharing among 128, as adaptive-late-committees.py counts them


# proofs/moulin-signing.md, Theorem A at alpha = 2^14, and proofs/moulin-unaided.md, Theorem 1 with the caps of its Table 1
def signing(core, attempts, shares, small, late=1, power=511 / 512):
    p3 = (core + small * two(-254)) / late + small * Q * Q * two(-513)
    p2 = small * two(-200) + exp(attempts * two(-87.4)) * (1.0022 * p3**power + small * two(-139))
    return exp(shares * two(-88.5) + shares * (2**14 - 1) * two(-43.5)) * p2 ** (1 - two(-14))


def unaided(core=0, runs=two(64), attempts=two(60), small=1, **k):
    moves = two(22)
    checks = (attempts + 2 * runs + 2 + 3 * moves) * float(P) ** -3 + runs * two(-300)
    return small * (runs * two(-130.7) + two(-271)) + exp(runs * two(-75.78)) * (small * checks + signing(core, attempts, moves + 1, small, **k))


channels = two(38) * FAIL_RATE + Q * Q * two(-513) + two(-146)
show("Unaided Moulin", ("core", loss(lambda a: unaided(a, small=0))), ("released", loss(lambda a: unaided(a, small=0, late=1 - 0.607))),
     ("ciphertexts of 2^22 resharings among 128", 22 + log2(RESHARING)), ("own MLWE", log2(256 * (two(22) + 1) * two(64))), ("ring-LWE", log2(5 * two(64))),
     ("residual per key", log2(unaided())), ("at 2^40 runs and attempts", log2(unaided(runs=two(40), attempts=two(40)))), ("channels, once", log2(channels)))

# proofs/moulin-majority.md: section 4 (plain form), section 6 (counts of ciphertexts) and section 8; kemTerm in lean/MoulinMajority/StandardKem/Joined.lean
plain = lambda a: 1.07 * a ** (511 / 512)
ideal = lambda keys, run: two(64) * run + keys * two(-133) + Q * Q * two(-513)
counts = (("ML-KEM under caps, 2^23 key runs", 23 + log2(RESHARING)), ("with no caps, 2^20 keys", 20 + 23 + log2(255)), ("keys times the cap on ciphertexts", 20 + 39), ("the same at 2^30 keys", 30 + 39))
show("Majority Moulin, plain and packed", ("core", loss(plain)), *counts, ("a ciphertext guessed early, at 2^73 messages", log2(two(59) * two(38) * (two(73) + 2) * two(-255))),
     ("the same at 2^30 keys", log2(two(69) * two(38) * (two(73) + 2) * two(-255))),
     ("ideal channels, one key", log2(ideal(1, two(-329)))))
show("Helped Moulin", ("core", loss(plain)), *counts, ("ideal channels, one key, 2^64 runs", log2(ideal(1, two(-329) + two(-169)))))

# proofs/graupel.md, Theorem 1, and proofs/graupel-keygen.md, Lemma 0 and Theorem 1
passing, = stored("graupel/accept_rate.out", r"p_key, rounded down: ([\d.]+)")


def graupel(core=0, small=1):
    y = small * two(-199) + two(0.0001) / passing * core
    z = small * (Q * (two(-256) + two(-316)) + Q * Q * two(-513) + two(-256.9)) + two(0.115) * y ** (449 / 450) + small * two(-136.7)
    return small * (two(-130.9) + Q * Q * two(-511) + two(-250.9)) + (exp(two(-5.42)) * z) ** (1 - 1 / 4096)


def generated(win, small=1):
    inner = exp(two(-17.90)) * (exp(640 * two(-12.44)) * (win + small * (two(-183) + two(-135.4)))) ** (639 / 640)
    return small * (two(-130.7) + two(-294) + two(-130.16) + Q * two(-525)) + inner


seeds = Q * (two(-256) + two(-512)) / passing
cycles = lambda ms: log2(max(ms) / 1000 * 3.8e9)
block = cycles(rows("graupel-fhe", "cpu-block"))
show("Graupel", ("core with no dealer", loss(lambda a: generated(graupel(a, 0), 0))), ("core, more with no dealer", loss(lambda a: generated(graupel(a, 0), 0)) - loss(lambda a: graupel(a, 0))), ("residual per key generation", log2(generated(graupel()))),
     ("its channels, once", log2(channels + Q * two(-512))), ("residual if the dealer expands seeds", log2(graupel() + seeds)),
     ("cycles of a block (graupel-fhe, cpu-block)", block), ("of 2^64 blocks", 64 + block))

keys, birth, parts = stored("security/adaptive-late-committees.out", r"among 128, run once, no key in both lists: keys ([\d.]+), made [\d.]+, caps at birth ([\d.]+), cap on parts ([\d.]+)")
show("caption, committees named during the run, from adaptive-late-committees.out", ("one list per key", birth), ("a cap on parts", parts), ("a cap of 2^64 on runs alone", keys + 64))

near = lambda x, y: abs(x - y) < 0.011
engine, floor, few = stored("moulin/proof_bounds.out", r"alpha 2\^14: .* becomes 2\^-([\d.]+), .* floor of one key 2\^(-[\d.]+)") + stored("moulin/proof_bounds.out", r"2\^40 runs and attempts: 2\^(-[\d.]+)")
bare, seeded = stored("graupel/proof-numbers.out", r"Q_h = 2\^128: (-[\d.]+); with the seeded key: (-[\d.]+)")
met = near(loss(lambda a: unaided(a, small=0)), 128 - engine) and near(log2(unaided()), floor) and near(log2(unaided(runs=two(40), attempts=two(40))), few)
met = met and near(log2(graupel()), bare) and near(log2(graupel() + seeds), seeded)
seen = not near(loss(lambda a: unaided(a, small=0, power=255 / 256)), 128 - engine) and not near(log2(graupel() + 2 * seeds), seeded)
print("ok  " if met else "FAIL", "the formulas return the figures of moulin/proof_bounds.out and graupel/proof-numbers.out")
print("ok  " if seen else "FAIL", "control: another power in Theorem A, or twice the term for seeds, does not return them")
sys.exit(0 if met and seen else 1)
