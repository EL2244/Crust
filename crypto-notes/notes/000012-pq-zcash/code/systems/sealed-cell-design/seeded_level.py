"""Section B.13: what the seeded level gives, and what shapes without it cost."""
import os
import sys
from math import comb, log2, sqrt

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                "../hash-node-design/shapes"))
from model import Shape

PINNED = {  # The strings of A.3, without the domain byte.
    "P_S": "8,25,1,1,8,1,200,5,12,35,19,3,11,17,18/38,325,3",
    "P_L": "8,25,1,1,8,1,112,5,12,36,18,4,11,16,13/26,188,3",
    "Au": "12,52,1,1,8,1,288,6,13,43,20,5,12,16,19/60,475,4",
    "J": "12,52,1,0,0,1,432,6,11,68,19,5,12,17,19/82,690,4",
    "W": "17,106,1,0,0,1,704,7,11,198,17,4,10,82,14,4,9,30,12/77,956,5",
    "D": "13,106,1,0,0,1,512,7,12,59,18,5,11,20,17/83,759,4",
    "rel": "12,52,1,1,8,1,376,6,14,39,21,5,13,15,18/85,629,3",
    "S": "11,52,1,0,0,1,448,6,14,36,18,4,13,16,14/93,781,4",
}
OPEN = {  # Shapes whose last level is an ordinary one.
    "P_S": "8,25,1,1,8,1,200,5,12,35,19,3,11,28,19",
    "Au": "12,52,1,1,8,1,649,6,13,44,20,4,13,27,19",
    "J": "12,52,1,0,0,1,505,6,12,59,17,5,12,29,18",
    "W": "17,106,1,0,0,1,408,7,11,215,17,5,11,56,17,4,9,41,16",
    "D": "14,106,1,0,0,1,640,7,12,63,17,5,11,34,17",
    "rel": "12,52,1,1,8,1,439,6,14,41,18,5,13,26,16",
    "S": "12,52,1,0,0,1,533,6,14,38,15,4,13,27,15",
}
CIRCUITS = [  # The registry of A.3: name, shape, hash calls, and children by shape.
    ("P", "P_S", 158, {}), ("Au0", "Au", 1376, {}),
    ("Au", "Au", 2214, {"Au": 1}), ("Arr", "Au", 2135, {"J": 1}), ("J", "J", 3359, {"Au": 2}),
    ("wx", "W", 89167, {"P_S": 32, "Au": 32}), ("ws", "W", 22390, {"P_S": 8, "Au": 8}),
    ("wp", "W", 70367, {"P_S": 64}), ("wm", "W", 61063, {"W": 8}), ("wc", "W", 77693, {"W": 4}),
    ("wa", "W", 43743, {"rel": 8}), ("dr", "D", 5696, {"P_S": 2, "Au": 2}),
    ("da", "D", 7985, {"rel": 4}), ("dn", "D", 7746, {"W": 1}),
    ("rel, top", "rel", 2873, {"D": 1}), ("seal", "S", 1746, {"rel": 1}),
]
pinned = {name: Shape(text) for name, text in PINNED.items()}
plain = {name: Shape(text) for name, text in OPEN.items()}

print("The seeded level. The seeds' error is 2^-(gain - sets); 'weaker' is the weaker form")
print("of the bound. The weakest round is split into queries and grinding.")
print("shape  A/Johnson  seed words     gain     sets   weaker  queries  grinding  all rounds")
for name, s in pinned.items():
    assert all(s.conditions().values())
    n, k, rho, A = s.n[-1], s.dim, s.seeds, s.A
    N, size = k + rho - 1, k + 2 * rho - 1
    one_set, sets = rho * (64 - log2(s.w)), log2(comb(n, size))
    gain = one_set + log2(comb(A - rho, N))
    weaker = one_set - sets - log2(comb(size, rho)) + log2(comb(A, N))
    err = s.errors()
    weakest = max(err, key=lambda r: err[r][0])
    g = s.g[int(weakest.removeprefix("queries "))]
    print(f"{name:5} {A / sqrt(n * k):10.3f} {2 * rho:11} {gain:8.1f} {sets:8.1f} {weaker:8.1f}"
          f" {s.worst() - g:8.1f} {g:9} {s.total():11.2f}")

print("\nWithout the pin")
print("shape    bytes  without   calls  without   bits     room  largest circuit")
for name, s in plain.items():
    assert all(s.conditions().values())
    grown = max(calls + sum(c * (plain[x].calls() - pinned[x].calls()) for x, c in kids.items())
                for _, shape, calls, kids in CIRCUITS if shape == name)
    assert grown <= s.room() and s.worst() >= 132
    p = pinned[name]
    print(f"{name:5} {8 * p.words():8} {8 * s.words():8} {p.calls():7} {s.calls():8}"
          f" {s.worst():6.2f} {s.room():8} {grown:16}")
for label, names in (("a payment's two proofs", ("P_S", "Au")), ("the seal", ("S",))):
    old, new = (sum(x[n].words() for n in names) for x in (pinned, plain))
    print(f"growth of {label}: {100 * (new / old - 1):.1f}%")

# A query at the unique decoding radius passes with probability (1 + rate) / 2 > 1/2.
print(f"\nUnique decoding, with at most 24 grinding bits: more than {132 - 24} queries a level")
