#!/usr/bin/env python3
"""What the work of the counted programs leaves of the bounds for majority and helped Moulin under adaptive corruption.

Run: python3 adaptive-moulin-majority-plateaus.py
It serves proofs/adaptive-moulin-majority.md (section 10), security/ladder-hidden.md and lean/GUIDE-moulin.md.
The own steps T are the formula spent of Adaptive/Counted/Statement.lean at the table place of Adaptive/Counted/Numbers.lean, in
lean/MoulinMajority and lean/MoulinHelped. The prices of queries are steps and units of
lean/MoulinMajority/Counted/Forgery.lean at the table calls. The prices of the setup, the sampler and a permutation are the example prices
there, and the solver and the signatures of the bound from the stock signer have no price.
A solver with work W gets the advantage W / 2^price, by the linear rule of security/margins.md at the stored core-SVP prices of
margins/tables.out, with a step or a unit of a circuit read as one unit of the sieve. This reading is a convention. At the quantum price
the own steps count as classical. A plateau is the term of the loss for one key, and a sum of 1 or more is void.
The 9 bits for look-ups of equal values are the upper end that the head of Counted/Forgery.lean argues, and no count.
"""
from math import comb, log2
from pathlib import Path

CALC = Path(__file__).resolve().parent.parent
row = next(l for l in (CALC / "margins/tables.out").read_text().splitlines() if l.startswith("| ML-DSA-65, MLWE |")).split("|")
CLASSICAL, QUANTUM = float(row[4]), float(row[5])  # the columns Core and Core, quantum
KEYS, N, F = 2 ** 23, 128, 63
B, SIGMA, GAMMA, G = 2 ** 24, 2 ** 20, 2 ** 24, 2 ** 18  # Priced
CHALLENGES = comb(256, 49) * 2 ** 49  # FIPS 204, ML-DSA-65

FIXED = {8: [2 ** 40, 9 * 2 ** 57, 9 * 2 ** 75, 3 * 2 ** 40], 9: [2 ** 15, 2 ** 20, 2 ** 15, 9 * 2 ** 17],
         10: [2 ** 19, 9 * 2 ** 34, 9 * 2 ** 53, 2 ** 21], 11: [16, 9 * 2 ** 19, 9 * 2 ** 38, 64]}  # for the four kinds of program
# name: the places 16 to 19 (a move), 24 and 25 (a run at a party), 40 and 41 (a run with 16 replies), the moves that a run takes in
# spent, and the rounds of a phase that draw a table of their own
FORMS = {
    "six rounds": ((3 * 2 ** 52, 5 * 2 ** 22, 7 * 2 ** 29, 7 * 2 ** 14), (33 * 2 ** 49, 129 * 2 ** 21), (81 * 2 ** 55, 2 ** 24), 1, 0),
    "helped, four rounds": ((21 * 2 ** 49, 89 * 2 ** 17, 19 * 2 ** 27, 19 * 2 ** 12), (115 * 2 ** 50, 65 * 2 ** 19), (103 * 2 ** 54, 5 * 2 ** 20), 2, 4),
}
ROOM = 9 * 2 ** 22  # the places 4 and 5
CALLS = [[10421, 7, 2, 1210, 3, 7753, 0, 0, 2, 1, 1, 0, 2100, 960, 1, 6657], [193381, 0, 300, 135368, 3, 0, 0, 0, 0, 2, 1, 0, 27264, 0, 2, 0],
         [60006, 1, 11, 13206, 0, 0, 0, 0, 0, 2, 0, 0, 3264, 0, 1, 0]]  # H, ExpandA, a row of Tie; equal in both forms


def bill(steps, uses, perms=0, blocks=0):
    return steps + uses * (B + SIGMA + GAMMA) + G * (perms + blocks * (B // 1088 + 1))


def spent(form, moves, runs):
    move, run, patch, per, _ = FORMS[form]
    once = max(bill(*(FIXED[j][i] for j in (8, 9, 10, 11))) for i in range(4))
    return once + (moves + 1) * bill(*move) + min(moves / per, runs) * bill(*run) + min(moves / 16, runs) * bill(*patch)


def steps(j, bits):
    c = CALLS[j]
    return c[0] + c[1] * bits + G * (c[2] + 2 * (bits // 1088))


def units(j, bits, read, a):
    c = CALLS[j]
    return (c[3] + c[4] * bits + (0 if bits < c[15] else (c[5] + c[6] * min(bits, c[7]) + c[8] * a) * a) + c[9] * G
            + c[10] * G * ((bits + c[11]) // 1088) + (c[12] + c[13] * a + c[14] * G) * (read - 1))


def plateau(work, price):
    return 1.07 * (work / 2 ** price) ** (511 / 512) + 2.0 ** -133


def reaches(f):
    """The least x at which f(2^x) reaches 1."""
    lo, hi = 0.0, 250.0
    while hi - lo > 1e-6:
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if f(2 ** mid) >= 1 else (mid, hi)
    return hi


power = lambda x: "2^%.1f" % log2(x)
total = lambda x: "void" if x >= 1 else power(x)
print("prices: 2^%.1f classical, 2^%.1f quantum; challenges: %s" % (CLASSICAL, QUANTUM, power(CHALLENGES)))
print("work at which the sum over 2^23 keys is void for one advantage: 2^%.2f and 2^%.2f; for two, half of it"
      % tuple(reaches(lambda w: KEYS * plateau(w, p)) for p in (CLASSICAL, QUANTUM)))

proved = {"six rounds": (77 * 2 ** 128, 51 * 2 ** 142), "helped, four rounds": (61 * 2 ** 128, 87 * 2 ** 141)}
close = lambda runs: all(0.97 * t <= spent(f, 2 ** m, r) <= t for f in FORMS for (m, r), t in zip(((80, runs), (90, 2 ** 90)), proved[f]))
rows = lambda a: [units(*x, a) for x in ((0, 6657, 1), (0, 6657, 2), (1, 257, 150), (2, 0, 10))] == [u + n * G for u, n in ((865471, 7), (969331, 8), (4198475, 300), (42582, 11))]
print("check, T lies within 3%% under the bounds of Rows in Numbers.lean, and units meets four entries there: %s" % ("pass" if close(2 ** 71) and rows(106) else "WRONG"))
print("controls, 2^72 runs at parties; addresses of 105 bits: %s" % "; ".join("DID NOT FAIL" if x else "fails, as it must" for x in (close(2 ** 72), rows(105))))

print("\n== 1. Own steps, the plateau for one key and the sum over 2^23 keys")
print("form | moves; runs at parties | T | advantages | classical | quantum | the sums with 9 more bits on T for look-ups")
for form in FORMS:
    for m, r in ((80, 71), (90, 90)):
        t = spent(form, 2 ** m, 2 ** r)
        for k in (1, 2):
            print("%s | 2^%d; 2^%d | 2^%.2f | %d | %s | %s | %s" % (form, m, r, log2(t), k, *(
                "%s; %s" % (power(plateau(k * t, p)), total(KEYS * plateau(k * t, p))) for p in (CLASSICAL, QUANTUM)),
                "; ".join(total(KEYS * plateau(512 * k * t, p)) for p in (CLASSICAL, QUANTUM))))
print("bits on T that void the quantum sum at 2^80 moves in six rounds, one and two advantages: %.1f; %.1f"
      % tuple(reaches(lambda x: KEYS * plateau(x * k * spent("six rounds", 2 ** 80, 2 ** 71), QUANTUM)) for k in (1, 2)))
print("bits of the tables read in superposition, at 2^80 and 2^90 moves: %s; %s" % tuple(power(ROOM * (2 ** m + 2)) for m in (80, 90)))

print("\n== 2. Moves from which the own steps void the sum at the quantum price, for one and for two advantages")
print("form | 2^71 runs at parties | as many runs as the moves allow")
for form in FORMS:
    print("%s | %s | %s" % (form, *("; ".join("2^%.1f" % reaches(lambda m: KEYS * plateau(k * spent(form, m, cap(m)), QUANTUM)) for k in (1, 2))
                                    for cap in (lambda m: 2 ** 71, lambda m: m))))

print("\n== 3. Queries from which their answers, beside T at 2^80 moves in six rounds, void the sum, for one and for two advantages")
print("query | answer | price in steps | at the classical price | at the quantum price, with the search below left out")
T = spent("six rounds", 2 ** 80, 2 ** 71)
A = (ROOM * (2 ** 80 + 2)).bit_length()  # an address reaches the room; a circuit runs twice
for name, kind, q in (
        ("H on 600 bits", "steps", steps(0, 600)), ("H on mu and w1", "steps", steps(0, 6670)), ("ExpandA", "steps", steps(1, 270)),
        ("H on 600 bits, one block read", "circuit", 2 * units(0, 600, 1, A)), ("H on mu and w1, one block read", "circuit", 2 * units(0, 6657, 1, A)),
        ("ExpandA, one block read", "circuit", 2 * units(1, 257, 1, A)), ("ExpandA, all read", "circuit", 2 * units(1, 257, 150, A)),
        ("H on 2^24 bits", "steps", steps(0, B)), ("H on 2^24 bits, one block read", "circuit", 2 * units(0, B, 1, A))):
    print("%s | %s | %s | %s | %s" % (name, kind, power(q), *("; ".join(
        "2^%.1f" % reaches(lambda n: KEYS * plateau(k * (T + n * q), p)) for k in (1, 2)) for p in (CLASSICAL, QUANTUM))))
print("The search among the challenges, at 4 D n over their number for n queries in D layers, voids the sum alone")
print("layers | from, for one and for two advantages")
for d in (32, 64, 78, 86, 96, None):
    print("%s | %s" % ("2^%d" % d if d else "full depth", "; ".join(
        "2^%.1f" % reaches(lambda n: KEYS * plateau(4 * k * min(n, 2 ** d if d else n) * n, log2(CHALLENGES))) for k in (1, 2))))
print("in full depth with the constant 4 left out, for one advantage: 2^%.1f" % reaches(lambda n: KEYS * plateau(n * n, log2(CHALLENGES))))

# 4. A fall shows the streams of the party with all n parties, both ways, in each session in which it has a place (Stand.history in
# Adaptive/Model/Game.lean), and for helped Moulin also in each round of a phase in which it signs. The front cuts them to the parties of the
# session, and in a round to one use among the signers (fallen in Adaptive/Counted/Calls.lean). The twin draws the rest.
USES, STREAM, FEE = 38, 2 ** 21, 44 + 23  # uses and strands in Calls.lean; the fee of a value modulo P and of one modulo q (library)


def cut(n, size, falls, seats, rounds, uses, length):
    """Pairs of values that the falls show and the front cuts, for one run: its session among seats parties, and its rounds among size signers."""
    among = falls * (2 * size - falls - 1)  # ordered pairs of signers with a fallen end
    return length * (falls * 2 * uses * (n - seats) + rounds * (falls * 2 * uses * (n - size) + among * (uses - 1)))


def toy(n, size, falls, moved, rounds, uses, whole=True):
    """Lists the streams that a game with one run shows at the falls, and takes away those that the front passes on."""
    first, second = list(range(size)), list(range(size, 2 * size))
    seats = first + (second if moved else [])
    fallen = first[:falls] + (second[:falls] if moved else [])
    shown, passed = set(), set()
    for table in range(rounds + 1):
        for j in fallen:
            for i in range(n) if whole else seats:
                for u in range(uses):
                    for edge in ((j, i), (i, j)):
                        if i != j:
                            shown.add((table, edge, u))
                            if i in seats and (table == 0 or u == 0):
                                passed.add((table, edge, u))
    return len(shown - passed)


sizes = [(n, s, f, mv, r, u) for n in (12, 17) for s in (3, 5) for f in (1, 2) for mv, r in ((0, 0), (1, 0), (0, 3), (0, 8)) for u in (2, 5)]
meets = lambda whole: all(toy(*x, whole) == cut(x[0], x[1], x[2] * (1 + x[3]), x[1] * (1 + x[3]), x[4], x[5], 1) for x in sizes)
print("\n== 4. The draws of the twin, made whole at 2^23 committees of 128, for 2^71 runs")
print("toy of the cut streams at %d sizes: %s" % (len(sizes), "pass" if meets(True) else "WRONG"))
print("control, tables for the parties of the session alone: %s" % ("DID NOT FAIL" if meets(False) else "fails, as it must"))
print("form | runs | pairs of values | steps | with T, the sum for one and for two advantages: classical | quantum")
for form, what, falls, seats in (("six rounds", "batches", F, N), ("six rounds", "resharings", 2 * F, 2 * N),
                                 ("helped, four rounds", "batches with 32 phases", F, N)):
    pairs = 2 ** 71 * cut(N * KEYS, N, falls, seats, 32 * FORMS[form][4], USES, STREAM)
    w = spent(form, 2 ** 80, 2 ** 71) + FEE * pairs
    print("%s | %s | %s | %s | %s | %s" % (form, what, power(pairs), power(FEE * pairs),
                                           *("; ".join(total(KEYS * plateau(k * w, p)) for k in (1, 2)) for p in (CLASSICAL, QUANTUM))))
