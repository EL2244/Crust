#!/usr/bin/env python3
"""Where the bounds on the code of majority Moulin (sealed layer off) stop saying anything: hash terms, the work of the solvers, and the coordinator's stop.

Run: python3 majority-code-work.py
It serves proofs/moulin-majority.md (section 9), ideas/test-hidden/moulin-majority.md, ideas/test-hidden/moulin-helped.md and lean/TIES.md.
Helped Moulin keeps the same lists, and its phases of six rounds send the same tags.
The terms are those of lean/ties/Refine/MoulinMajority/Attempts/Statement.lean, the lists those of HiddenStore in
lean/MoulinMajority/Model/Bytes/Game.lean and of the relay in lean/ties/Refine/MoulinMajority/Statement/Game.lean, the counted steps those of
lean/MoulinMajority/Counted/ForgeryNumbers.lean, and the stop that of lean/ties/Refine/MoulinMajorityFull/Proof/LevelStop.lean.
As written, a step is one test on an entry of a list, and each count is that of one list under honest use, so it is a lower bound.
The table of a private oracle is read in one step (../security/resets-moulin-majority-work.py counts it as written).
The prices of ML-DSA-65 are the stored ones of margins/tables.out: core-SVP with a step read as one unit, or gates at 72 a step.
Against quantum adversaries the look-ups add up to 9 bits to the counted steps (proofs/counted-premises.md, Lemma 1).
"""
import re
from math import log2, prod, sqrt
from pathlib import Path

CALC = Path(__file__).resolve().parent.parent
row = next(l for l in (CALC / "margins/tables.out").read_text().splitlines() if l.startswith("| ML-DSA-65, MLWE |")).split("|")
CORE, QUANTUM, GATES = float(row[4]), float(row[5]), float(row[7])
verdict = lambda b: "pass" if b else "WRONG"
control = lambda b: "DID NOT FAIL" if b else "fails, as it must"
void = lambda price, keys: price + log2((1 / keys - 2.0 ** -133) / 1.07) * 512 / 511
total = lambda work, price, keys=23: keys + log2(1.07) + (work - price) * 511 / 512
show = lambda x: "2^%.1f" % x if x < 0 else "void"


def crossing(f, lo, hi):
    for _ in range(60):
        lo, hi = (lo, (lo + hi) / 2) if f((lo + hi) / 2) >= 1 else ((lo + hi) / 2, hi)
    return hi


# 1. The terms for the hash functions, with each advantage at 0. Calls are counted in units of 2^256.
def classical(n, moves):
    c = 2 * (2.0 ** (n - 256) + 2 * 2.0 ** (moves - 256)) + 2.0 ** (43 + moves + 1 - 256)
    return 5 * c + 7 * c * c


print("1. Hash terms at 2^71 moves: classical at 2^128 calls 2^%.1f, 1 at 2^%.1f calls, %d at the cap of 2^258" % (
    log2(classical(128, 71)), crossing(lambda n: classical(n, 71), 128, 258), round(classical(258, 71))))
print("the term 16 d n / 2^256 is 1 at d n = 2^%.0f: 2^%.0f calls in depth 2^32, 2^%.0f in full depth" % (
    crossing(lambda e: (4 * sqrt(2.0 ** (e - 256))) ** 2, 128, 258), 252 - 32, 252 / 2))


# 2. The named solvers. Each tag between honest parties goes to the end of the list tagged, and its check reads the list from the head.
def toy(phases, h, rounds, index=False):
    tagged, tests = [], 0
    for p in range(phases):
        for r in range(rounds):
            new = [(p, r, i, j) for i in range(h) for j in range(h) if i != j]
            tagged += new
            tests += sum(1 if index else tagged.index(x) + 1 for x in new)
    return tests, len(tagged)


meets = lambda index: all(t == n * (n + 1) // 2 for t, n in (toy(*s, index) for s in ((5, 3, 5), (9, 4, 5), (20, 5, 3))))
print("\n2. The named solvers as written. Work that voids the sum over 2^23 keys: 2^%.1f classical, 2^%.1f quantum; one key: 2^%.1f, 2^%.1f"
      % (void(CORE, 2 ** 23), void(QUANTUM, 2 ** 23), void(CORE, 1), void(QUANTUM, 1)))
print("toy, n tags take n (n + 1) / 2 tests: %s; control, the list under an index: %s" % (verdict(meets(False)), control(meets(True))))
print("honest signers of 17 | tags in 2^64 phases of one attempt, five rounds | tests | sum over 2^23 keys: classical, quantum | phases that void it at the quantum price")
for h in (9, 17):
    per = log2(5 * h * (h - 1))
    tests = 2 * (64 + per) - 1
    print("%d | 2^%.1f | 2^%.1f | %s, %s | 2^%.1f" % (h, 64 + per, tests, show(total(tests, CORE)), show(total(tests, QUANTUM)), (void(QUANTUM, 2 ** 23) + 1) / 2 - per))
print("A call of G reads the list disclosed whole. After 2^59 batches: entries | classical calls that void the sum over 2^23 keys, and one key")
for name, h, audits in (("packed, 9 honest", 9, 8), ("packed, 17 honest", 17, 8), ("plain, 17 honest", 17, 32)):
    n = 59 + log2(h * audits)
    print("%s | 2^%.1f | 2^%.1f, and 2^%.1f" % (name, n, void(CORE, 2 ** 23) - n, void(CORE, 1) - n))
print("With all moves spent on plain batches, four moves at a party disclose 32 seeds: moves | entries | the same calls")
for m in (52, 56):
    n = m + log2(32 / 4)
    print("2^%d | 2^%.1f | 2^%.1f, and 2^%.1f" % (m, n, void(CORE, 2 ** 23) - n, void(CORE, 1) - n))

# 3. The counted solvers: places 32 to 41 of ForgeryNumbers.lean at 2^30 bits a message and the example prices, two messages a move.
# The numbers and the caps on prices are read from the Lean files.
B = 2 ** 30


def counted(folder):
    text = (CALC.parent.parent / "lean" / folder / "Counted/ForgeryNumbers.lean").read_text()
    caps = re.search(r"y.σ ≤ 2 \^ (\d+) ∧ y.κ ≤ 2 \^ e / (\d+) ∧ y.γ ≤ 2 \^ (\d+) ∧ y.g ≤ 2 \^ e", text)
    sigma, share, gamma = 2 ** int(caps[1]), int(caps[2]), 2 ** int(caps[3])
    value = lambda s: prod(int(f.split("^")[0]) ** int((f + "^1").split("^")[1]) for f in s.replace(" ", "").split("*"))
    c = {int(j): value(row.split(",")[1]) for j, row in re.findall(r"\| (\d+) => \[([^\[\]]*)\]\n", text)}
    return lambda g: c[32] + c[33] * sigma + c[34] * (g // share) + c[35] * gamma + c[36] * g + c[40] * B + c[41] * g * (B // 1088 + 1)


message, helped = counted("MoulinMajority"), counted("MoulinHelped")
print("\n3. The counted lattice solvers: moves | steps at 2^13 and 2^18 a permutation | sum over 2^23 keys at core prices (2^18): classical, quantum | in gates (2^13): classical, 12 bits less | the two quantum figures with 9 bits for look-ups")
for m in (56, 71, 80, 84, 89):
    a, b = (m + 1 + log2(message(2 ** e)) for e in (13, 18))
    print("2^%d | 2^%.1f, 2^%.1f | %s, %s | %s, %s | %s, %s" % (m, a, b, show(total(b, CORE)), show(total(b, QUANTUM)), show(total(a + log2(72), GATES)), show(total(a + log2(72), GATES - 12)),
                                                           show(total(b + 9, QUANTUM)), show(total(a + 9 + log2(72), GATES - 12))))
print("moves that void the sum at the quantum core price: 2^%.1f, and 2^%.1f with look-ups; calls that the count allows in ML-KEM's game at 2^71 moves: 2^%.1f"
      % (void(QUANTUM, 2 ** 23) - 1 - log2(message(2 ** 18)), void(QUANTUM, 2 ** 23) - 10 - log2(message(2 ** 18)), 72 + log2(2565)))
print("helped Moulin (lean/MoulinHelped/Counted/ForgeryNumbers.lean): steps at 2^71 moves 2^%.1f, 2^%.1f; moves that void the sum 2^%.1f"
      % (72 + log2(helped(2 ** 13)), 72 + log2(helped(2 ** 18)), void(QUANTUM, 2 ** 23) - 1 - log2(helped(2 ** 18))))

# 4. The relay at 2^71 moves: 2^64 starts, and a session for each of 17 signers in each of 2^64 phases.
sessions = log2(2 ** 64 + 17 * 2 ** 64)
indexed = log2(2 ** 71 * (4 * B + 128 * 1024) + 2 ** 64 * 255 * 2 * (2 ** 22 + 1024))
print("\n4. The relay at 2^71 moves: its list of sessions read from the head 2^%.1f; on an indexed table, with four passes over each message and the audit draws, 2^%.1f, "
      "under the counted steps: %s" % (71 + sessions - 1, indexed, verdict(indexed < 72 + log2(message(2 ** 13)) - 10)))
print("with the relay as written, the sum at the quantum core price is %s at 2^71 moves and void from 2^%.1f" % (show(total(71 + sessions - 1, QUANTUM)), void(QUANTUM, 2 ** 23) - sessions + 1))


# 5. The coordinator's stop in the full library, with no oracle call: M messages and a cap of n batches.
def stop(m, n):
    k = 33 * 2 ** 35 * (n + 1) ** 2
    looks = (2 ** 41 + 2 ** 6 + k) * (128 * (m + 2) + 2) + 2 * k * (m + 2)
    return log2(looks) - 254


print("\n5. The search term of the stop at 2^73 messages, by the cap on batches: " + ", ".join("2^%d: 2^%.1f" % (e, stop(2 ** 73, 2 ** e)) for e in (20, 26, 40, 64, 67)))
