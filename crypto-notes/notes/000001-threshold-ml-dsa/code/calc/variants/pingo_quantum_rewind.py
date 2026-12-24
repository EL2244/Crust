"""The terms in queries of case (c) of Theorem 1 in proofs/pingo-quantum-database.md, for the end of section 5.

Run: python3 pingo_quantum_rewind.py
Case (c) takes ST by rewinding. Its terms in queries are (4/3) sum 3^-l xi_l over the games l < L, with xi_l, Q_l and D_l as in
proofs/rime-wider-quantum.md (Lemma 2, section 4 and Theorem 3). All queries lie in the window, which is the worst case.
The counts are those of Table 2 of proofs/pingo-quantum.md: 17 of 25, Q = 2^128, n = 2^104, and leading terms 261 u with u = D Q / 2^256.
L is the least number of games with 9^-L eight bits under the search among challenges, the rule of security/rime-wider-quantum.py.
The remainder 9^-L is no term in queries, and a second table takes it eight bits under the leading terms.
No advantage is priced.
"""
import re
from math import ceil, log2, pi, sqrt
from pathlib import Path

CALC = Path(__file__).resolve().parent.parent
F, CHALLENGES = 8, 225.35


def terms(q, d, n, games, digest=512):
    """log2 of the square of the weighted sum, for digests of this many bits."""
    delta, total = 2.0**-digest, 0.0
    for l in range(games):
        ql, dl = 3.0**(l + 1) * q, 3.0**(l + 1) * d
        s = ql + n
        xi = 16 * s * sqrt(F * delta) + 2 * (pi * sqrt(2 * dl * ql) + 2 * sqrt(2) * n) * sqrt((s + F) * delta) + 4 * F * sqrt(delta)
        total += 4 / 3 * xi / 3.0**l
    return 2 * log2(total)


games = lambda ld: max(1, ceil((-(2 + ld + 128 - CHALLENGES) / 2 + 4) / log2(3)))
leading = lambda ld: log2(261) + ld + 128 - 256
word = lambda ok: "pass" if ok else "fails"
Q, N = 2.0**128, 2.0**104

stored = re.findall(r"D = 2\^(\d+): L = (\d+), terms (-\d+)", (CALC / "security/rime-wider-quantum.out").read_text())
same = all(games(int(d)) == int(l) and round(terms(Q, 2.0**int(d) + 2.0**54, 2.0**90, int(l))) == int(t) for d, l, t in stored)
print(f"check: at n = 2^90, with 2^54 layers of kept calls, the {len(stored)} rows of part 4 of security/rime-wider-quantum.out: {word(same and len(stored) == 3)}")

stored = re.findall(r"2\^(\d+) \| -\d+; -\d+ \| -\d+ \| -\d+ \| (-\d+) \|", (CALC / "variants/pingo_quantum_cut.out").read_text())
binding = lambda ld, n: terms(Q / 3, 2.0**ld / 3, n, 1) - 2 * log2(8 / 3)  # the first game at Q queries in D layers, less its weight and the factor 2
print(f"check: at n = 2^104, the {len(stored)} terms for binding in part 4 of variants/pingo_quantum_cut.out: {word(len(stored) == 3 and all(round(binding(int(d), N)) == int(t) for d, t in stored))}")
print(f"control, the same at n = 2^90: {word(all(round(binding(int(d), 2.0**90)) == int(t) for d, t in stored))}")

print("The classical queries of the window count in Q and D. Squares in log2.")
print("D | L | terms in queries | leading terms | bits under them | 70 or more | most games that keep 70 | 9^-L | last term | search among challenges, 4 D Q / 2^225.35")
for ld in (32, 40, 64, 96):
    L = games(ld)
    t = terms(Q, 2.0**ld, N, L)
    most = max(k for k in range(1, 80) if terms(Q, 2.0**ld, N, k) <= leading(ld) - 70)
    print(f"2^{ld} | {L} | {t:.1f} | {leading(ld):.1f} | {leading(ld) - t:.1f} | {word(t <= leading(ld) - 70)} | {most} | {-2 * L * log2(3):.1f}"
          f" | {2 * log2((1.4 * L + 1.5) * 2.0**-109):.1f} | {2 + ld + 128 - CHALLENGES:.1f}")
least = next(x / 10 for x in range(0, 330) if terms(Q, 2.0**(x / 10), N, games(x / 10)) <= leading(x / 10) - 70)
print(f"the gap reaches 70 bits from D = 2^{least} on")

print("D | L with 9^-L eight bits under the leading terms | terms in queries | bits under the leading terms | 70 or more")
for ld in (32, 40, 64, 96):
    L = ceil((8 - leading(ld)) / (2 * log2(3)))
    t = terms(Q, 2.0**ld, N, L)
    print(f"2^{ld} | {L} | {t:.1f} | {leading(ld) - t:.1f} | {word(t <= leading(ld) - 70)}")

print("Controls, at D = 2^32")
t = terms(Q, 2.0**32 + 2.0**54, N, games(32))
print(f"control, 2^54 layers of kept calls beside D: terms {t:.1f}, {leading(32) - t:.1f} bits under the leading ones, 70 or more: {word(t <= leading(32) - 70)}")
t = terms(Q, 2.0**32, N, games(32), 384)
print(f"control, digests of 48 bytes: terms {t:.1f}, 70 or more: {word(t <= leading(32) - 70)}")
