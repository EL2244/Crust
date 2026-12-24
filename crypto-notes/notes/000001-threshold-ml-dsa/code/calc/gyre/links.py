"""Terms of the bounds in proofs/gyre-links.md, as base-2 logarithms, rounded up.

Run: python3 links.py
"""
from math import ceil, comb, log2

Q_MOD = 8380417
K = 16 * log2(Q_MOD)
ROWS, CLAIMS = 2 ** 20, 16 ** 6


def add(*terms):
    top = max(terms)
    return top + log2(sum(2.0 ** (t - top) for t in terms))


for t, n, f in [(3, 4, 1), (7, 10, 3), (17, 25, 8), (67, 100, 33), (86, 128, 42), (127, 128, 63)]:
    m = min(n, t + f)
    luck = log2(comb(m, f + 2) * ROWS + CLAIMS) - K
    late = log2(max(comb(m, f + 2) * ROWS, comb(m, f + 1) * CLAIMS)) - K
    names, entries = 2 * m * m + 2, 2 * f * (f + 2) + 32
    print(f"{t} of {n}: luck 2^{ceil(luck)}, share with late openings 2^{ceil(late)}, pairs 2^{ceil(10 * log2(n * (n - 1))) / 10:.1f}, "
          f"failure 2^{ceil(log2(n * (n - 1)) - 174.8)}")
    for w in (64, 96, 128):  # classical queries
        total = add(log2(f + 1) + w + luck, w - 256, log2(names + 1) + 2 * w - 512)
        print(f"  classical, 2^{w} queries: 2^{ceil(total + 1e-9)}")
    w, a = 128, 80  # the bound of lean/Gyre/Keyed/Statement/Reader.lean
    q1, a1 = log2(n + 1) + add(w, log2(3) + a), log2(n + 3) + a
    typed = add(add(2 + q1, 1 + log2(n) + a1) - 256, 3 + 2 * log2(n) + 2 * add(q1, a1) - 512, 4 * log2(n + 2) + 2 * w - 512,
                add(q1, 1 + log2(n) + a1) + luck)
    print(f"  Lean, typed party, 2^{w} queries and 2^{a} moves: 2^{ceil(typed)}; factor on guesses 2^{ceil(2 + log2(n + 1))}")
    for q, d in ((64, 64), (96, 64), (96, 96), (128, 40)):  # queries in superposition, depth; 2^80 honest calls
        hon = 80
        hide = 2 + q + d - 256
        rho = (add(q, hon) - 512) / 2
        a = add(1 + (q + d) / 2 + add(late / 2, log2((2 + entries) * names + 2) / 2 + rho), hon + log2(names + 1) / 2 + rho)
        chain = 2 * add(a, add(hon + late, 1 + a + (hon + late) / 2) / 2)
        print(f"  quantum, 2^{q} queries at depth 2^{d}: hiding 2^{ceil(hide)} (twice), hash game 2^{ceil(chain)}")
