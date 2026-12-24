"""The round errors of the value proof, by Theorem D1 of cross-prover-batching.md, for the layouts in values.out; bits, rounded down, before grinding."""
from math import comb, floor, log2

m, k, f, columns, equations = 256, 512, 128, 2 ** 16, 446
# Equation e, with digits d_0, d_1, d_2 in base 8, has the monomial v_0^(1 + d_0) v_1^d_1 v_2^d_2, and its bit j has v_4^j.
glue = max(1 + e % 8 + e // 8 % 8 + e // 64 for e in range(equations)) + 511

for rounds, lanes, quotient, rows, r in ((12, 240, 269, 563, 93), (24, 480, 509, 1059, 95)):
    a = max(k + 3 * r, k + 2 * f + r)
    first = (r + 1) * (64 - log2(rows)) - log2(comb(columns, k + 2 * r + 1)) + log2(comb(a - r - 1, k + r))
    second = f - log2(max(16 * r + lanes + 33, lanes + quotient + m + 2 * r + 2, glue))
    third = f - log2(64 * r + 2 * m + 2 * r + 2)
    last = [sum(17 - node.bit_length() for node in range(t, 2 * t)) - t * log2((a - 1) / t) for t in (14, 16, 17, 18)]
    print(f"{rounds} rounds: m_1 = {lanes}, m_Q = {quotient}, w_0 = {rows}, r = {r}, glue degree {glue}, a* = {a}, d = {k + 2 * r};",
          "errors", *(floor(10 * e) / 10 for e in (first, second, third)), "| last, t = 14, 16, 17, 18:", *(floor(10 * e) / 10 for e in last))
