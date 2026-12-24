# log2 costs of key recovery, in evaluations of chi or Grover iterations, rounded down; memory and polylogs are free. P, L: log2 of p and l.
import json, sys
from math import floor, inf, log2
from pathlib import Path
sys.path.append(str(Path(__file__).resolve().parents[2]))
import recorded  # figures of other papers
field = json.loads((Path(__file__).resolve().parents[2] / "suites.json").read_text())["field"]; C = int(field["g"])
for r in range(2, 2 ** 20):
    while C % r == 0: C //= r
N = int(field["g"]) // C; low = [e for e in range(1, int(N ** .5) + 1) if N % e == 0]; divisors = {*low, *(N // e for e in low)}
P, L, d, sigma = log2(int(field["p"])), log2(int(field["l"])), len(divisors), sum(divisors); n, dn, G = log2(N), log2(2 * d), P - L  # g = N C; d, sigma: number and sum of the divisors of N
down = lambda *xs: tuple(floor(10 * x) / 10 for x in xs)
# Involutions: Q^4 / (16 l) targets in all, at most Q / (2 l) for each step of the table, two for each stored entry. There is no target below Q^4 = 16 l.
# gain: log2 of a factor on the number of triples.
involutions = lambda Q, P=P, L=L, gain=0: min(P - L, max(P + 4 - 4 * Q - gain, (P + 1 - Q) / 2, (P - L - 1) / 2))
for Q in (40, 64):
    assert n <= Q and Q - n + 1 <= 3 * (G - n) / 7  # a row takes N queries; range of CNS17 Theorem 3
    print('Q', Q, '| classical g/Q %.1f, with divisors %.1f, min(g, p/Q^2) %.1f, involutions %.1f' % down(G - Q, G - Q - dn, min(G, P - 2 * Q), involutions(Q)),
          '| QRAM %.1f, with divisors %.1f' % down((G - Q) / 2, (G - Q - dn) / 2),
          '| no QRAM: CNS17 %%.1f, on k^%d %%.1f' % N % down(G / 2 - Q / 6, (G - n) / 2 - (Q - n + 1) / 6))
# The table with divisors holds Q sigma / N single symbols, so its g / (2 d Q) guesses meet g sigma / (2 d N l) false matches at every Q (mean, uniform symbols).
# No figure above or below pays for them. divisor_toy.py tests a match with 2 N evaluations; a quantum search runs this test in an outer loop around the search for a match (as in FS21 3.2; table below l). A second symbol to confirm a key is free, as a polylog.
F, Fn, test = G - dn + log2(sigma) - n - L, G - n - 1 - L, n + 1
print('false matches, table of the toy: %.1f, with their tests %.1f, nested %.1f; nested on k^N %.1f' % down(F, F + test, F / 2 + test, Fn / 2 + test))
print('unbounded Q: classical %.1f -> %.1f (false matches free), quantum %.1f -> %.1f (table of %.1f symbols)' % down(G / 2, (G - dn) / 2, G / 3, (G - dn) / 3, (G - dn) / 3 + log2(sigma) - n))
print('preprocessing shared by all keys, Q = 2^64: %.1f; one of 2^32 keys with 2^64 queries each: %.1f' % down(G - 64 - dn, G - 96 - dn))
# Range of the involutions against the divisors, with false matches free. W steps leave W Q / (4 l) entries. The g / (2 l) false matches are tested for T and for 1 / T.
grid = [q / 100 for q in range(100 * 23, 100 * 221)]
span = lambda gain: (min(q for q in grid if gain(q) > 0), max(q for q in grid if gain(q) > 0), max(grid, key=gain))
lo, hi, top = span(lambda q: max(q, G - q - dn) - involutions(q))
print('involutions: first target at Q %.1f, targets at Q 64: %.1f; below the divisors for Q from %.0f to %.0f; largest gain at Q %.1f: %.1f against %.1f, entries %.1f; unbounded Q %.1f; tests of false matches %.1f' % (
    (L + 4) / 4, 4 * 64 - 4 - L, lo, hi, top, *down(involutions(top), G - top - dn, involutions(top) + top - 2 - L, involutions(G), G - L)))
# A step is counted as one evaluation. At 3 multiplications against 530, or a few additions of logarithms (2^-14), the figure for unbounded Q falls; the tests of false matches stay.
cheap = lambda b: min(max(q, (P + 1 - q - b) / 2, (G - 1 - b) / 2) for q in grid)
print('involutions, unbounded Q, false matches free, a step at 2^-7.5 or 2^-14 evaluations: %.1f, %.1f' % down(cheap(7.5), cheap(14)))
# Most that the factors of g can add: 2 (queries on a subgroup), the sum of e^-4 over e | N (keys k^e), and d (products over cosets, if every triple extended to one).
more = log2(sum(e ** -4 for e in range(1, 1000) if N % e == 0))
print('involutions with the factors of g, at most: keys k^e %.2f, cosets %.1f; Q 64: %.1f, unbounded Q %.1f' % (2 ** more, log2(d), *down(involutions(64) - 1 - more - log2(d), (G - dn) / 2)))
# With QRAM and lists of m = Q / 2 symbols, m^2 < 2 l: an entry costs sqrt(2 l / m^2) m^(2/3) (Grover's search over lists, element distinctness in each), r entries leave sqrt(g / (2 r)).
quantum = lambda q, gain=0: max((P + 4 - 4 * q - gain) / 2, (G - 1 + (L + 1) / 2 - (q - 1) / 3) / 3)
lo, hi, top = span(lambda q: (G - q - dn) / 2 - quantum(q) if 2 * (q - 1) < L + 1 else -1)
print('involutions with QRAM: below the divisors for Q from %.0f to %.0f; largest gain %.1f at Q %.1f' % (lo, hi, (G - top - dn) / 2 - quantum(top), top))
# The least cost at up to 2^Q points, false matches free and a step counted as an evaluation, for writeup/facts.py. Fewer than N points are charged as N. The involutions have their gains from subgroups and keys k^e
# at every Q. From Q^2 = l on, their cost with QRAM has no formula, and the figure for unbounded Q takes its place.
least = lambda Q: min(max(G - max(Q, n) - dn, (G - dn) / 2), involutions(Q, gain=1 + more))
least_qram = lambda Q: min((G - max(Q, n) - dn) / 2, quantum(Q, 1 + more)) if 2 * Q < L else (G - dn) / 3
lo, hi, top = span(lambda q: (G - max(q, n) - dn) / 2 - least_qram(q) if 2 * q < L else -1)
print('least cost at Q 0, 64, 80, 96, unbounded: classical %.1f, %.1f, %.1f, %.1f, %.1f; QRAM %.1f, %.1f, %.1f, %.1f, %.1f' % down(*(f(Q) for f in (least, least_qram) for Q in (0, 64, 80, 96, inf))))
print('least cost with QRAM: by involutions for Q from %.0f to %.0f; largest gain %.1f at Q %.1f' % (lo, hi, (G - top - dn) / 2 - least_qram(top), top))
Pg, Lg = recorded.number('gold.p'), recorded.number('gold.lam')  # Gold has l = 2^lambda
print('involutions at P %d, L %d, Q 64: g/Q %.1f, involutions %.1f, entries %.1f; tests of false matches %.1f' % (Pg, Lg, *down(Pg - Lg - 64, involutions(64, Pg, Lg), involutions(64, Pg, Lg) + 64 - 2 - Lg, Pg - 2 * Lg)))
print('guessing a symbol: %.1f, Grover %.1f' % down(L, L / 2))
