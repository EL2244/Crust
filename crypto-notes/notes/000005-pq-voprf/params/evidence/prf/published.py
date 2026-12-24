"""Published costs of key recovery for the PRF x -> (k + x)^g over F_p, where p - 1 = l g, given Q classical queries.

Run: python3 published.py

Figures are log2 of symbol evaluations or of iterations of a quantum search. Memory, constants and the factors that
the sources hide in O or O~ are free. A cost is the larger of the time to fill the table and the time to search.
Costs are rounded down.

[BBUV20] Beullens, Beyne, Udovenko, Vitto, ePrint 2019/1357 (their r is l, their M is Q)
[Gold]   Yang, Benhamouda, Halevi, Krawczyk, Rabin, ePrint 2024/1955
[CNS17]  Chailloux, Naya-Plasencia, Schrottenloher, ePrint 2017/847
[FS21]   Frixons, Schrottenloher, ePrint 2021/149
"""
import json
import os
from math import ceil, floor, log2, prod, sqrt

from sympy import factorint, isprime

FIELDS = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "field.json")))
ALPHA = 2 * log2(3)


def down(*xs, digits=1):
    return tuple(floor(x * 10 ** digits) / 10 ** digits for x in xs)


def grover_table(n, t):
    """One of 2^t targets among 2^n values, the targets in quantum-accessible memory ([CNS17] Algorithm 2)."""
    return max(t, (n - t) / 2)


def cns17(n, t):
    """The same with O(n) qubits and classical memory 2^(t/3) ([CNS17] Theorem 3 and Table 2)."""
    t = min(t, 3 * n / 7)
    return max(t, n / 2 - t / 6)


def fs21(P, Q):
    """[FS21] Theorem 4: Q successive outputs, a search over all of F_p."""
    return max(Q + sqrt(ALPHA * Q), (P - Q) / 2 + 1.5 * sqrt(ALPHA * Q))


def field(name):
    f = FIELDS[name]
    p, l, g, factors = int(f["p"]), int(f["l"]), int(f["g"]), [int(x) for x in f["l_factors"]]
    small = {r: e for r, e in factorint(g, limit=2 ** 20).items() if r < 2 ** 20}
    n = prod(r ** e for r, e in small.items())
    assert isprime(p) and l * g + 1 == p and prod(factors) == l and all(map(isprime, factors)) and isprime(g // n)
    print("p of %d bits: log2 p %.3f, l %.3f, g %.3f; l has %d prime factors; g = %d C, %d = %s, C prime, log2 C %.2f" % (
        p.bit_length(), log2(p), log2(l), log2(g), len(factors), n, n,
        " ".join("%d^%d" % x for x in sorted(small.items())), log2(g // n)))
    return log2(p), log2(l), log2(g)


for name in sorted(FIELDS):
    P, L, G = field(name)
    m = ceil(P / L)
    print("  one query, search of the coset, g ([BBUV20] 7.3): %.1f; by Grover's search %.1f" % down(G, G / 2))
    for Q in (40, 64):
        print("  Q = 2^%d" % Q)
        print("    table on the coset, p m^2 / (Q l) with m = %d ([BBUV20] 7.3): %.1f" % (m, *down(max(Q, P - L - Q + 2 * log2(m)))))
        print("    the same with m = log p / log l = %.2f ([BBUV20] Table 1): %.1f" % (P / L, *down(max(Q, P - L - Q + 2 * log2(P / L)))))
        print("    the same without m^2, g / Q ([Gold] 4.1): %.1f" % down(max(Q, G - Q)))
        print("    table of sequences, p m^2 / Q^2 ([BBUV20] 7.2): %.1f; without m^2: %.1f" % down(max(2 * Q, P - 2 * Q + 2 * log2(m)), max(2 * Q, P - 2 * Q)))
        print("    Q targets among g, with QRAM: %.1f; without, [CNS17] Theorem 3: %.1f" % down(grover_table(G, Q), cns17(G, Q)))
        print("    [FS21], over all of F_p, with QRAM (3.1): %.1f; without (3.3): %.1f; Theorem 4: %.1f, capped by Grover's search of the coset: %.1f" % down(
            grover_table(P, 2 * Q), cns17(P, 2 * Q), fs21(P, Q), min(G / 2, fs21(P, Q))))
    print("  best Q, table on the coset: classical %.1f (%.1f with m^2 as in Table 1, %.1f at m rounded up), with QRAM %.1f, without %.1f" % down(
        G / 2, G / 2 + log2(P / L), G / 2 + log2(m), grover_table(G, G / 3), cns17(G, G)))
    print("  guess of a symbol: %.2f; by Grover's search %.2f" % down(L, L / 2, digits=2))

print("control, [CNS17] 7.2 at n = 256, t = 56 (printed: 100 queries, time 119.6 with a factor 2): %.1f, %.2f" % (grover_table(256, 56), cns17(256, 56) + 1))
print("control, [FS21] Table 1, exponents of p at Q = p^(1/6) and p^(3/14) (printed: 1/3, 3/7): %.4f, %.4f" % (grover_table(1, 2 / 6), cns17(1, 6 / 14)))
