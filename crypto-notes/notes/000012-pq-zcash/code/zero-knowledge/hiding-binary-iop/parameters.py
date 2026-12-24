#!/usr/bin/env python3
"""Verifier calls, proof bytes, round errors, security levels and randomness of the hiding binary-field proof."""

from fractions import Fraction
from math import ceil, comb, log2, sqrt

LOG_Q = 192


def up(a, b):
    return -(-a // b)


class Shape:
    """Levels are (k, d, g, t). There is one ordinary lane and one dot-product lane."""

    def __init__(self, name, nb, levels, n_fin=None, rows=49, hiding=True):
        self.name, self.nb, self.levels, self.rows, self.hiding = name, nb, levels, rows, hiding
        self.m = [nb + 8 - sum(lv[0] for lv in levels[: l + 1]) for l in range(len(levels))]
        self.n_fin = n_fin or 1 << self.m[-1]

    def leaf_words(self, l):
        if l:
            return 3 << self.levels[l][0]
        return self.rows + (3 + 8 if self.hiding else 0)

    def messages(self):
        """Words that the prover sends before each challenge, apart from the final vector."""
        z = self.hiding
        out = [4 + z * (self.rows + 3 + 8 - 1), 189] + [6] * (self.nb + 8)  # steps 0 to 2
        out += [6] * z + [18] + [6] * 14 + [3] * z + [192]  # steps 3 to 7
        out += [6] * (self.levels[0][0] + z)  # steps 8 and 9
        for k, _, _, _ in self.levels[1:]:  # step 10
            out += [4, 4] + [6] * k
        return out + [6] * self.m[-1]  # step 11

    def costs(self):
        """Calls by part, largest proof in bytes, and bytes that the prover hashes in leaves."""
        calls, size, encoded, squeezes = [], 0, 0, 1
        for l, (_, d, g, t) in enumerate(self.levels):
            w = self.leaf_words(l)
            calls.append(t * (up(w - 4, 8) + 2 * (d // 3) + d % 3) + up(t - 1, 2))
            size += t * (8 * w + 32 * (4 * (d // 3) + d % 3))
            encoded += (t << d) * 8 * w
            squeezes += up(up(g + t * d, 64) + 3, 4) - 1
        final = 3 * self.n_fin + 1
        calls += [up(final, 8), 1 + squeezes + sum(up(w, 8) for w in self.messages())]
        return calls, size + 8 * (final + sum(self.messages())), encoded

    def mean_bytes(self):
        """A pair of three-child calls meets the unused slot, which is not sent, with probability 1/4."""
        return self.costs()[1] - 8 * sum(t * (d // 3) for _, d, _, t in self.levels)

    def prover_calls(self):
        """Calls of one attempt, for its leaves, nodes and grinding."""
        calls = 0
        for l, (_, d, g, t) in enumerate(self.levels):
            nodes = sum(4 * t << d - 3 * j for j in range(1, d // 3 + 1)) + t * (2 ** (d % 3) - 1)
            calls += (t << d) * up(self.leaf_words(l) - 4, 8) + nodes + 2**g
        return calls

    def round_bits(self, M):
        """Theorem 1 with the numerators of Section 3.5, in bits; also each (A, L)."""
        code = []
        for l, (_, d, _, t) in enumerate(self.levels):
            n, D = t << d, (self.n_fin << self.m[l] - self.m[-1]) - 1
            A = ceil(sqrt(n * D) * (1 + 1 / (2 * M)))
            code.append((n, A, n * (A - D) // (A * A - n * D), 8 / 3 * n * n * (M + 0.5) ** 3 / D))
        L0 = code[0][2]
        bits = lambda count: LOG_Q - log2(count)
        out = {
            "rho": bits(3 * 2 ** (self.nb + 2) * L0),
            "z": bits(126 * L0),
            "sumcheck": bits(2 * L0),
            "alpha": bits(8 * L0),
            "sigma": bits(2**31 * L0),
        }
        for l, ((n, A, L, B), (_, _, g, t)) in enumerate(zip(code, self.levels)):
            L_next = code[l + 1][2] if l + 1 < len(code) else 1
            out[f"fold{l}"] = bits(B + 2 * L)
            if l:
                out[f"zeta{l}"] = bits(comb(L, 2) << self.m[l - 1])
            out[f"query{l}"] = g - log2(((A - 1) / n) ** t + (t + 1) * L_next / 2**LOG_Q)
        return out, [c[1:3] for c in code]


MAIN = Shape("main", 11, [(6, 12, 18, 48), (4, 12, 19, 28)])
SMALL = Shape("831 calls", 10, [(6, 13, 18, 35), (4, 12, 18, 25)], 224)

print("Calls by this model, and as counted in code/short-proofs/blake3-leaf-proof/counts.out")
for shape, counted in [
    (SMALL, 1143),
    (Shape("1,471 calls", 11, [(6, 12, 21, 44), (4, 12, 18, 27)], 384), 1340),
    (MAIN, 1466),
    (Shape("148 bits", 11, [(6, 12, 18, 55), (4, 12, 16, 33)]), 1646),
    (Shape("4,031 calls", 12, [(6, 13, 19, 48), (4, 13, 19, 28), (3, 12, 13, 24)]), 1679),
]:
    print(f"  {shape.name}: {sum(shape.costs()[0])}, {counted}")

print("Shapes (calls are by level, then final vector, then the rest of the transcript)")
for shape in [
    SMALL,
    MAIN,
    Shape("lower rate", 11, [(6, 14, 17, 36), (4, 15, 19, 21)]),
    Shape("plain, nb = 14", 14, [(6, 12, 20, 88), (4, 12, 19, 41), (4, 10, 16, 32)], rows=52, hiding=False),
]:
    calls, size, encoded = shape.costs()
    rate = (shape.levels[0][3] << shape.levels[0][1]) / (shape.n_fin << shape.m[0] - shape.m[-1])
    print(
        f"  {shape.name}: rate 1/{rate:g}, calls {calls} = {sum(calls)}, at most {size} bytes,"
        f" leaves {encoded / 1e6:.0f} MB, {min(shape.round_bits(1024)[0].values()):.2f} bits"
    )

print("Mean bytes of the timed shapes")
for shape in [
    Shape("703", 10, [(6, 11, 18, 45), (4, 12, 15, 25)], 192),
    SMALL,
    Shape("831, slower", 10, [(6, 14, 18, 31), (4, 15, 20, 19)], 224),
    Shape("959", 10, [(6, 11, 18, 48), (4, 12, 20, 25)]),
    Shape("959, faster", 10, [(6, 10, 19, 57), (4, 10, 16, 32)]),
    Shape("1,471", 11, [(6, 12, 21, 44), (4, 12, 18, 27)], 384),
    MAIN,
    Shape("1,983, lower rate", 11, [(6, 13, 22, 40), (4, 13, 20, 25)]),
    Shape("1,983, slower", 11, [(6, 15, 21, 31), (4, 12, 19, 28)]),
    Shape("1,983, 148 bits", 11, [(6, 12, 18, 55), (4, 12, 16, 33)]),
    Shape("4,031", 12, [(6, 13, 19, 48), (4, 13, 19, 28), (3, 12, 13, 24)]),
]:
    print(f"  {shape.name}: {shape.levels}, calls {sum(shape.costs()[0])}, mean {shape.mean_bytes()} bytes")
print(f"Least calls to hash the main shape's largest proof: {ceil(MAIN.costs()[1] / 64 - 1 / 2)}")

hiding, plain = MAIN.costs(), Shape("main, plain", MAIN.nb, MAIN.levels, hiding=False).costs()
print(f"Hiding adds {hiding[1] - plain[1]} bytes and {sum(hiding[0]) - sum(plain[0])} calls to the main shape")
first = MAIN.messages()[0]
print(f"The matrix a: {first - 4} words, {8 * (first - 4)} bytes, {up(first, 8) - up(4, 8)} calls")

errors, lists = MAIN.round_bits(4096)
print("Main shape at M = 4096: (A, L) =", lists)
print(" ", ", ".join(f"{name} {b:.1f}" for name, b in errors.items()))
print(
    f"  bits per query at level 0 {-log2((lists[0][0] - 1) / (48 << 12)):.2f}; sigma with one challenge {errors['sigma'] - 32:.1f}"
)

print("Theorem 4")
for shape in (MAIN, SMALL):
    n0 = shape.levels[0][3] << shape.levels[0][1]
    adv = lambda sg, log_n: (1 + log_n + log2(n0) + 256 - 64 * sg) / 2
    print(
        f"  {shape.name}: log2 advantage {adv(8, 0):.1f}, with sg = 7 {adv(7, 0):.1f}, at N = 2^40 {adv(8, 40):.1f};"
        f" random bytes: salts {64 * n0}, G {24 << shape.m[0]}, zone {8 * 256 * shape.rows}"
    )

fixed_matrix = lambda log_n: (1 + 40 + log_n + log2(48 << 12) - 256) / 2
print(f"Variant (a), main shape: log2 advantage {fixed_matrix(0):.1f}, at N = 2^40 {fixed_matrix(40):.1f}")
print("Variant (d): random bytes at the main shape", 32 * (48 << 12) + (24 << MAIN.m[0]) + 8 * 256 * MAIN.rows)
print("Variant (e), main shape")
n0, fixed = 48 << 12, (24 << MAIN.m[0]) + 8 * 256 * MAIN.rows
a = 8 * (MAIN.leaf_words(0) - 1)
total = 64 * n0 + fixed + a
r = MAIN.costs()[1] + 32
print(f"  whole proof: fresh {r} bytes, pair (T', b) {2 * total + r} bytes")
string = lambda ell: 8 * up(ell + 256 + ceil(2 * log2(n0)), 64)  # bytes of r, in whole words
r1, r2 = string(512 + 8 * 256), string(512 + 16 * 256)
pair1, pair2 = 2 * 64 * 64 + r1, 2 * 64 * r1 + r2
print(
    f"  subtrees: r {r1} and {r2} bytes, pairs {pair1} and {pair2} bytes, G and zone {fixed},"
    f" in all {fixed + a + pair1 + pair2 + 48 * r2} bytes"
)
print(
    f"  products in K, computed directly: subtrees {n0 // 64 * 512 * (r1 // 8) + 48 * (64 * r1 // 8) * (r2 // 8):.2e},"
    f" coset coding {n0 * (MAIN.rows + 3) * 8:.2e}, whole proof {total // 8 * (r // 8):.2e}"
)


def reach(bound):
    """log2 Q at which an increasing bound reaches 1."""
    lo, hi = 0.0, 300.0
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if bound(2**mid) < 1 else (lo, mid)
    return lo


print("Theorem 2: log2 Q at which the bound reaches 1")
for name, eps, n in (("P1", 128, 256), ("P2", 256, 384)):
    print(
        f"  {name}: classical {reach(lambda Q: Q / 2**eps + Q * Q / 2 ** (n + 1)):.2f},"
        f" quantum {reach(lambda Q: 10 * Q * Q * (2.0**-eps + Q / 2**n)):.2f},"
        f" its collision term alone {reach(lambda Q: 10 * Q**3 / 2**n):.1f}"
    )
print(f"  round error for 2^64 quantum queries at P1: {128 + log2(10):.1f} bits")
longer = Shape("longer", 11, [(6, 12, 18, 50), (4, 12, 19, 29)])
print(
    f"  levels {longer.levels}: calls {sum(longer.costs()[0])}, {sum(longer.costs()[0]) - sum(MAIN.costs()[0])} more"
    f" than the main shape, {min(longer.round_bits(1024)[0].values()):.2f} bits at M = 1024"
)
honest = MAIN.prover_calls() << 40
print(
    f"  2^40 honest attempts of {MAIN.prover_calls()} calls, counted in Q:"
    f" classical {reach(lambda Q: (Q + honest) / 2**128 + (Q + honest) ** 2 / 2**257):.2f},"
    f" quantum bound with no other query {10 * honest**2 * (2.0**-128 + honest / 2**256):.2f}"
)
print("Theorem 7: log2 Q at which N times the classical bound reaches 1")
for name, N in (
    ("1,024 payments under two wraps, height 5", 1024 + 64 + 8 + 1 + 2),
    ("eight children at heights 2 to 5", 16 * 8**4 * (1 + 1 / 14)),
):
    print(f"  {name}: N = {N:.0f}, {reach(lambda Q: N * Q / 2**128 + N * Q * Q / 2**257):.1f}")
print(f"  N = 2^20, collision term alone: {reach(lambda Q: 2**20 * Q * Q / 2**257):.1f}")


def span_failure(log_q, variables):
    """The recurrence of Lemma 7: f[v] bounds the failure to span from dimension v."""
    f = [Fraction(v < log_q) for v in range(log_q + 1)]
    for _ in range(variables):
        g = [Fraction(0)] * (log_q + 1)
        for v in range(1, log_q):
            top = min(2 * v, log_q)
            s = f[top] + f[v] / 2**log_q
            for w in range(v, top):
                s += f[w] * min(
                    Fraction(1),
                    Fraction(4**v, 2**log_q * (2 ** (2 * v - w) - 1)),
                    Fraction(4 ** (log_q - v), 2**log_q * (2 ** (log_q - w) - 1)),
                )
            s = min(Fraction(1), s)
            g[v] = Fraction(up(s.numerator << 700, s.denominator), 1 << 700)  # rounded up
        f = g
    return log2(f[1].numerator) - log2(f[1].denominator)


print("Lemma 7: log2 of the failure to span F over GF(2), for 10 variables")
for log_q in (192, 256, 320):
    print(f"  q = 2^{log_q}: {span_failure(log_q, 10):.1f}")
