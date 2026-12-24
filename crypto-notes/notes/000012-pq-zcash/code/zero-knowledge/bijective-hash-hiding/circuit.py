"""Build the masked table of Lemma (circuit) for a two-branch relation, and test it.

The first branch says that w is a preimage: the first 8 coordinates of P(w) are x.
The second says Com(0; u) = y0. The permutation P has the shape of Poseidon2 at width 24,
with test constants. The key h is a polynomial of degree 13 over the field of p^16 elements.
"""

from collections import Counter
from hashlib import shake_128
from random import Random

p = 2**31 - 2**24 + 1
D, QUERIES, T_WISE, CHUNKS = 5, 56, 14, 4
FULL, PARTIAL = 8, 23
assert pow(3, (p - 1) // 2, p) == p - 1 and p % 4 == 1  # so X^16 - 3 is irreducible
assert (p - 1) % 3 != 0  # so the cube is a bijection


def constants(tag, n):
    raw = shake_128(tag.encode()).digest(8 * n)
    return [int.from_bytes(raw[8 * i : 8 * i + 8], "little") % p for i in range(n)]


RC, DIAG, IV = constants("rc", 24 * (FULL + PARTIAL)), constants("diag", 24), constants("iv", 8)
M4 = [[5, 7, 1, 3], [4, 6, 1, 1], [1, 3, 5, 7], [1, 1, 4, 6]]
# The internal layer, all ones plus a diagonal, has determinant prod(d) (1 + sum 1/d).
assert all(DIAG) and (1 + sum(pow(d, -1, p) for d in DIAG)) % p


class Circuit:
    """One row per input, gate or check. Row r has the address r + 1, and the wire 0 means no read."""

    def __init__(self):
        self.rows = []  # (qL, qR, qM, qO, qC, address read by a, address read by b)
        self.value = [0]  # by address

    def row(self, qL, qR, qM, qO, qC, a, b, c):
        self.rows.append((qL % p, qR % p, qM % p, qO, qC % p, a, b))
        self.value.append(c % p)
        return len(self.rows)

    def input(self, v):
        return self.row(0, 0, 0, 0, 0, 0, 0, v)

    def gate(self, qL, a, qR=0, b=0, qM=0, qC=0):
        x, y = self.value[a], self.value[b]
        return self.row(qL, qR, qM, 1, qC, a, b, qL * x + qR * y + qM * x * y + qC)

    def check(self, qL, a, qM, b):
        self.row(qL, 0, qM, 0, 0, a, b, 0)

    def linear(self, terms, const=0):
        """const + sum of k * wire."""
        (k, w), rest = terms[0], terms[1:]
        if not rest:
            return self.gate(k, w, qC=const)
        for i, (k2, w2) in enumerate(rest):
            w, k = self.gate(k, w, k2, w2, qC=const if i == len(rest) - 1 else 0), 1
        return w

    def cube(self, w, k):
        """(w + k)^3 in two rows."""
        sq = self.gate(k, w, k, w, 1, k * k)
        return self.gate(k, sq, 0, w, 1)


def permutation(c, s):
    def external(s):
        t = [c.linear(list(zip(M4[i % 4], s[i - i % 4 : i - i % 4 + 4]))) for i in range(24)]
        sums = [c.linear([(1, w) for w in t[j::4]]) for j in range(4)]
        return [c.gate(1, t[i], 1, sums[i % 4]) for i in range(24)]

    s = external(s)
    for r in range(FULL + PARTIAL):
        k = RC[24 * r : 24 * r + 24]
        if FULL // 2 <= r < FULL // 2 + PARTIAL:
            s = [c.cube(s[0], k[0])] + s[1:]
            total = c.linear([(1, w) for w in s])
            s = [c.gate(DIAG[i], s[i], 1, total) for i in range(24)]
        else:
            s = external([c.cube(s[i], k[i]) for i in range(24)])
    return s


def key_function(c, h, u):
    """The first 8 coordinates of sum_i h[i] u^i, by Horner's rule modulo X^16 - 3."""

    def fold(i, j):
        return 3 if i + j >= 16 else 1

    acc = [
        c.linear([(h[-1][(k - j) % 16] * fold((k - j) % 16, j), u[j]) for j in range(16)], h[-2][k]) for k in range(16)
    ]
    for i in range(len(h) - 3, -1, -1):
        acc = [
            c.linear([(fold((k - j) % 16, j), c.gate(0, acc[(k - j) % 16], 0, u[j], 1)) for j in range(16)], h[i][k])
            for k in range(8 if i == 0 else 16)
        ]
    return acc[:8]


def plain(f, values):
    c = Circuit()
    return [c.value[w] for w in f(c, [c.input(v) for v in values])]


G0 = plain(permutation, [1] + [0] * 15 + IV)[16:]  # g(0), under the domain tag 1


def commit_zero(c, h, u):
    mask = key_function(c, h, u)
    return permutation(c, u + [c.gate(1, mask[i], qC=G0[i]) for i in range(8)])[:8]


def two_branch(x, h, y0, bit, w, u):
    c = Circuit()
    b = c.input(bit)
    c.check(-1, b, 1, b)  # b b - b = 0
    start = len(c.rows)
    for out, target in zip(permutation(c, [c.input(v) for v in w]), x):
        c.check(0, b, 1, c.gate(1, out, qC=-target))  # b z = 0
    middle = len(c.rows)
    for out, target in zip(commit_zero(c, h, [c.input(v) for v in u]), y0):
        c.check(1, c.gate(1, out, qC=-target), -1, b)  # (1 - b) z = 0
    return c, middle - start, len(c.rows) - middle


def table(c, rng):
    """The public columns, and the main columns with all masks drawn. The tag is 0."""
    nA, nB, ell = 2 * QUERIES + 5 * D, 2 * QUERIES + 5 * D + 1, QUERIES + 3 * D
    real, N = len(c.rows), 2
    while N < real + nA + nB or N // 2 < (D * (CHUNKS - 1) + 1) * ell:
        N *= 2
    reads = Counter(a for r in c.rows for a in r[5:] if a)
    public, main = [], []
    for i in range(N):
        if i < real:
            a, b = c.rows[i][5:]
            public.append(
                dict(gate=1, q=c.rows[i][:5], address=(a, b, i + 1), inB=0, count=(-(a > 0), -(b > 0), reads[i + 1]))
            )
            main.append(dict(abc=[c.value[a], c.value[b], c.value[i + 1]], tag=[0] * 3 * D, m=[0] * D))
        else:
            inA, inB = i < real + nA, real + nA <= i < real + nA + nB
            public.append(dict(gate=0, q=(0,) * 5, address=(0, 0, 0), inB=int(inB), count=(0, 0, 0)))
            draw = lambda k, on: [rng.randrange(p) if on else 0 for _ in range(k)]
            main.append(dict(abc=draw(3, inA), tag=draw(3 * D, inA), m=draw(D, inA or inB)))
        main[i]["f"] = rng.randrange(p) if i % 2 else 0  # H_0 holds the even rows
        main[i]["u"] = [rng.randrange(p) for _ in range(D)]
    last = real + nA + nB - 1
    for j in range(D):
        main[last]["m"][j] = -sum(main[i]["m"][j] for i in range(real + nA, last)) % p
    return public, main


def valid(public, main):
    """All constraints vanish on all rows, and the bus balances. Returns the first fault, or None."""
    bus = Counter()
    for i, (pub, row) in enumerate(zip(public, main)):
        (qL, qR, qM, qO, qC), (a, b, c) = pub["q"], row["abc"]
        if pub["gate"] * (qL * a + qR * b + qM * a * b + qC - qO * c) % p:
            return "gate"
        if i % 2 == 0 and row["f"]:
            return "quotient mask"
        for k in range(3):
            bus[(row["abc"][k], pub["address"][k], *row["tag"][k * D : k * D + D])] += pub["count"][k]
        for j in range(D):
            bus[(j,) + (0,) * (D + 1)] += pub["inB"] * row["m"][j]
    return "bus" if any(v % p for v in bus.values()) else None


if __name__ == "__main__":
    rng = Random(1)
    vec = lambda n: [rng.randrange(p) for _ in range(n)]
    h, w, u = [vec(16) for _ in range(T_WISE)], vec(24), vec(16)
    x = plain(permutation, w)[:8]
    y0 = plain(lambda c, s: commit_zero(c, h, s), u)
    cases = [
        ("the witness w, with u = 0", 1, w, [0] * 16),
        ("the opening u, with w = 0", 0, [0] * 24, u),
        ("a wrong w", 1, vec(24), [0] * 16),
        ("a wrong u", 0, [0] * 24, vec(16)),
        ("w under the other bit", 0, w, [0] * 16),
        ("both, with the bit 2", 2, w, u),
    ]
    publics = []
    for name, bit, w_, u_ in cases:
        c, first, second = two_branch(x, h, y0, bit, w_, u_)
        faults = set()
        for _ in range(3):
            public, main = table(c, rng)
            faults.add(valid(public, main))
        publics.append(public)
        print(f"{name:34}", "valid" if faults == {None} else "refused: " + ", ".join(faults))
    print("The public columns are the same in all cases:", all(q == publics[0] for q in publics))

    c, first, second = two_branch(x, h, y0, 1, vec(24), [0] * 16)
    public, main = table(c, rng)
    for i, pub in enumerate(public):  # a wrong w, whose checks read 0 in place of z
        if pub["q"] == (0, 0, 1, 0, 0):
            main[i]["abc"][1] = 0
    print(f"{'a wrong w, with false reads':34} refused:", valid(public, main))

    c, first, second = two_branch(x, h, y0, 1, w, [0] * 16)
    public, main = table(c, rng)
    main[0]["f"] = 1
    print(f"{'a quotient mask off its rows':34} refused:", valid(public, main))
    public, main = table(c, rng)
    row = next(r for pub, r in zip(public, main) if pub["inB"])
    row["m"][0] = (row["m"][0] + 1) % p
    print(f"{'bus masks with a nonzero sum':34} refused:", valid(public, main))

    h2, y2 = [vec(16) for _ in range(T_WISE)], vec(8)
    c2 = two_branch(x, h2, y2, 1, w, [0] * 16)[0]
    print("Another string changes only the coefficients:", [r[5:] for r in c.rows] == [r[5:] for r in c2.rows])
    one = Circuit()
    permutation(one, [one.input(0) for _ in range(24)])
    pairs = sum(pub["count"][2] != 0 for pub in public)
    print(
        f"\nRows: one call of P {len(one.rows) - 24}, first branch {first}, second branch {second},"
        f" all {len(c.rows)}"
    )
    print(f"Table: {len(public)} rows, {3 + 3 * D + D + 1 + D} main columns, n_1 = {pairs}")
