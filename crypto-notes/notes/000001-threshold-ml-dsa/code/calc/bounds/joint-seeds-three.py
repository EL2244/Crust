"""A binary carry among three parties with free seeds, against Theorem 10 (proofs/lower-bounds/joint-seeds.md, section 1).

Run: python3 joint-seeds-three.py

Let q = 8 w0 + 1 and w0 = 2^b g. Each pair shares a seed, which gives a uniform summand: party 1 holds x1 and x2, party 2 holds x2 and
x3, party 3 holds x3 and x1. Write a = x1 + x2 modulo q and c = x3 as w0 times a high part in 0..7 plus a low part. The parties share
J = high(a) + high(c) + carry modulo 8 as J1 + J2 + J3, where carry comes out of the top b bits of the two low parts, and take
x_i - w0 J_i as their replicated shares of the nonce y.
  Each place: party 1 shares its bit of a (1 bit), and each party passes on its share of the next carry under a share of zero (3 bits).
  At the end: with carry = t xor t3, party 1 shares high(a) + t modulo 8 and t modulo 4 (5 bits), and parties 2 and 3 send it
  masked shares of t t3 modulo 4 (2 bits each).
y is the sum of the low parts less w0 carry, plus an integer from -1 to 2 since 8 w0 = -1 modulo q, and it lies on the w0 + g + 2
points from -1 on. Each message lies under a string of the seed that its receiver lacks. A party knows one of a and c. Given its
view and the high part of the other, y takes w0 values alike, so H(y | view) is at least (1 - 1/q) log2 w0. Parties follow the
protocol, and seeds are ideal. With the three roles in turn over the coordinates each party sends the mean.
"""
import math
import sys

import numpy as np

from _joint_seeds import N, Q, seeds


def layout(q, b):
    """The strings of the seeds of the pairs 12, 23 and 31, with the number of values of each."""
    return ({"x2": q, **{f"r2{i}": 2 for i in range(b)}},
            {"x3": q, "s2": 4, "s3": 4, **{f"r3{i}": 2 for i in range(b)}},
            {"x1": q, "e1": 8, "u1": 4, **{f"{n}{i}": 2 for i in range(b) for n in ("a1", "r1")}})


def carry(q, b, s12, s23, s31, fault=None):
    """Runs side by side. Gives y, the bits that each party sent and what each received. p1, p2, p3 hold all that a party may read."""
    w0, p1, p2, p3, sent, got = (q - 1) // 8, {**s12, **s31}, {**s12, **s23}, {**s23, **s31}, [0, 0, 0], ([], [], [])

    def send(source, target, bits, value):
        sent[source - 1] += bits
        got[target - 1].append((value, 2 ** bits))
        return value

    def parts(x):
        high = np.minimum(x // w0, 7)
        return high, np.minimum((x - high * w0) // (w0 >> b), 2 ** b - 1)

    p1["high"], p1["top"] = parts((p1["x1"] + p1["x2"]) % q)
    for p in (p2, p3):
        p["high"], p["top"] = parts(p["x3"])
    p1["t1"] = p1["t2"] = p2["t2"] = p2["t3"] = p3["t3"] = p3["t1"] = 0 * p1["x1"]
    for i in range(b):
        a, c2, c3, a1 = p1["top"] >> i & 1, p2["top"] >> i & 1, p3["top"] >> i & 1, p3[f"a1{i}"]
        a2 = send(1, 2, 1, a ^ p1[f"a1{i}"])
        z1 = a & (p1["t1"] ^ p1["t2"])
        z2 = a2 & p2["t3"] ^ c2 & (a2 ^ p2["t2"] ^ p2["t3"])
        z3 = a1 & p3["t3"] ^ c3 & (a1 ^ p3["t1"])
        p1["t1"] = p3["t1"] = send(1, 3, 1, z1 ^ p1[f"r1{i}"] ^ p1[f"r2{i}"])
        p2["t2"] = p1["t2"] = send(2, 1, 1, z2 ^ p2[f"r2{i}"] ^ p2[f"r3{i}"])
        p3["t3"] = p2["t3"] = send(3, 2, 1, z3 ^ p3[f"r3{i}"] ^ p3[f"r1{i}"])
    t = p1["t1"] ^ p1["t2"] ^ (fault == "carry")
    p2["e2"], p2["u2"] = send(1, 2, 3, e2 := (p1["high"] + t - p1["e1"]) % 8), send(1, 2, 2, (t - p1["u1"]) % 4)
    m2 = send(2, 1, 2, (p2["s2"] - p2["u2"] * p2["t3"]) % 4)
    m3 = send(3, 1, 2, (p3["s3"] - p3["u1"] * p3["t3"]) % 4)
    share = lambda x, j: (x - w0 * (j % 8)) % q
    y1 = share(p1["x1"], p1["e1"] + 2 * m3), share(p3["x1"], p3["e1"] + 2 * m3)
    y2 = share(p1["x2"], e2 + 2 * m2), share(p2["x2"], p2["e2"] + 2 * m2)
    y3 = [share(p["x3"], p["high"] + p["t3"] - 2 * p["s2"] - 2 * p["s3"]) for p in (p2, p3)]
    assert all((u == v).all() for u, v in (y1, y2, y3))
    return (y1[0] + y2[0] + y3[0] + 1) % q - 1, sent, got


def draw(strings, runs, rng):
    return {name: rng.integers(0, m, runs) for name, m in strings.items()}


def views(q, b, party, draws, rng, zero=()):
    """The least H(y | view) and the most that the messages tell of the hidden summand, over draws of the party's seeds and all values
    of the seed that it lacks; also the ends of y. The strings in zero are left out."""
    strings, lack = layout(q, b), party % 3
    size, least, told, ends = math.prod(strings[lack].values()), math.inf, 0.0, (q, -q)
    entropy = lambda key: math.log2(size) - float((lambda n: n @ np.log2(n))(np.unique(key, return_counts=True)[1])) / size
    for run in range(draws):
        s = [{name: np.full(size, v[0]) for name, v in draw(x, 1, rng).items()} for x in strings]
        index = np.arange(size)
        for name, m in strings[lack].items():
            index, s[lack][name] = np.divmod(index, m)
        for seed in s:
            seed.update({name: 0 * seed[name] for name in zero if name in seed})
        y, _, got = carry(q, b, *s)
        view = np.zeros(size, np.int64)
        for value, m in got[party - 1]:
            view = view * m + value
        x = s[lack]["x2 x3 x1".split()[lack]]
        least, told = min(least, entropy(view * 2 * q + y + 1) - entropy(view)), max(told, entropy(view) + entropy(x) - entropy(view * q + x))
        ends = min(ends[0], y.min()), max(ends[1], y.max())
    return least, told, ends


checks, rng, w0, rows = [], np.random.default_rng(1), (Q - 1) // 8, {}
print("places; bits sent by parties 1, 2, 3 and their mean; points; deficit at most; Theorem 10 there, rounded down; runs in the arc")
for b in (7, 8, 9, 10):
    g, runs = w0 >> b, 200000
    s = [draw(x, runs, rng) for x in layout(Q, b)]
    ends = np.array([h * w0 + low for h in range(8) for low in (0, g - 1, g, w0 - g, w0 - 1)] + [Q - 1])
    s[1]["x3"][:runs // 2] = rng.choice(ends, runs // 2)  # half of the runs put both summands at ends of cells
    s[0]["x2"][:runs // 2] = (rng.choice(ends, runs // 2) - s[2]["x1"][:runs // 2]) % Q
    (y, sent, _), wrong = carry(Q, b, *s), carry(Q, b, *s, fault="carry")[0]
    w = w0 + g + 2
    rows[b] = sum(sent) / 3, w, N * (math.log2(w) - (1 - 1 / Q) * math.log2(w0))
    inside = [int((v <= w - 2).sum()) for v in (y[:runs // 2], y[runs // 2:], wrong[runs // 2:])]
    print(f"{b}; {sent[0]}, {sent[1]}, {sent[2]}, mean {rows[b][0]:.2f}; {w:,}; {math.ceil(100 * rows[b][2]) / 100}; {math.floor(10 * seeds(w, rows[b][2]) / N) / 10};",
          f"{inside[0]} at ends of cells (from {y.min()} to w0 + g + {y.max() - w0 - g}), {inside[1]} uniform, of {runs // 2} each; control, carry flipped: {inside[2]}")
    checks.append(inside[:2] == [runs // 2] * 2 and inside[2] < runs // 100 and (y.min(), y.max()) == (-1, w - 2))
seven = math.floor(N * (10 - rows[8][2]) / (rows[7][2] - rows[8][2]))
bound = seeds([(seven, rows[7][1]), (N - seven, rows[8][1])], 10)
print(f"deficit 10, each coordinate on its own arc: 7 places on {seven} coordinates and 8 on {N - seven}, mean {(seven * rows[7][0] + (N - seven) * rows[8][0]) / N:.2f} bits;",
      f"Theorem 10 there {math.floor(10 * bound / N) / 10}")

q, b = 65, 2
floor = (1 - 1 / q) * math.log2((q - 1) // 8)
print(f"q = {q}, b = {b}, 100 draws of own seeds: least H(y | view) against {floor:.3f}; bits told of the hidden summand; ends of y")
for party, left_out in ((1, ("r31", "s2")), (2, ("a11", "r11", "e1", "u1")), (3, ("r21",))):
    least, told, ends = views(q, b, party, 100, rng)
    controls = [views(q, b, party, 20, rng, (name,)) for name in left_out]
    print(f"  party {party}: {least:.3f}; {abs(told):.3f}; {ends[0]}, {ends[1]}; controls, one string left out:",
          ", ".join(f"{name} {c[0]:.3f}; {c[1]:.3f}" for name, c in zip(left_out, controls)))
    checks.append(least >= floor and told < 1e-9 and -1 <= ends[0] and ends[1] <= 10 and all(c[1] > 0.1 for c in controls))
print("checks:", "all hold" if all(checks) else f"FAILED {checks}")
sys.exit(0 if all(checks) else 1)
