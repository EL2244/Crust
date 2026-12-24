"""Prices that no other program prints: Rime on a ramp within 3.2 and 3.5 rounds, and Pingo for helpers in turns over signer sets (Table 1 of ideas/across/small-groups.md, Table 3 of proofs/frazil.md).

Run: python3 small_groups_ramp_pingo.py
Part 1. A row of the ramp fixes K, so the coordinator opens several sessions on one message side by side, and repeats them all on spare commitments if none signs.
In each session it asks, as specified, for the first two attempts that all flagged. It may open one session more for some messages than for others, which gives each mean of rounds in between.
Lengths and heads are those of Table 4 in specs/rime-wider.md. The rows from 7 signers on are specified. The row for five is that of proofs/rime-wider-own-test.md, which allows a smaller K with 2K + 3 > T.
'In turns' is the share T/N: all N are willing to approve, and all sets of T sign in turn. 'Capped' is a coordinator that also caps the responses that it asks for in all sessions together.
Part 2. All N holders are online, any T approve, and N sets of T = 2f + 1 neighbours take turns, each on a pool of its own (Theorem 2 of proofs/glaze-helpers-whole.md).
A party works in T of N turns at the price of pingo_costs.py, and in each other turn it sends at most T approval keys of 32 bytes.
"""
import random
import re
from itertools import product
from pathlib import Path

read = lambda name: (Path(__file__).absolute().parent / name).read_text()
find = lambda pattern, name: [float(x) for x in re.search(pattern, read(name), re.S).groups()]
ROWS = {(5, 7): (find(r"5 of 7, f = 2: D.*?M ([\d.]+),", "rime_wider_own_test.out")[0]**-5, (2, 3, 4, 5), 10,
                 *find(r"5 of 7, f = 2: share that fits ([\d.]+); [\d.]+; at K = 5 ([\d.]+),", "rime_wider_own_test.out"))}
for t, n, k, bits in ((7, 10, 6, 10), (9, 13, 9, 10), (13, 19, 20, 11), (17, 25, 50, 11)):
    ROWS[t, n] = (find(rf"{t} of {n}, f = \d, \w+: B [\d.]+, p ([\d.]+),", "rime_wider_tables_bound.out")[0]**t, (k,), bits,
                  *find(rf"3\. At the crate's.*?{t} of {n} \| ([\d.]+), [\d.]+, ([\d.]+) \|", "rime_wider_costs.out"))
up = lambda K, bits, a: 64 + 192 * bits * K + 48 + (K + 7) // 8 + 19 + 2 * 67 + (3680 * a + 67) * (a > 0)      # Commit, Reveal, Flag, and a responses
down = lambda K, bits, a, t: 32 + 8 + 112 * t + 192 * bits * K + 19 + 67 + (2 * a + 67) * (a > 0)


def price(t, p, fit, bits, K, sessions, cap):
    """Rounds, kB sent, kB received and sessions for a signature. An attempt is flagged by all with chance p and then fits the format with chance fit."""
    none, one = (1 - p)**K, K * p * (1 - p)**(K - 1)
    signs = sent = got = late = 0
    for common in product(range(3), repeat=sessions):
        x, left, asked = 1, cap, []
        for j in common:
            x *= (none, one, 1 - none - one)[j]
            asked.append(min(j, left))
            left -= asked[-1]
        signs += x * (1 - (1 - fit)**sum(asked))
        sent += x * sum(up(K, bits, a) for a in asked)
        got += x * sum(down(K, bits, a, t) for a in asked)
        late += x * (sum(asked) > 0)
    return (2 + late) / signs, sent / signs / 1e3, got / signs / 1e3, sessions / signs


def at(most, points):
    """The mix of two schedules that sends least at a mean of 'most' rounds."""
    mixes = (tuple(u + (v - u) * (most - a[0]) / (b[0] - a[0]) for u, v in zip(a, b)) for a in points for b in points if a[0] <= most < b[0])
    return min(mixes, key=lambda x: x[1])


def play(p, fit, bits, K, sessions, cap, runs=20000):
    g, sent, rounds = random.Random(K), 0, 0
    for _ in range(runs):
        signed = False
        while not signed:
            left = cap
            for _ in range(sessions):
                a = min(sum(g.random() < p for _ in range(K)), 2, left)
                sent, left = sent + up(K, bits, a), left - a
            rounds += 2 + (left < cap)
            signed = any(g.random() < fit for _ in range(cap - left))
    return rounds / runs, sent / runs / 1e3


def check(name, holds):
    assert holds, name
    print("ok  ", name)


near = lambda a, b: all(abs(x / y - 1) < 0.01 for x, y in zip(a, b))
print("1. Rime on a ramp: row, K | kB and rounds on one to four sessions side by side | at 3.2 rounds: kB sent; received; sessions; sent in turns | at 3.5: sent; received | capped, sent at 3.2; 3.5; in turns at 3.2")
for (t, n), (p, sizes, bits, fit, stored) in ROWS.items():
    points = lambda K, capped: [price(t, p, fit, bits, K, s, cap) for s in range(1, 7) for cap in (range(1, 2 * s + 1) if capped else [2 * s])]
    K = min(sizes, key=lambda K: at(3.2, points(K, 0))[1])
    plain, capped = points(K, 0), points(K, 1)
    a, b = at(3.2, plain), at(3.5, plain)
    print(f"{t} of {n}, {K} |", "; ".join(f"{x[1]:.1f}, {x[0]:.2f}" for x in plain[:4]), f"| {a[1]:.1f}; {a[2]:.1f}; {a[3]:.1f}; {a[1] * t / n:.1f} | {b[1]:.1f}; {b[2]:.1f} |",
          f"{at(3.2, capped)[1]:.1f}; {at(3.5, capped)[1]:.1f}; {at(3.2, capped)[1] * t / n:.1f}")
    check(f"one session on the row meets the stored {stored} kB within 1%, and so do plays with coins on two and three sessions, and on three under a cap of two",
          near(points(sizes[-1], 0)[0][1:], [stored]) and all(near(play(p, fit, bits, K, s, cap), price(t, p, fit, bits, K, s, cap)) for s, cap in ((2, 4), (3, 6), (3, 2))))
    check("control: plays on two sessions miss the count for three", not near(play(p, fit, bits, K, 2, 4), plain[2]))

print("\n2. Pingo at five rounds: key, T of N, active signers | kB with one set | in turns over N sets")
for key, t, n, active in (("planes", 5, 7, 3), ("ramp", 5, 7, 3), ("cover", 7, 10, 7), ("ramp", 7, 10, 4), ("cover", 9, 13, 9), ("ramp", 9, 13, 7)):
    one = find(rf"{key} {t} of {n}, \d, {active} \|[^\n]*\n +[\d.]+; ([\d.]+);", "pingo_costs.out")[0]
    print(f"{key}, {t} of {n}, {active} | {one} | {(t * one + (n - t) * 0.032 * t) / n:.1f}")
    assert all(sum((i - s) % n < t for s in range(n)) == t for i in range(n))
