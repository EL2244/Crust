#!/usr/bin/env python3
"""A recoder that need not be trusted: it writes a list of steps, a check reads the list once, and a chain runs it (proofs/NistP/Protocol/Steps.lean).
A step is (position, table, index, negative): it adds -+(2 index + 1) 2^position times the point of its table."""
import os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + "/../../programs")
from curves import CURVES


def width(entries):
    """Bit positions of a window whose digits are within a table of so many odd multiples."""
    return entries.bit_length() + 1


def booth(k, w):
    """(position, digit) of k >= 0 in sliding windows from the low end: a window begins where bits p and p - 1 differ."""
    out, p, x = [], 0, 2 * k
    while x >> p:
        if (x >> p ^ x >> p + 1) & 1:
            v = x >> p & (2 << w) - 1
            out.append((p, (v & 1) + (v >> 1 & (1 << w - 1) - 1) - (v >> w << w - 1)))
            p += w
        else:
            p += 1
    return out


def recode(ks, sizes):
    return sorted((p, t, abs(d) >> 1, (d < 0) != (k < 0)) for t, k in enumerate(ks) for p, d in booth(abs(k), width(sizes[t])))


CHECKS = {"order": lambda steps, ks, sizes: all(a[0] <= b[0] for a, b in zip(steps, steps[1:])),
          "range": lambda steps, ks, sizes: all(i < sizes[t] for _, t, i, _ in steps),
          "sums": lambda steps, ks, sizes: all(sum((-1)**s * (2 * i + 1) << p for p, u, i, s in steps if u == t) == k for t, k in enumerate(ks))}


def chain(n, steps, memory, start):
    """Horner's rule from the last step down, on discrete logarithms. The tables lie one after the other in memory, and a loop of
    doublings with a negative count does nothing, as in code."""
    total = 0
    for (p, t, i, s), below in zip(steps[::-1], [q for q, *_ in steps[-2::-1]] + [0]):
        total = (total + (-1)**s * memory[(start[t] + i) % len(memory)] << max(p - below, 0)) % n
    return total


def out_of_order(steps, rnd):
    i = rnd.choice([i for i in range(len(steps) - 1) if steps[i][0] < steps[i + 1][0]])
    return steps[:i] + [steps[i + 1], steps[i]] + steps[i + 2:]


def too_wide(steps, rnd):
    """Two digits of table 0 become one with the same value."""
    i, j = [i for i, s in enumerate(steps) if s[1] == 0][:2]
    d = sum((-1)**s * (2 * x + 1) << p - steps[i][0] for p, _, x, s in (steps[i], steps[j]))
    return steps[:i] + [(steps[i][0], 0, abs(d) >> 1, d < 0)] + steps[i + 1:j] + steps[j + 1:]


def wrong_sign(steps, rnd):
    i = rnd.randrange(len(steps))
    return steps[:i] + [(*steps[i][:3], not steps[i][3])] + steps[i + 1:]


if __name__ == "__main__":
    N, sizes = 1000, (16, 16, 128, 128)
    print(f"Lists of steps for four scalars of half the length, tables of {sizes} odd multiples, {N} lists a line")
    for c in CURVES.values():
        rnd, half = random.Random(10), (c.bits + 1) // 2
        for fault, against in ((None, None), (out_of_order, "order"), (too_wide, "range"), (wrong_sign, "sums")):
            passed = wrong = others = 0
            for _ in range(N):
                ks, points = [rnd.randrange(-2**half, 2**half) for _ in sizes], [rnd.randrange(c.n) for _ in sizes]
                memory = [(2 * i + 1) * P for P, e in zip(points, sizes) for i in range(e)]
                steps = fault(recode(ks, sizes), rnd) if fault else recode(ks, sizes)
                passed += all(f(steps, ks, sizes) for f in CHECKS.values())
                others += all(f(steps, ks, sizes) for name, f in CHECKS.items() if name != against)
                wrong += chain(c.n, steps, memory, [sum(sizes[:t]) for t in range(4)]) != sum(k * P for k, P in zip(ks, points)) % c.n
            assert (passed, others, wrong) == ((0, N, N) if fault else (N, N, 0))
            print(f"{c.name} {fault.__name__ if fault else 'as recoded'}: {wrong} wrong sums, {passed} pass the check" +
                  (f", {others} pass it without its part '{against}'" if fault else ""))
