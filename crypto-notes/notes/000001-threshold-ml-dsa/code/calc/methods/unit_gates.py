"""Gates for each unit of the circuit count in proofs/counted-reductions.md (What is trusted), for tests, picks, sums and products on wires.

Run: python3 unit_gates.py
The units are those of wired and lay in lean/Cost/Statement/Circuit.lean, on numbers of w wires. A circuit runs once and is then
undone, so a unit of four gates allows eight. The circuits are the plain ones with one AND for each carry, and others may be
cheaper. Each is run on random inputs, and a control drops one of its steps.
"""
import random
import sys

from _reversible import back, exact, run, size


class Wires:
    def __init__(self, n):
        self.n, self.steps, self.helper = n + 1, [], n

    def fresh(self, k=1):
        self.n += k
        return list(range(self.n - k, self.n))

    def cx(self, *pairs):
        self.steps += [("CX", a, b) for a, b in pairs]

    def both(self, a, b, neg=0):
        t = self.fresh()[0]
        self.steps.append(("and", a, b, t, self.helper, neg))
        return t


def zero(c, x):
    """One wire that tells whether all wires of x hold 0."""
    t = c.fresh()[0]
    c.steps.append(("X", t))
    for w in x:
        t = c.both(w, t, 1)
    return [t]


def equal(c, x, y):
    c.cx(*zip(x, y))
    out = zero(c, y)
    c.cx(*zip(x, y))
    return out


def pick(c, flag, x, y):
    """x if the flag is set, and else y."""
    out = []
    for a, b in zip(x, y):
        c.cx((b, a))
        out.append(c.both(flag, a))
        c.cx((b, a), (b, out[-1]))
    return out


def add_into(c, x, acc):
    """Adds x to the wires acc, which take the sum, and gives the last carry."""
    carry = c.fresh()[0]
    for a, s in zip(x, acc):
        c.cx((carry, a), (carry, s))
        t = c.both(a, s)
        c.cx((carry, t), (carry, a), (a, s))
        carry = t
    return carry


def add(c, x, y):
    s = c.fresh(len(y))
    c.cx(*zip(y, s))
    return s + [add_into(c, x, s)]


def multiply(c, x, y):
    acc = c.fresh(len(x))
    for j, b in enumerate(y):
        acc.append(add_into(c, [c.both(a, b) for a in x], acc[j:j + len(x)]))
    return acc


W = 64
x, y, flag = list(range(W)), list(range(W, 2 * W)), 2 * W
CASES = (  # name, circuit, value, units
    ("test of equality", lambda c: equal(c, x, y), lambda a, b, f: int(a == b), 2 * (W + 5)),
    ("test of a number for 0", lambda c: zero(c, x), lambda a, b, f: int(a == 0), W + 1),
    ("pick between two branches", lambda c: pick(c, flag, x, y), lambda a, b, f: a if f else b, W + 2),
    ("sum", lambda c: add(c, x, y), lambda a, b, f: a + b, 2 * W),
    ("product", lambda c: multiply(c, x, y), lambda a, b, f: a * b, (W + 1)**2))
rng = random.Random(1)
inputs = [(0, 0, 0), (5, 5, 1), (2**W - 1, 2**W - 1, 0), (1, 0, 1), (2**(W - 1), 0, 0)] + [(rng.getrandbits(W), rng.getrandbits(W), k & 1) for k in range(59)]
across = lambda values, bits: [sum((v >> i & 1) << k for k, v in enumerate(values)) for i in range(bits)]


def right(steps, out, n, value):
    start = across([a | b << W | f << 2 * W for a, b, f in inputs], 2 * W + 1) + [0] * (n - 2 * W - 1)
    wires = list(start)
    forward = run(steps, wires, 2**64 - 1)
    got = [wires[w] for w in out]
    return forward and run(back(steps), wires, 2**64 - 1) and wires == start and got == across([value(*v) for v in inputs], len(out))


ok = all(exact(k, h, neg) for neg in (0, 1) for k, h in (("and", 3), ("unand", None)))
print(f"on {W} wires | units | ANDs | gates to compute and clear | gates over 8 per unit: all gates; the ANDs alone, at 21")
for name, make, value, units in CASES:
    c = Wires(2 * W + 1)
    out = make(c)
    ands, total = sum(s[0] == "and" for s in c.steps), size(c.steps, c.n)[0] + size(back(c.steps), c.n)[0]
    held = right(c.steps, out, c.n, value) and not right(c.steps[1:], out, c.n, value)
    ok &= held
    print(f"{name} | {units:,} | {ands:,} | {total:,} | {total / (8 * units):.2f}; {21 * ands / (8 * units):.2f}")
print("ok  " if ok else "FAIL", "each circuit gives its value and clears its wires, and, as a control, none does so without its first step")
sys.exit(0 if ok else 1)
