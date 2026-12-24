"""Checks the constants of the optimized exact circuit on every valid input, each table beside a planted fault.

Run: python3 exact_constants.py
"""
import json
from itertools import product
from pathlib import Path

C = json.loads((Path(__file__).parent / "_exact_constants.json").read_text())
Q = C["q"]


def square(x):
    assert x % Q
    return pow(x, (Q - 1) // 2, Q) == 1


def line(tau):
    """T, U and the weights of the bits, for the bits tau of the threshold."""
    t, u, weights = 1, 1, []
    for bit in tau:
        weights.append(u if bit else t)
        t, u = (t + u, u) if bit else (t, t + u)
    return t, u, weights


def above(low, b, tau):
    return b and low if tau else b or low


def step(bump):
    ok = True
    for key, (k, a, b) in C["step"]["values"].items():
        t, u, ops = map(int, key.split(","))
        for x, b0, b1 in product(range(t + u), (0, 1), (0, 1)):
            ok &= square(k + bump + x + a * b0 + b * b1) == bool(above(above(x >= t, b0, ops & 1), b1, ops >> 1))
    return ok


def top(bump):
    ok = True
    for row, (less, equal, greater, b) in enumerate(C["top"]["values"]):
        t, u, _ = line([row >> i & 1 for i in range(4)])
        for x, b4 in product(range(t + u), (0, 1)):
            ok &= not square(less + x + b * b4) and square(greater + x + b * b4)
            ok &= square(equal + bump + x + b * b4) == bool(above(x >= t, b4, row >> 4))
    return ok


def borrow(bump):
    k, a, b = C["borrow"]["values"]
    return all(square(k + bump + r % 8 - u % 8 - w + 8 + a * (r >> 3) + b * (u >> 3)) == (r - u - w < 0)
               for r, u, w in product(range(16), range(16), (0, 1)))


CHECKS = {
    "step": step, "top": top, "borrow": borrow,
    "zero": lambda d: all(square(C["zero"]["values"] + d - n) == (n == 0) for n in range(24)),
    "ends": lambda d: all(square(C["ends"]["values"] + d + n) == (n in (0, 11)) for n in range(12)),
    "parity": lambda d: all(square(C["parity"]["values"] + d + 1 + n - p) == ((p + n) % 2 == 1)
                            for p in (0, 1) for n in range(17)),
    "row": lambda d: all(square(k + d + j) == bool(i >> j & 1) for i, k in enumerate(C["row"]["values"]) for j in range(8)),
}
n, num, den = 1280, 1, 1024
mass = [0] * (n + 2)
term = (den - num) ** n
for i in range(n + 1):
    mass[i] = term
    term = term * (n - i) * num // ((i + 1) * (den - num))
tail = [sum(mass[j:]) for j in range(1, 42)]


def plan(bump):
    """A line is within the limit after any four bits, so a test covers six bits or all that remain, and four tests cover
    the 22 bits above the lowest at 16 values. Each line within the limit has its rows in step."""
    limit = C["plan"]["lineLimit"]
    lines = {line(tau)[:2] for k in range(limit - 1) for tau in product((0, 1), repeat=k)}
    whole = all(f"{t},{u},{ops}" in C["step"]["values"] for t, u in lines if t + u <= limit for ops in range(4))
    widest = max(sum(line(tau)[:2]) for tau in product((0, 1), repeat=4))
    return whole and widest <= limit - 4 * bump and 4 * C["plan"]["costTest"] <= 16


CHECKS["count"] = lambda d: [int(h, 16) + d for h in C["count"]["values"]] == [(2 * t * 2 ** 164 + den ** n) // (2 * den ** n) for t in tail]
CHECKS["nonSquare"] = lambda d: next(x for x in range(1, Q) if not square(x)) == C["nonSquare"]["values"] + d
CHECKS["plan"] = plan
CHECKS["lengths"] = lambda d: [len(C[k]["values"]) for k in ("step", "top", "row", "count")] == [316, 32, 256, 41 + d]
for name, check in CHECKS.items():
    print(name, "holds" if check(0) else "FAILS", "| control", "fails, as it must" if not check(1) else "PASSES")
