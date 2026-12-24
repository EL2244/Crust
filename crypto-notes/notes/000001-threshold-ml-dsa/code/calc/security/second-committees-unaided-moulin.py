#!/usr/bin/env python3
# Unaided Moulin beside committees that the adversary holds: two small checks, each with controls.
# Command: python3 calc/security/second-committees-unaided-moulin.py   (from code/)
from fractions import Fraction as Fr
from itertools import product

# 1. Late draw. A dealer's value w at 0 has a fixed, non-uniform distribution. The simulator shows uniform
# points while fewer than T points are known, and draws w and the polynomial just before the T-th point.
P = 5
W = {0: Fr(1, 2), 1: Fr(1, 3), 3: Fr(1, 6)}

def nxt(seen, n):  # an adversary that picks the next point from what it saw
    left = [x for x in range(1, n + 1) if x not in dict(seen)]
    return left[sum(v for _, v in seen) % len(left)]

def ev(c, x):
    return sum(a * x ** k for k, a in enumerate(c)) % P

def add(d, k, m):
    d[k] = d.get(k, 0) + m

def real(t, n):
    out = {}
    for w, m in W.items():
        for c in product(range(P), repeat=t - 1):
            seen = []
            while len(seen) < n:
                x = nxt(seen, n)
                seen.append((x, ev((w,) + c, x)))
            add(out, (w, tuple(seen)), m / P ** (t - 1))
    return out

def lazy(t, n, free, fit=True):  # 'free' uniform points come first; then w, and a polynomial through them if fit
    out = {}
    for vals in product(range(P), repeat=free):
        seen = []
        for v in vals:
            seen.append((nxt(seen, n), v))
        for w, m in W.items():
            cs = [c for c in product(range(P), repeat=t - 1)
                  if not fit or all(ev((w,) + c, x) == v for x, v in seen[:t - 1])]
            for c in cs:
                s = list(seen)
                while len(s) < n:
                    x = nxt(s, n)
                    s.append((x, ev((w,) + c, x)))
                add(out, (w, tuple(s)), m / P ** free / len(cs))
    return out

def dist(a, b):
    return sum(abs(a.get(k, 0) - b.get(k, 0)) for k in set(a) | set(b)) / 2

print("1. late draw of a dealer's values, field of 5 (distance from the real dealing)")
for t, n in [(2, 3), (3, 4)]:
    r = real(t, n)
    d = dist(r, lazy(t, n, t - 1)), dist(r, lazy(t, n, t)), dist(r, lazy(t, n, t - 1, False))
    assert d[0] == 0 and d[1] > 0 and d[2] > 0
    print(f"   {t} of {n}: drawn before point {t}: {d[0]}; controls: one point later {d[1]}, shown points ignored {d[2]}")

# 2. Order numbers, as a count. Each application keeps its highest number and consents up to STEP above it. A machine
# that is told takes the least answer of T parties. An impostor raises p machines to the top number, each toward a list
# of its own. attacks-moulin-unaided-gate.py plays the small cases.
STEP, BASE, TOP = 4, 10, 40

def can_move(t, nums):
    high = sorted(nums, reverse=True)[t - 1]  # the highest number that telling can give
    return any(sum(x < o <= x + STEP for x in v) >= t
               for v in (nums, [max(x, high) for x in nums]) for o in range(BASE, TOP + 1))

print("2. machines that an impostor must raise to the top so that no move to a new list gets T consents")
for t, n in [(2, 3), (2, 5), (3, 4), (3, 5), (7, 10), (17, 25), (67, 100)]:
    top = [p for p in range(n + 1) if not can_move(t, [TOP] * p + [BASE] * (n - p))]
    assert top == list(range(n - t + 1, n + 1))
    print(f"   {t} of {n}: {top[0]} or more; with {top[0] - 1} the move stands")
