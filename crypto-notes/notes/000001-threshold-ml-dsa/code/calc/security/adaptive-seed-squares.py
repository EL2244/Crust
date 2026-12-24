#!/usr/bin/env python3
"""With fewer than 2f + 1 honest active parties, f parties shift an opened square and pass the test at degree 2f.

Run: python3 adaptive-seed-squares.py
"""
import random
p = 3329
def interp(pts, y):
    t = 0
    for i, (a, v) in enumerate(pts):
        n = d = 1
        for k, (b, _) in enumerate(pts):
            if k != i: n = n * (y - b) % p; d = d * (a - b) % p
        t = (t + v * n * pow(d, p - 2, p)) % p
    return t
def trial(f, active, rnd):
    """f corrupt parties shift the opened square by 1. Returns whether all active points still lie on one polynomial of degree 2f."""
    ev = lambda c, y: sum(x * pow(y, i, p) for i, x in enumerate(c)) % p
    a = [rnd.randrange(p) for _ in range(f + 1)]; z = [0] + [rnd.randrange(p) for _ in range(2 * f)]
    P = list(range(1, active + 1)); honest = P[f:]; u = {h: (ev(a, h) ** 2 + ev(z, h)) % p for h in P}
    keep = honest[:2 * f]                                  # a shift of degree 2f can vanish on 2f points at most
    for c in P[:f]:
        m = 1
        for h in keep: m = m * (1 - c * pow(h, p - 2, p)) % p
        u[c] = (u[c] + m) % p
    base = [(h, u[h]) for h in P[:2 * f + 1]]
    return all(interp(base, h) == u[h] for h in P) and interp(base, 0) == (a[0] ** 2 + 1) % p
rnd = random.Random(1)
for f in (1, 2, 8):
    print(f"f={f}: false square accepted with 2f+1 active", sum(trial(f, 2 * f + 1, rnd) for _ in range(100)), "of 100; with 3f active", sum(trial(f, 3 * f, rnd) for _ in range(100)), "of 100; control, all 3f+1 active", sum(trial(f, 3 * f + 1, rnd) for _ in range(100)), "of 100")
