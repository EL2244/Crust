"""Numbers for proofs/lower-bounds/reject-checked.md: attempts under checked inputs, from below and from above.

Run:  python3 reject-checked.py              prints the table and checks each printed figure
      python3 reject-checked.py --controls   changes the error and the widths; each check must then fail
"""
import sys
from math import e, exp, log, pi, sqrt

CONTROLS = "--controls" in sys.argv
N, TAU = 256, 49
EPS = 2.0 ** (-56 if CONTROLS else -64)
WIDTH = (124000, 27000 if CONTROLS else 24500)
SPREAD, POLYS, SHARE = (6.3, 1.41), (5, 6), (11 / 28, 17 / 28)  # the least hard pair, block sizes, block weights
failed, count = [], 0


def check(name, x, printed, digits):
    """x, rounded to the given number of significant digits, is the printed figure."""
    global count
    count += 1
    holds = float(f"{x:.{digits - 1}e}") == float(f"{printed:.{digits - 1}e}")
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        failed.append(name)


B0 = exp(sum(w / 2 * log(N * TAU * r * r / (s * s) * k / w) for w, r, s, k in zip(SHARE, SPREAD, WIDTH, POLYS)))


def log_lower(t, m, k):
    """The logarithm of the lower bound on attempts, at order m and cut k."""
    gain = sqrt(t * EPS) * (1 + sqrt((k + 1 / k) * sqrt(2 * pi) * exp(k * k / 2)))
    depth = k * (1 + m / (k * k + m)) ** (1 / m)
    discount = exp(sum(w * log(1 - 2 * m * TAU * (w / p) / (N * t)) for w, p in zip(SHARE, POLYS)))
    return min(2 * m, depth * sqrt(discount) * t * B0) + 2 * log(1 - gain) if gain < 1 else -1e9


def log_joint(t):
    """The logarithm of the attempts of the joint cut test at an equal split, for every challenge, and its exponent s."""
    best = None
    for s in range(2, 200):
        a = [(s * s + s) * t * r * r / (w * w) * TAU * TAU for r, w in zip(SPREAD, WIDTH)]
        if max(a) < 1:
            log_mu = -sum(p * N / (2 * TAU) * log(1 - x) for p, x in zip(POLYS, a))
            delta = EPS * (e * s) ** 2 / (1 + EPS * (e * s) ** 2)
            v = (t * log_mu - log(delta)) / s - log(1 - delta)
            best = min(best or (v, s), (v, s))
    return best


print(f"b0 = {B0:.6f}")
print("   T  m | lower bound at K = 8, best K, exponent over T b0 | joint test: s, attempts")
rows = {}
for t, m in ((2, 2), (3, 2), (5, 2), (9, 2), (13, 2), (17, 2), (25, 3), (67, 6), (100, 9)):
    at8 = log_lower(t, m, 8)
    best = max(log_lower(t, m, k / 100) for k in range(700, 870))
    joint, s = log_joint(t)
    rows[t] = (exp(at8), exp(best), best / (t * B0), exp(joint), joint / (t * B0))
    print(f"{t:4d} {m:2d} | {exp(at8):10.4g} {exp(best):10.4g} {best / (t * B0):6.2f} | {s:3d} {exp(joint):10.4g}")

check("b0 = 0.02028", B0, 0.02028, 4)
for t, low, up in ((9, 4.13, 4.92), (13, 7.89, 10.1), (17, 15.1, 21.0), (67, 51100, 434000)):
    unit = 10.0 ** (len(str(int(rows[t][0]))) - 3)
    check(f"T = {t}: at least {low} attempts at K = 8", rows[t][0] // unit * unit, low, 3)
    check(f"T = {t}: the joint test takes {up} attempts", rows[t][3], up, 3)
check("the exponent over T b0 is 7.8 at T = 9", rows[9][2], 7.8, 2)
check("the exponent over T b0 is 8.0 at T = 67", rows[67][2], 8.0, 2)
check("the joint test's exponent over T b0 is 8.7 at T = 9", rows[9][4], 8.7, 2)
check("the joint test's exponent over T b0 is 9.6 at T = 67", rows[67][4], 9.6, 2)

if CONTROLS:
    print(f"controls: {len(failed)} of {count} checks fail")
    sys.exit(0 if len(failed) == count else 1)
sys.exit(1 if failed else 0)
