#!/usr/bin/env python3
"""How far cheats and direct sums come to the bounds of proofs/glaze-lean.md: two vectors against Lemma J1 (section 2), the
density in Lemma J5 (b) (section 4), and fractions against five cuts (section 3).
Run: python3 glaze_lean_reach.py   (from code/calc/variants; needs mpmath, numpy, scipy; about a minute)

1. The chance to pass a test of Table 1 is an exact sum over the table of step 2, with the mask 0 or on the best residue class.
2. The bound is the formula of glaze_z.py for Glaze's Lemma 5 (c). The direct sum takes one honest signer, an exact rotation and
   no dither, on a grid of B, of the 64 ends of the shells and of 400 values of v_H in one period. The constants 2^-40.5, 2.01,
   2^-67.8 and 2^28 are those of Lemmas 1, 5 (c) and 10 and of the theorem in proofs/glaze.md, and 0.089 is the least B of its Table 3.
3. One cheater and attempt. The formula takes |k| = b and |a| = r at their largest and an exact rotation. The runs take rounded
   rotations, directions that meet the equation of the norm, and exact integers. A wrap up raises the score, and one down lowers it.
The bounds of Lemma J1, the table, the combs and their figures come from glaze_lean.py. The tests are those of Table 1, and the
cuts those of Table 2, of Table 1 in proofs/glaze-vole.md and of Table 8 in proofs/glaze.md.
"""
import ast
import contextlib
import io
import math
from pathlib import Path

import numpy as np
from mpmath import betainc, exp, floor, gammainc, log, mpf
from scipy.stats import ortho_group


def parts(name, upto, later):
    """The head of a script, and the named functions and values of its later parts."""
    path = Path(__file__).with_name(name)
    text, env = path.read_text(), {"__name__": name, "__file__": str(path)}
    named = lambda n: n.name if isinstance(n, ast.FunctionDef) else getattr(n.targets[0], "id", None) if isinstance(n, ast.Assign) else None
    with contextlib.redirect_stdout(io.StringIO()):
        exec(text[:text.index(upto)], env)
        exec(compile(ast.Module([n for n in ast.parse(text).body if named(n) in later], []), name, "exec"), env)
    return env


L = parts("glaze_lean.py", 'print("1. The tests', ("text", "COMBS", "M", "comb_figures"))
P, R, U, LN2, gz = L["P"], L["R"], L["U"], L["LN2"], L["gz"]
centred = lambda v: (v % P) - P if v % P > P // 2 else v % P
ok = True


def check(good, line):
    global ok
    ok = ok and good
    print("%s %s" % ("ok   " if good else "WRONG", line))


def table(s):
    z = sum(exp(-mpf(x) ** 2 / (2 * s * s)) for x in range(-40 * s, 40 * s + 1))
    words = {x: int(floor(exp(-mpf(x) ** 2 / (2 * s * s)) / z * 2 ** 32)) for x in range(-12 * s, 12 * s + 1)}
    assert 2 ** 32 - sum(words.values()) == L["table_rest"](s)
    return {x: w / sum(words.values()) for x, w in words.items() if w}


short = lambda x, dmax: any(centred(d * x) ** 2 < P for d in range(1, dmax + 1))


def fraction(mass, d, bound):
    """x = (1/d, 0, ..., 0). A row is small if its coefficient lies in the class of the mask, and passes the whole bound if not."""
    inv, best = pow(d, -1, P), max(range(d), key=lambda c: sum(w for g, w in mass.items() if g % d == c))
    small = [g for g in mass if centred((g - best) * inv) ** 2 <= bound]
    assert all(g % d == best for g in small) and 200 * max(centred((g - best) * inv) ** 2 for g in small) <= bound
    return -math.log2(sum(mass[g] for g in small))


def long_entry(mass, x, m, bits, bound):
    """x = (X, 0, ..., 0) and the mask 0: the sum of m squared coefficients must stay under the bound over X^2."""
    cap, total = bound // (x * x), 0.0
    one, now = np.zeros(cap + 1), np.zeros(cap + 1)
    for g, w in mass.items():
        assert abs(g * x) < P // 2
        if g * g <= cap and -2 ** (bits - 1) <= g * x < 2 ** (bits - 1):
            one[g * g] += w
    now[0] = 1
    for _ in range(m):
        now = np.convolve(now, one)[:cap + 1]
        total, now = total + math.log2(now.sum()), now / now.sum()
    return -total / m


print("1. Bits per row: test | the two values of Lemma J1; their gap | a fraction over d_max + 1; above the first by | one entry of sqrt(P); above the second by; spread over all entries, as normal values")
root = math.isqrt(P) + 1
for name, m, s, g, dmax, bits in (("hash-based", 101, 32, 60, 3, 26), ("signed", 44, 256, 14, 32, 27)):
    mass, bound = table(s), 11025 * m * (g * s * R) ** 2 // 10000
    top, first, second = (-math.log2(x) for x in L["row_error"](s, g, dmax))
    a, b = fraction(mass, dmax + 1, bound), long_entry(mass, root, m, bits, bound)
    spread = -float(log(gammainc(mpf(m) / 2, 0, mpf(bound) / (2 * s * s * P), regularized=True), 2)) / m
    check(not short(pow(dmax + 1, -1, P), dmax) and not short(root, dmax) and min(a, b) >= top == first,
          "%s | %.3f, %.3f; %.2f | %.3f; %.3f | %.3f; %.2f; %.3f" % (name, first, second, second - first, a, a - first, b, b - second, spread))
    c, d = fraction(mass, dmax, bound), long_entry(mass, root // 4, m, bits, bound)
    check(short(pow(dmax, -1, P), dmax) and short(root // 4, dmax) and max(c, d) < top,
          "   control, short vectors pass more often than the bound: a fraction over d_max %.3f, an entry of sqrt(P)/4 %.3f; a half passes after 2^%.0f calls" % (c, d, m * fraction(mass, 2, bound)))

ENDS, LOG_CU = gz["ENDS"], gz["LOG_CU"]


def formula(points, gap, b):
    return (math.exp(b * b * (ENDS[-1] ** 2 / 514 - 0.5)) / gap + 2 * math.exp(LOG_CU + b * b * ENDS[-1] ** 2 / 257) / (b * ENDS[0])) / points


def direct(comb, b):
    """The largest value of exp(v) times the density of v = theta + E, over the radii and one period of v."""
    k = np.arange(-8, 9)
    at, mass = (k[:, None] * LN2 + np.array(comb) * U).ravel(), np.repeat(2.0 ** -(k + 1) / len(comb), len(comb))
    v, best = np.linspace(0, LN2, 400), 0.0
    for r in ENDS:
        u = -(v[:, None] - at + b * b / 2) / (r * b)
        density = np.where(abs(u) < 1, np.exp(LOG_CU + 127 * np.log(np.maximum(1 - u * u, 1e-300))) / (r * b), 0)
        best = max(best, float((density @ mass * np.exp(v)).max()))
    return best


print("2. The density of v_H given a radius, over exp(-v_H), for B up to 0.16 and h up to 9: points, least B | formula, largest | factor on a shell | on h 2^-77 in Lemma 5 (c) |"
      " in Lemma 10, at the order 2^28 | direct sum, largest | log2 of the value that must not pass 1 for a convex delta")
for points, d0, low in ((128, "0.016", 0.089), (64, "0.026", 0.08)):
    comb = L["COMBS"][points]
    (ripple,), c, _, gap = L["comb_figures"](comb, (d0,))
    eps, grid = 2.0 ** -40.5, np.linspace(low, 0.16, 81)
    bound = max(formula(points, gap, b) for b in grid)
    shell = bound / (c * (1 - eps))
    cut = shell * (1 + 9 * 2.0 ** -67.8) / (1 - 2.01 * eps)
    power = cut * math.exp(2 ** 28 * (2.01 * eps + 9 * 2.0 ** -67.8))
    seen = max(direct(comb, b) for b in grid[::20])
    convex = ripple + math.log2(1 + 1 / math.sqrt(low ** 2 - float(d0) ** 2))
    check(ripple <= -40.5 and seen < bound and convex < 0, "%d, %.3f | %.3f | %.3f | %.3f | %.3f | %.4f | %.1f" % (points, low, bound, shell, cut, power, seen, convex))
    narrow = direct(comb, 0.002)
    check(1.5 < narrow < formula(points, gap, 0.002), "   control, at B = 0.002 the points show: direct sum %.2f, formula %.1f" % (narrow, formula(points, gap, 0.002)))


def chance(d, end, b):
    """The chance that (V - jP)/d is an integer from -end on for some j >= 1, where V is d times the true inner product. By the
    symmetry of V this is also the chance that (V + jP)/d is an integer up to end."""
    top = lambda u: 0 if u >= 1 else betainc(mpf(1) / 2, 128, mpf(u) ** 2, 1, regularized=True) / 2 if u >= 0 else 1 - top(-u)
    return sum(top((j * P - d * end) / (d * 2 ** 14 * b * R)) for j in range(1, d)) / d


def run(d, low, high, b, gap, rng, tosses=20, count=40000):
    tried = up = down = 0
    for _ in range(tosses):
        o = np.floor(ortho_group.rvs(257, random_state=rng) * 2 ** 14 + rng.random((257, 257))).astype(np.int64)
        k = rng.normal(size=257)
        k = np.trunc(k / np.linalg.norm(k) * (b + 5)).astype(np.int64)
        assert (b - 9) ** 2 < k @ k <= b * b
        x = rng.normal(size=(count, 257))
        a = np.rint(x / np.linalg.norm(x, axis=1)[:, None] * d * (R - 1)).astype(np.int64)
        square = (a * a).sum(1)
        a = a[(square % (d * d) == 0) & (0 <= R * R - square // (d * d)) & (R * R - square // (d * d) < gap) & (a % d).any(1)]
        for v in map(int, a @ (k @ o)):
            fits = lambda j: (v + j * P) % d == 0 and -low <= (v + j * P) // d <= high
            tried, up, down = tried + 1, up + any(fits(-j) for j in range(1, d + 2)), down + any(fits(j) for j in range(1, d + 2))
    return tried, up, down


half = lambda x: (x - 1) // 2
D, N1 = 2 ** 21, 1130059
# name, D, the two ends of D n_1 + n_0, the largest b, m_0 / B, room of the gap in the norm, rows of the test, denominators
CUTS = (("one cut, as specified", D, D * N1 + D // 2, D * N1 + D // 2 - 1, 45600, 398.1, 2 ** 17, 101, (2, 3)),
        ("one cut, a plain top bit", D, D * N1 + D // 2, D * (2 ** 22 - 1 - N1) + D // 2 - 1, 45600, 398.1, 2 ** 17, 101, (2, 3)),
        ("one cut, 22 plain bits about zero", D, D * 2 ** 21 + D // 2, D * (2 ** 21 - 1) + D // 2 - 1, 45600, 398.1, 2 ** 17, 101, (2, 3)),
        ("Lemma P1, signed test", 19 ** 5, half(19 ** 10), half(19 ** 10), 56000, 6 * 19 ** 5 / (56000 * LN2), 19 ** 4, 44, (2, 3, 4, 5)),
        ("Glaze's Table 8", 9 ** 6, half(9 ** 14), half(9 ** 14), 2 ** 16 - 1, 70.2, 9 ** 8, 101, (2,)))
print("3. Cut, d | log2 of calls to pass the test | log2 of the chance of a wrap up; down | the move of the score in nats, at the radius 16 and B = 0.045, 0.157")
show = lambda x: "%.1f" % log(x, 2) if x else "none"
for name, big, low, high, b, per, gap, m, ds in CUTS:
    for d in ds:
        move = [math.ceil(per * x) * 16 * 1024 * P / (d * big) * U for x in (0.045, 0.157)]
        print("      %s, %d | %.1f | %s; %s | %.1f, %.1f" % (name, d, m * math.log2(d), show(chance(d, low, b)), show(chance(d, high, b)), *move))
rng = np.random.default_rng(1)
for kind, cut, d in (("run", 3, 5), ("run", 4, 2), ("run", 1, 3), ("run", 0, 3), ("control, past d_max", 0, 7)):
    name, _, low, high, b, _, gap, _, _ = CUTS[cut]
    (n, *hits), due = run(d, low, high, b, gap, rng), [float(chance(d, x, b)) for x in (low, high)]
    rate = lambda h, p: "%d (%.4f +- %.4f; formula %.4f)" % (h, h / n, math.sqrt(h * (1 - h / n)) / n, p)
    check(all(abs(h - n * p) <= 4 * math.sqrt(n * p * (1 - p)) for h, p in zip(hits, due)) and (sum(hits) > 0) == ((cut, d) != (0, 3)),
          "%s, %s, d = %d, of %d: up %s, down %s" % (kind, name, d, n, *map(rate, hits, due)))
print("all checks and controls hold" if ok else "A CHECK OR A CONTROL FAILS")
