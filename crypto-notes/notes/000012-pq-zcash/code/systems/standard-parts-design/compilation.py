"""Evaluate the bounds of Theorem C (Appendix H, sections H.1, H.6, H.8 and H.9)."""
from math import ceil, factorial, floor, log2, sqrt

EPS = 2.0**-132  # round error
P = 2.0**-256    # probability of hitting one digest


def by_price(q):  # part (a)
    return q * EPS + 5 / 6 * q * q * P


def by_calls(q, w):  # part (b)
    return q * EPS + (w / 4 + 1 / 3) * q * q * P


def quantum(t, c, w):  # part (c); n k_V is at most t
    return c * t * t * EPS + c / 2 * w * t**3 * P + 2 * t * P


def two_budgets(t, tc, w):  # part (d)
    q = (2 * tc + w * t) * P
    e = sqrt(tc * EPS)
    u = t * (sqrt(6 * EPS) + sqrt(6 * q))
    omega = tc * q + 2 * sqrt(q * tc * t)
    return (u + 2 * sqrt(e * u) + 4.24 * e + sqrt(omega)) ** 2


def bits(bound, target):
    """log2 of the budget at which the bound reaches the target, rounded down."""
    lo, hi = 0.0, 200.0
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if bound(2.0**mid) < target else (lo, mid)
    return f"{floor(10 * lo) / 10:.1f}"


def line(name, bound):
    print(f"  {name:28}", " / ".join(bits(bound, x) for x in (1, 0.5, 2.0**-20)))


W = 2 * 222  # the widest root of Appendix G
print("One layer: the bound reaches 1 / one half / 2^-20")
for t in (35, 46, 222):
    line(f"(b), t = {t}", lambda q: by_calls(q, 2 * t))
line("(a)", by_price)
for c in (10, 6):
    for w in (W, 2048):
        line(f"(c), c = {c}, w = {w}", lambda t: quantum(t, c, w))
for k in (68, 75):
    line(f"(d), T_c = 2^{k}", lambda t: two_budgets(t, 2.0**k, W))

print("  the term in T^3 alone, c = 6:", bits(lambda t: 3 * W * t**3 * P, 1))

print("Several layers: the sum reaches 1, by (a); (b); (c) with c = 6; (c) with c = 10")
T_X = 2.0**34  # time to verify and extract one item; 2^40 items in (a) and (b), 128 in (c)
for t_x in (T_X, 2.0**44):
    for n in (13, 19, 40):
        chain, one = n * 2.0**40 * t_x, n * 128 * t_x
        bounds = (lambda q: by_price(q + chain), lambda q: by_calls(q + chain, W),
                  lambda t: quantum(t + one, 6, W), lambda t: quantum(t + one, 10, W))
        print(f"  t_X = 2^{log2(t_x):.0f}, {n} layers:", "; ".join(bits(b, 1 / n) for b in bounds))
print(f"  (c), c = 6, at 2^40 t_X queries: 2^{log2(quantum(2.0**40 * T_X, 6, W)):.1f}")

print("Shapes: the verifier's queries and the prover's")
SHAPES = {  # (depth, positions, grinding bits) for each level
    "W of form T": [(11, 222, 17), (10, 88, 14), (10, 42, 14)],
    "A, r = 3": [(13, 46, 21), (13, 25, 20)],
    "A, r = 4": [(14, 42, 21), (13, 26, 21)],
}
prover = {}
for name, levels in SHAPES.items():
    lookups = 2 * sum(t << d for d, t, g in levels)
    prover[name] = lookups + sum(1 << g for d, t, g in levels)
    print(f"  {name}: k_V = steps + {sum(t * d + 1 for d, t, g in levels)},",
          f"{lookups} look-ups, about 2^{log2(prover[name]):.1f} queries to prove")

print("log2 of the bound for an idle attacker, after 2^40 honest proofs")
for name, calls in (("2^22 queries each", 2**22), ("A at r = 4", prover["A, r = 4"])):
    print(f"  (c), {name}:",
          ", ".join(f"{log2(quantum(2.0**40 * calls, c, W)):.1f} at c = {c}" for c in (10, 6)))
for k in (68, 75):
    print(f"  (d), T_c = 2^{k}:",
          ", ".join(f"{log2(two_budgets(t, 2.0**k, W)):.1f} at T = {t}" for t in (0, 1)))

K = 1023  # rounds
print("Corollary of H.6 reaches 1 at",
      bits(lambda t: 80 * (t + K + 1) * (t + K) * EPS + (t + K + 1) * K * 2.0**-192, 1))

print("G.4: log2 of the field operations that E spends at level 0, with constant 1")
for name, rows, n, d in (("A, r = 3", 52, 46 << 13, 401 << 5), ("W", 106, 222 << 11, 864 << 8)):
    print(f"  {name}: quadratic {log2(rows * n * n):.1f}, fast interpolation {log2(rows * d * log2(d) ** 2):.1f}")


def lemma6(mu, a=826, n=256):
    """Gates per query in Lemma 6 of the quantum tower theorem, at error 2^-10."""
    r = 3 * mu + 28
    B = next(b for b in range(1, 999) if factorial(b) >= 2 ** (2 * mu + 27))
    k = r - mu
    return (2 * a * r + 2 * B * (r * r + 4 * r) + B * (20 * k + 8 * (k + a + n + 1) + 40)
            + 3 * mu + 2 * a + 11 * n + k + 64)


print("H.9: log2 of the budget at layers 2, 3, ... for an idle attacker, until (c) passes 1")
G, ONE = 2**15, 128 * T_X  # gates for one hash call; extraction at one layer
STEP = {  # Theorem 5 of the quantum tower theorem, at a = 826 and n = 256
    "plain gates": lambda t: t + (11 * 826 + 256 + 20) * (t + 1) ** 2 / G,
    "quantum RAM": lambda t: (1 + (lemma6(ceil(log2(t))) + 826 + 256 + 58) / G) * t,
}
for name, step in STEP.items():
    budgets = [ONE]
    while quantum(budgets[-1], 6, W) < 1:
        budgets.append(step(budgets[-1]) + ONE)
    print(f"  {name}:", ", ".join(f"{log2(t):.1f}" for t in budgets))
print(f"  Lemma 6 at 2^41 queries: 2^{log2(lemma6(41)):.1f} gates per query")
for f in (2, 3):  # each of 19 layers multiplies the budget by f, and adds the extraction

    def total(t):
        s = 0.0
        for _ in range(19):
            s, t = s + quantum(t, 6, W), f * t + ONE
        return s

    print(f"  a factor of {f} per layer, 19 layers:",
          f"reaches 1 at {bits(total, 1)}" if total(1) < 1 else f"2^{log2(total(1)):.1f} at one query")
