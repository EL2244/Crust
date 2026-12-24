"""Numbers for the fine print of ideas/walls/local-nonces.md and for section 6 of proofs/lower-bounds/published-hints.md:
the Gaussian counts for local nonces at the best first width.

Run:  python3 reject-widths.py              prints the table and checks each count against its figure rounded down
      python3 reject-widths.py --controls   changes the error and the verifier's bound; each check must then fail

The second width stays at its reference value 24,500. A wider first nonce shortens the shift of a hard key part and fails
the verifier's bound on z more often. A signature needs a pass and a valid z, so at each width the count is at least the
larger of the bound and the verifier's refusals. The best width is the one where this is least. One row multiplies the
two, as for refusals that are independent of the test. The last rows take the error of a proof for 2^44 attempts, and
free the second width too, with no steering. These counts with both widths free are estimates: they take the coefficients
of c t0 as independent normals, and multiply the refusals on hints with those on z.
"""
import sys
from math import comb, erfc, exp, log, pi, sqrt

from _gap_bounds import cuts, psi_squared
from _gap_weights import WEIGHTS, bound as theorem_14, weight

CONTROLS = "--controls" in sys.argv
N1, N2, TAU, Q = 1280, 1536, 49, 2.0 ** 64
B, EPS = (560000, 2.0 ** -56) if CONTROLS else (524091, 2.0 ** -64)
KS = cuts(6.0)
failed, count = [], 0


def check(name, x, printed):
    """x is at least the printed figure and less than 8% above it."""
    global count
    count += 1
    holds = printed <= x < 1.08 * printed
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        failed.append(name)


curve = [(1, 11.2), (1.41, 6.3), (2, 3.7), (2.58, 2.57), (4, 1.63), (8, 0.83), (16, 0.455)]  # hard pairs, as in reject.py
pts = [(exp(log(p[0]) * (1 - u / 50) + log(q[0]) * u / 50), exp(log(p[1]) * (1 - u / 50) + log(q[1]) * u / 50))
       for p, q in zip(curve, curve[1:]) for u in range(51)]
V = lambda k: (k + 1 / k) * sqrt(2 * pi) * exp(k * k / 2)
L = lambda k: k + k / (k * k + 2)


def shift(width, second=24500):
    """The two parts of the squared shift of the shortest hard key part, at these widths."""
    return min(((TAU * N1 * r1 ** 2 / width ** 2, TAU * N2 * r2 ** 2 / second ** 2) for r2, r1 in pts), key=sum)


def discount(width, m=1, t=1, second=24500):
    one, two = shift(width, second)
    w = one / (one + two), two / (one + two)
    d = [1 - 2 * m * TAU * w[0] / 5 / (256 * t), 1 - 2 * m * TAU * w[1] / 6 / (256 * t)]
    return d[0] ** w[0] * d[1] ** w[1] if min(d) > 0 else 0


def free(t, width, eps=EPS, hints=0, second=24500, ks=KS, q=Q):
    """ln(1/p) by the theorem of reject-gauss.md, or by Theorem 13 of reject-gap.md with a budget of hints over q responses."""
    b = sqrt(discount(width, second=second) * t * sum(shift(width, second)))
    x = lambda k: sqrt(eps) * (1 + sqrt(V(k))) + (sqrt(hints / (4 * q)) * (1 + sqrt(psi_squared(k))) if hints else 0)
    return max(t * (min(2, L(k) * b) + 2 * log(1 - x(k))) for k in ks if x(k) < 1)


def checked(t, width):
    """ln(1/p) by the theorem of reject-checked.md, at the best order and cut."""
    best = 0.0
    for m in range(2, 9):
        b = sqrt(discount(width, m, t) * sum(shift(width))) * t
        for k in KS:
            x = sqrt(t * EPS) * (1 + sqrt(V(k)))
            if x < 1:
                best = max(best, min(2 * m, k * (1 + m / (k * k + m)) ** (1 / m) * b) + 2 * log(1 - x))
    return best


def reads(t, width, theta, adv):
    """ln(1/p) by Theorem 14 of reject-gap.md: a simulator that reads t, on local tests and equal pieces."""
    one, two = shift(width)
    return max(theorem_14(w, t, adv, EPS, sqrt(one + two), discount(width), (one / (TAU * N1), two / (TAU * N2))) for w in weights[theta])


refusals = lambda width: -N1 * log(1 - erfc(B / width / sqrt(2)))
weights = {theta: [weight(*z, theta) for z in WEIGHTS[theta]] for theta in (0.1, 0.5)}
kinds = [("free inputs", lambda t, w: free(t, w)),
         ("checked inputs", checked),
         ("priced leak, hints and 133 nats", lambda t, w: free(t, w, 133 * EPS, N1 + N2)),
         ("reads t, (0.1, 2^-64)", lambda t, w: reads(t, w, 0.1, 2.0 ** -64)),
         ("reads t, (0.5, 2^-128)", lambda t, w: reads(t, w, 0.5, 2.0 ** -128)),
         ("priced leak, hints alone", lambda t, w: free(t, w, EPS, N1 + N2)),
         ("the same at Q = 2^40", lambda t, w: free(t, w, EPS * 2.0 ** 24, N1 + N2, ks=cuts(3.0), q=2.0 ** 40))]


def least(bound, t):
    """ln of the least count over first widths, and that width: the falling bound meets the rising refusals there."""
    low, high = 124000, 220000
    while high - low > 1:
        mid = (low + high) // 2
        low, high = (mid, high) if bound(t, mid) > refusals(mid) else (low, mid)
    return min((max(bound(t, w), refusals(w)), w) for w in (low, high))


print("attempts at T = 9, 13, 17: at the reference width | at the best first width (the width)")
best = {}
for name, bound in kinds:
    ref = [exp(bound(t, 124000)) for t in (9, 13, 17)]
    at = [least(bound, t) for t in (9, 13, 17)]
    best[name] = ref, [exp(v) for v, _ in at]
    print(f"  {name:36s} " + " ".join(f"{x:9.4g}" for x in ref) + " | " + " ".join(f"{exp(v):9.4g} ({w})" for v, w in at))
megabytes = [x * 750 / 1e6 for x in best["free inputs"][1]]
print("at 750 B per attempt, free inputs at the best first width: " + ", ".join(f"{x:.3g} MB" for x in megabytes))
apart = {name: min((dict(kinds)[name](17, w) + refusals(w), w) for w in range(124000, 180001, 100))
         for name in ("free inputs", "priced leak, hints alone", "priced leak, hints and 133 nats")}
print("T = 17, refusals independent of the test: " + ", ".join(f"{name} {exp(v):.5g} ({w})" for name, (v, w) in apart.items()))

for name, ref, printed in [("free inputs", (66, 1500, 60000), (39, 520, 10000)), ("checked inputs", (4, 7.5, 15), (3.6, 6.3, 11)),
                           ("priced leak, hints and 133 nats", (45, 780, 22000), (28, 300, 4600))]:
    for t, x, p, y, q in zip((9, 13, 17), best[name][0], ref, best[name][1], printed):
        check(f"{name}, T = {t}: {p:g} at the reference width", x, p)
        check(f"{name}, T = {t}: {q:g} at the best first width", y, q)
for (name, _), p, q in zip(kinds[3:], (900, 30000), (350, 6000)):
    check(f"{name}, T = 17: {p} at the reference width", best[name][0][2], p)
    check(f"{name}, T = 17: about {q} at the best first width", float(f"{best[name][1][2]:.2g}"), q)
for t, x, p in zip((9, 13, 17), megabytes, (0.029, 0.39, 7.7)):
    check(f"bytes, T = {t}: {p} MB", x, p)
check("priced leak, hints alone, T = 17: 6200 at the best first width", best["priced leak, hints alone"][1][2], 6200)
check("the same at Q = 2^40: 300", best["the same at Q = 2^40"][1][2], 300)
for (name, (v, _)), p in zip(apart.items(), (46000, 25500, 17800)):
    check(f"{name}, T = 17, refusals independent of the test: {p}", exp(v), p)


def hints_refused(second):
    """ln(1/chance) that at most 55 hints suffice beside a stock c t0, with no steering."""
    p = sqrt(2 / pi) * sqrt(second ** 2 + TAU * 2 ** 26 / 12) / (2 * 261888)
    return -log(sum(comb(N2, i) * p ** i * (1 - p) ** (N2 - i) for i in range(56)))


def lasting(width, attempts=2.0 ** (36 if CONTROLS else 44)):
    """The count n that solves n = bound at the error n / attempts."""
    n, low = 500.0, [3 + i / 50 for i in range(250)]
    for _ in range(20):
        n = exp(max(free(17, width, n / attempts, ks=low), refusals(width)))
    return n


def both(eps, hints):
    """ln of the least count over both widths at T = 17, and the widths. At each first width the bound meets the refusals."""
    found = []
    for w in range(140000, 190001, 1000):
        low, high = 20000, 40000
        while high - low > 1:
            mid = (low + high) // 2
            low, high = (mid, high) if free(17, w, eps, hints, mid) > refusals(w) + hints_refused(mid) else (low, mid)
        found.append((refusals(w) + hints_refused(low), w, low))
    return min(found)


short = lasting(124000), min(lasting(w) for w in range(150000, 200000, 5000))
print(f"free inputs at T = 17 for 2^44 attempts: {short[0]:.0f} and {short[1]:.0f}")
for name, eps, hints, p in (("free inputs", EPS, 0, 5300), ("priced leak, hints alone", EPS, N1 + N2, 3500),
                            ("priced leak, hints and 133 nats", 133 * EPS, N1 + N2, 2700)):
    v, w, s = both(eps, hints)
    check(f"{name}, T = 17, both widths free: {exp(v):.0f} at ({w}, {s}), for {p}", exp(v), p)
check("2^44 attempts: 880 at the reference widths", short[0], 880)
check("2^44 attempts: 380 at the best first width", short[1], 380)

print(f"\n{count - len(failed)} of {count} checks hold")
sys.exit(0 if len(failed) == (count if CONTROLS else 0) else 1)
