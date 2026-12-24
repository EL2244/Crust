# Counts behind proofs/gyre-async.md: the overlaps of echo sets, the soundness rate of a dealing,
# the count for statistical binding of the share commitment, and the rate under adaptive corruption.
# Run: python3 calc/gyre/async_counts.py
from math import comb, log2

Q = 8380417

def ext_degree(t, a):
    return 12 if t + a <= 38 else 16

def sizes():
    for n in range(3, 129):
        for f in range(1, n):
            for t in range(2 * f + 1, n + 1):
                a = min(f, n - t)
                for m in range(t, t + a + 1):
                    yield n, f, t, a, m

count = 0
overlap_ok = True
degree_ok = True
overlap_control_fails = 0
degree_control_fails = 0
best = (-1e9, None)
best12 = (-1e9, None)
best_adaptive = (-1e9, None)
for n, f, t, a, m in sizes():
    count += 1
    d = f + a
    if not (2 * t - m >= f + 1):
        overlap_ok = False
    if not (t >= d + 1):
        degree_ok = False
    # Control: one more member than allowed breaks the overlap for some sizes.
    if 2 * t - (m + 1) < f + 1:
        overlap_control_fails += 1
    # Control: one degree more breaks the second count for some sizes.
    if t < d + 2:
        degree_control_fails += 1
    e = ext_degree(t, a)
    rate = log2(28) + 2 * log2(t + a) + log2(comb(d + 1, a)) - e * log2(Q)
    if rate > best[0]:
        best = (rate, (n, f, t, m, e))
    rate12 = log2(28) + 2 * log2(t + a) + log2(comb(d + 1, a)) - 12 * log2(Q)
    if rate12 > best12[0]:
        best12 = (rate12, (n, f, t, m))
    adaptive = log2(29) + 2 * log2(m) + log2(comb(m - 1, f + 1)) - e * log2(Q)
    if adaptive > best_adaptive[0]:
        best_adaptive = (adaptive, (n, f, t, m, e))

print("sizes (N, f, T, M):", count)
print("2T - M >= f + 1 on all sizes:", overlap_ok, "; sizes where one member more breaks it:", overlap_control_fails)
print("T >= f + a + 1 on all sizes:", degree_ok, "; sizes where one degree more breaks it:", degree_control_fails)
print("largest log2 of the soundness rate: %.2f at (N, f, T, M, e) = %s" % best)
print("control, e = 12 for all: %.2f at %s" % best12)
print("largest log2 of the adaptive rate 29 M^2 C(M - 1, f + 1) q^-e: %.2f at %s" % best_adaptive)

# Statistical binding: sum over s <= 44 of C(256, s) (2^14 / q)^(256 - s).
terms = [log2(comb(256, s)) + (256 - s) * (14 - log2(Q)) for s in range(45)]
top = max(terms)
total = top + log2(sum(2 ** (x - top) for x in terms))
print("log2 of the binding count: %.2f" % total)
