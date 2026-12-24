"""Numbers of proofs/lower-bounds/reject-talk.md: plain protocols on local Gaussian nonces, with and without calls.

Run:  python3 reject_talk.py              prints the figures and checks each against the text
      python3 reject_talk.py --controls   changes the error, the verifier's bound and the levels; each check must then fail
"""
import sys
from math import comb, erfc, exp, lgamma, log, pi, sqrt

import numpy as np

CONTROLS = "--controls" in sys.argv
T, N1, N2, TAU = 17, 1280, 1536, 49
B, EPS = (560000, 2.0 ** -56) if CONTROLS else (524091, 2.0 ** -64)
BUDGET = (400000 if CONTROLS else 100000) // 750          # attempts that the yardstick allows
failed, count = [], 0


def check(name, holds, shown):
    global count
    count += 1
    print(("ok   " if holds else "FAIL ") + name + ": " + shown)
    if not holds:
        failed.append(name)


def at_least(name, x, printed):
    check(name, printed <= x < 1.05 * printed, f"{x:.5g}")


def about(name, x, printed):
    check(name, abs(x / printed - 1) < 0.02, f"{x:.5g}")


# The bound. Hard pairs, widths and the verifier's refusals are those of bounds/reject-widths.py.
curve = [(1, 11.2), (1.41, 6.3), (2, 3.7), (2.58, 2.57), (4, 1.63), (8, 0.83), (16, 0.455)]
pts = [(exp(log(p[0]) * (1 - u / 50) + log(q[0]) * u / 50), exp(log(p[1]) * (1 - u / 50) + log(q[1]) * u / 50))
       for p, q in zip(curve, curve[1:]) for u in range(51)]
cuts = [(k + k / (k * k + 2), sqrt(EPS) * (1 + sqrt((k + 1 / k) * sqrt(2 * pi) * exp(k * k / 2)))) for k in (6 + i / 100 for i in range(330))]


def shift(first, second):
    return min(((TAU * N1 * r1 ** 2 / first ** 2, TAU * N2 * r2 ** 2 / second ** 2) for r2, r1 in pts), key=sum)


def bound(size, parts, first=124000, second=24500, errors=None, run=False):
    """ln(1/p) by Corollary 3 for a set of this size whose pieces each hold 1/parts of the variance; Theorem 1 at size = parts.
    Corollary 4 counts the errors of all signers. With run, the logarithm of the least mean length of a run that talks
    across attempts and stops at its first pass."""
    one, two = shift(first, second)
    w = one / (one + two), two / (one + two)
    gamma = (1 - 2 * TAU * w[0] / 5 / 256) ** w[0] * (1 - 2 * TAU * w[1] / 6 / 256) ** w[1]
    b = sqrt(gamma * parts * (one + two))
    errors = errors or size
    return max(size * (min(2, level * b) + log(1 - x)) + (1 + run) * log(1 - errors * x) - run * log(2) for level, x in cuts if errors * x < 1)


def refused(first, second=None):
    """ln(1/chance) that the verifier takes z, and with a second width that 55 hints suffice, with no steering."""
    out = -N1 * log(1 - erfc(B / first / sqrt(2)))
    if second:
        p = sqrt(2 / pi) * sqrt(second ** 2 + TAU * 2 ** 26 / 12) / (2 * 261888)
        out -= log(sum(comb(N2, i) * p ** i * (1 - p) ** (N2 - i) for i in range(56)))
    return out


def best_first(size, parts=T):
    low, high = 110000, 220000
    while high - low > 1:
        mid = (low + high) // 2
        low, high = (mid, high) if bound(size, parts, mid) > refused(mid) else (low, mid)
    return exp(min(max(bound(size, parts, w), refused(w)) for w in (low, high)))


def best_both(size, parts=T, run=False):
    value = lambda w, s: (max(bound(size, parts, w, s, run=run), refused(w, s)), w, s)
    _, w0, s0 = min(value(w, s) for w in range(120000, 190000, 4000) for s in range(22000, 35000, 500))
    return exp(min(value(w, s) for w in range(w0 - 4000, w0 + 4001, 500) for s in range(s0 - 500, s0 + 501, 50))[0])


def edges(n, a):
    """The fewest edges of a graph on n points with no independent set above a: a disjoint cliques (Turan's theorem)."""
    q, r = divmod(n, a)
    return r * comb(q + 1, 2) + (a - r) * comb(q, 2)


print("Theorem 1")
for t, printed in ((9, 66), (13, 1500), (17, 60000)):
    at_least(f"T = {t}: at least {printed} attempts", exp(bound(t, t)), printed)
at_least("T = 17 at the best first width: 10,000", best_first(T), 10000)
both = best_both(T)
at_least("T = 17 with both widths free: 5,300", both, 5300)
about("at 750 bytes each: about 4 MB", both * 750 / 1e6, 4)
at_least("a run that talks across attempts and stops at its first pass, T = 17: 26,000", exp(bound(T, T, run=True)), 26000)
run_free = best_both(T, run=True)
at_least("the same with both widths free: 2,700", run_free, 2700)
at_least("kept pieces, one used up in each attempt: 1,500 pieces per signer", exp(bound(T, T, run=True)) / T, 1500)
check("at 750 bytes each: 1.1 MB", 1.1 <= exp(bound(T, T, run=True)) / T * 750 / 1e6 < 1.2, f"{exp(bound(T, T, run=True)) / T * 750 / 1e6:.3f}")
at_least("the same with both widths free: 160 pieces", run_free / T, 160)
at_least("at 750 bytes each: 120 kB", run_free / T * 750 / 1e3, 120)

print("Corollary 3 at T = 17, equal pieces")
rows = {a: (exp(bound(a, T)), best_first(a), best_both(a)) for a in (7, 8, 9)}
for a, row in rows.items():
    print(f"     |I| = {a}: {row[0]:.0f} at the reference widths, {row[1]:.0f} at the best first width, {row[2]:.0f} with both free")
check("each signer of I costs a factor 1.91", f"{exp(bound(T, T) / T):.2f}" == "1.91", f"{exp(bound(T, T) / T):.4f}")
largest = [max(a for a in range(1, T + 1) if exp(bound(a, T)) <= BUDGET), max(a for a in range(1, 13) if min(best_first(a), best_both(a)) <= BUDGET)]
check("133 attempts allow |I| = 7, and 8 at the best widths", [BUDGET] + largest == [133, 7, 8], f"{BUDGET}, {largest}")
check("so at least 13 edges, and 10", [edges(T, a) for a in largest] == [13, 10], str([edges(T, a) for a in largest]))
at_least("one fixed edge, |I| = 16: 31,500", exp(bound(16, T)), 31500)
at_least("eight fixed pairs, |I| = 9: 340", rows[9][0], 340)
free = [max(a for a in range(8, 15) if exp(bound(a, a)) <= BUDGET), max(a for a in range(8, 15) if min(best_first(a, a), best_both(a, a)) <= BUDGET)]
check("on any split |I| = 9, and 10 at the best widths", free == [9, 10], str(free))
check("so at least 8 edges, and 7", [edges(T, a) for a in free] == [8, 7], str([edges(T, a) for a in free]))
runs = [max(a for a in range(1, T + 1) if exp(bound(a, parts or a, run=True)) <= BUDGET) for parts in (T, 0)]
check("for runs that stop at their first pass |I| = 8 on equal pieces and 10 on any split", runs == [8, 10], str(runs))

print("Corollary 4 at T = 17, equal pieces: k calls of two signers leave out k of eight fixed pairs")
chosen = [exp(bound(T - 2 * k, T, errors=T)) / comb(8, k) for k in (1, 2, 3)]
at_least("one call: 2,000", chosen[0], 2000)
at_least("two calls: 155", chosen[1], 155)
check("three calls fall under the 133 attempts, and two do not", chosen[2] < BUDGET < chosen[1], f"{chosen[2]:.0f}")
split = [exp(bound(T - 2 * k, T - 2 * k, errors=T)) / comb(8, k) for k in (1, 2)]
at_least("on any split, one call: 1,100", split[0], 1100)
at_least("on any split, two calls: 52", split[1], 52)

# Protocols. The challenge has a flat spectrum, pieces are equal and key parts have deviations 6.3 and 1.41. Given the squared
# length s of a shift, the logarithm of the ratio R of the key-free density to the true one is normal with mean -s/2 and variance s.
one, two = (T * x for x in shift(124000, 24500))
nodes = np.linspace(-9, 9, 73)
chi = lambda d: (d + nodes * sqrt(2 * d), np.exp((d / 2 - 1) * np.log(d + nodes * sqrt(2 * d)) - (d + nodes * sqrt(2 * d)) / 2 - d / 2 * log(2) - lgamma(d / 2)))
(x1, w1), (x2, w2) = chi(N1), chi(N2)
lengths = (one / N1 * x1[:, None] + two / N2 * x2[None, :]).ravel()
weights = np.outer(w1 / w1.sum(), w2 / w2.sum()).ravel()
step = 0.0015
logs = np.arange(-0.8, 1.15, step) + step / 2
R = np.exp(logs)


def mass(lengths, weights):
    return np.array([weights @ (np.exp(-(v + lengths / 2) ** 2 / (2 * lengths)) / np.sqrt(2 * pi * lengths)) for v in logs]) * step


def cut_error(m, g):
    """The error of a signer that keeps with chance min(1, gR), simulated at the level g."""
    return m @ np.maximum(0, np.sqrt(g * R) - 1) ** 2


def call_error(m, g, h):
    """The error for one of two signers that did not keep at level g and pass together at level h."""
    left, aim = np.maximum(0, 1 - g * R), h * np.outer(R, R)
    gap = np.sqrt(aim) - np.sqrt(np.minimum(np.outer(left, left), aim))
    return (m @ gap ** 2) @ (m * (left > 0))


def largest_level(error, low, high):
    for _ in range(24):
        mid = sqrt(low * high)
        low, high = (mid, high) if error(mid) <= 1 else (low, mid)
    return low


def one_call(m, g, h, late):
    """Attempts, and the largest error over EPS p. The first two signers that do not keep run one call; later ones cut."""
    e = cut_error(m, g) / g, call_error(m, g, h) / h, cut_error(m, late) / late
    runs = {(i, j): g ** (j - 2) * h * late ** (T - j) for j in range(2, T + 1) for i in range(1, j)}
    p = g ** T + sum(runs.values())
    worst = max(g ** T * e[0] + sum(w * e[1 if k in ij else 0 if k < ij[1] else 2] for ij, w in runs.items()) for k in range(1, T + 1))
    return 1 / p, worst / (EPS0 * p)


def all_paired(m, g, h, odd):
    """The same when all signers that do not keep are paired in turn, and an odd one out gets a second cut of its own."""
    lone = m @ (np.sqrt(odd * R) - np.sqrt(np.minimum(np.maximum(0, 1 - g * R), odd * R))) ** 2 / odd
    e = cut_error(m, g) / g, call_error(m, g, h) / h
    runs = [g ** (T - n) * h ** (n // 2) * odd ** (n % 2) for n in range(T + 1)]          # n signers do not keep
    p = sum(comb(T, n) * w for n, w in enumerate(runs))
    last = lambda k, n: comb(k - 1, n - 1) if n % 2 else 0                                # signer k is the odd one out
    worst = max(sum(w * (comb(T - 1, n) * e[0] + ((comb(T - 1, n - 1) - last(k, n)) * e[1] + last(k, n) * lone if n else 0))
                    for n, w in enumerate(runs)) for k in range(1, T + 1))
    return 1 / p, worst / (EPS0 * p)


EPS0, lift = 2.0 ** -64, 1.04 if CONTROLS else 1.0           # the controls lift each level, so that the error passes its bound
flat, fixed = mass(lengths, weights), mass(np.array([one + two]), np.array([1.0]))
print("Protocols at T = 17 and error 2^-64")
local = lambda m: largest_level(lambda g: cut_error(m, g) / g / EPS0, 0.3, 0.7) * lift
about("the local cut on shifts of one length returns the 84,000 of reject-gauss.md", local(fixed) ** -T, 84000)
about("the local cut on a flat spectrum: about 90,000", local(flat) ** -T, 90000)
kept = sum(local(flat) ** (k - T) for k in range(T)) / T          # the signer at place k + 1 tests only after k others have kept
about("tests in turn on kept pieces: about 10,800 pieces per signer", kept, 10800)
about("at 750 bytes each: about 8 MB", kept * 750 / 1e6, 8)
# A signer keeps with chance g - lack, where lack reads the length of its shift. One bit errs by lack^2 / (4 g (1 - g)).
g, above = local(flat), np.vectorize(lambda a: erfc(a / sqrt(2)) / 2)
lack = g * above((-log(g) - lengths / 2) / np.sqrt(lengths)) - above((-log(g) + lengths / 2) / np.sqrt(lengths))
bits = [log(weights @ lack ** 2, 2) / 2, log(g ** -T * (weights @ lack ** 2) / (4 * g * (1 - g)), 2)]
check("a signer keeps with a chance about 2^-57 under g, and all its bits add about 2^-97", [round(b) for b in bits] == [-57, -97], f"2^{bits[0]:.1f}, 2^{bits[1]:.1f}")
attempts, error = one_call(flat, 0.435 * lift, 0.028 * lift, 0.51 * lift)
check("one call, chosen by the transcript: about 25,000 attempts, at an error under 2^-64", abs(attempts / 25000 - 1) < 0.02 and error <= 1, f"{attempts:.0f}, error {error:.3f} of its bound")
attempts, error = all_paired(flat, 0.045 * lift, 0.329 * lift, 0.465 * lift)
check("all such signers paired: about 3,900 attempts, at an error under 2^-64", abs(attempts / 3900 - 1) < 0.02 and error <= 1, f"{attempts:.0f}, error {error:.3f} of its bound")
pair = largest_level(lambda h: call_error(flat, 1e-9, h) / h / EPS0, 0.2, 0.6) * lift
about("one fixed pair and fifteen cuts: about 61,000", 1 / (pair * local(flat) ** 15), 61000)
about("eight fixed pairs and one cut: about 4,200", 1 / (pair ** 8 * local(flat)), 4200)


def joint(k):
    """The level of one joint cut on the ratios of k signers, from the closed form of its error."""
    (a, u), (b, v) = chi(k * N1), chi(k * N2)
    s, w = (one / N1 * a[:, None] + two / N2 * b[None, :]).ravel(), np.outer(u / u.sum(), v / v.sum()).ravel()
    error = lambda h: w @ (h * above((-log(h) - s / 2) / np.sqrt(s)) - 2 * sqrt(h) * np.exp(-s / 8) * above(-log(h) / np.sqrt(s))
                           + above((-log(h) + s / 2) / np.sqrt(s))) / h / EPS0
    return largest_level(error, 0.01, 0.9) * lift


about("the closed form returns the count for eight fixed pairs", 1 / (joint(2) ** 8 * joint(1)), 4200)
about("joint cuts on three triples and four pairs (13 edges): about 1,600", 1 / (joint(3) ** 3 * joint(2) ** 4), 1600)
about("one call among 11 signers and six cuts: about 570", 1 / (joint(11) * joint(1) ** 6), 570)
# Calls that hold a piece show one response for their pair. With two key parts on 2/17 of the variance the shift is that of a
# single signer. With one key part on 1/9 of the variance its squared length is 9/17 of that.
about("eight calls that hold the pieces of their pairs: about 420", local(flat) ** -9, 420)
about("eight calls that also hold one key part each: about 77", local(mass(lengths * 9 / T, weights)) ** -9, 77)

# Two signers choose in turn among eight pairs of challenges +c, -c with orthogonal shifts. Lengths are rounded up to 40 values.
tops = np.linspace(lengths.min(), lengths.max(), 41)[1:]
share = np.bincount(np.searchsorted(tops, lengths).clip(0, 39), weights, 40)
tail = np.vectorize(lambda a: erfc(a / sqrt(2)) / 2)


def short(total):
    return np.maximum(0, 1 - total ** -0.5) ** 2


def sign_error(g):
    """Error per pass of the signer that names the sign, each with chance g R, scaled down if the two pass 1."""
    a = np.arange(0, 14, 0.002) + 0.001
    mean = lambda s: np.cosh(sqrt(s) * a) * exp(-s / 2)
    return sum(w * (2 * np.exp(-a * a / 2) / sqrt(2 * pi) * 0.002) @ (mean(s) * short(2 * g * mean(s))) for s, w in zip(tops, share))


def pair_error(g, pairs=8, h=0.002):
    """A bound on it for the signer that names the pair, each with chance g times the larger ratio, rounded up to steps of h."""
    out, above = 0, np.arange(0, 2.2, h)
    for s, w in zip(tops, share):
        one_max = 2 * (tail(np.log(above * exp(s / 2) + 1) / sqrt(s)) - tail(np.log((above + h) * exp(s / 2) + 1) / sqrt(s)))
        law = one_max
        for _ in range(pairs - 1):
            law = np.convolve(law, one_max)[:3000]
        total = pairs * exp(-s / 2) + (np.arange(len(law)) + pairs) * h
        out += w * law @ (total / pairs * short(g * total))
    return out


first, second = 0.777 * lift, 0.814 * lift
errors = pair_error(first / 8) / EPS0, sign_error(second / 2) / EPS0
check("two choosers among 16 challenges gain 2.4, where one gains at most 1.96, at errors under 2^-64",
      f"{first * second / local(flat) ** 2:.1f} {1 / local(flat):.2f}" == "2.4 1.96" and max(errors) <= 1,
      f"{first * second / local(flat) ** 2:.3f}, {1 / local(flat):.3f}, errors {errors[0]:.2f} and {errors[1]:.2f} of their bound")

print(f"\n{count - len(failed)} of {count} checks hold")
sys.exit(0 if len(failed) == (count if CONTROLS else 0) else 1)
