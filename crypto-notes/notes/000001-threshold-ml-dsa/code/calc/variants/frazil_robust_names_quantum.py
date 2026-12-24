"""Terms of proofs/frazil-robust-names-quantum.md: names and progress of robust Frazil under quantum queries.

Run: python3 code/calc/variants/frazil_robust_names_quantum.py          (seconds)
All terms are base-2 logarithms, for one set-up and one key, with the advantages put to zero.
"""
import os
import sys
import types
from fractions import Fraction
from functools import lru_cache
from math import asin, comb, log, log2, sin, sqrt

QT = types.ModuleType("terms")      # the rules of the lift, without its tables
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "engine_quantum_terms.py")).read().split("\ncontrols()")[0], QT.__dict__)
add, root, up, DEL, LQ, q = QT.add, QT.root, QT.up, QT.DEL, QT.LQ, QT.q
P = 60392640 * q + 1
NONE, A, NB, NT = -1e9, 65, 62, 72      # attempts, batches, tags that are tested
bad = []


def check(text, ok):
    print(("ok   " if ok else "FAIL ") + text)
    if not ok:
        bad.append(text)


RINGS = add(log2(4) - 256, -11 * LQ, -6 * log2(P))                     # the sum of 1/k over the rings
CALL = add(log2(14) + RINGS, 1 - 6 * log2(P))                          # the share in the bound on forgery
PLUS = log2(29) + RINGS                                                # lucky or at a node
SHORT = add(PLUS, log2(228) - 256)                                     # with the weights omega_g zeta^i


def inner(N, f, Q, D, n, y, named=False):
    """The last term of Theorem 5 of proofs/robust-seeds-adaptive.md for Frazil, with y for the bracket."""
    s, th, T, col = add(Q, n), QT.theta(Q, D, n), log2(N), QT.col(Q, D, n)
    u, v = (D + Q) / 2 - 128, s / 2 - 128
    nct, n0 = log2(N * (N - 1)), log2(comb(N, f))
    x0 = add(1 + (D + Q + n + DEL) / 2, (s + n + DEL) / 2)
    e0 = add(1 + 2 * n + DEL, s + n + DEL, nct - 174.8, 2 * nct - 256)
    closed = 2 * add((76 + add(-11 * LQ, s + DEL)) / 2, 1 + (D + Q + log2(2 + N * (N + 2)) + s + DEL) / 2, n + (log2(N + 1) + s + DEL) / 2)
    tal = root(1 + u, add(n - 256, col, T + closed))
    a = 2 + Q - 256 + 0.01
    xk, ek = (2 + (D + a) / 2, root(1 + (D + a) / 2, 2 + n - 256 + 0.01)) if named else (2 + u + (1 + nct) / 2, add(nct + th - 255, 2 * nct - 256))
    n1, n2 = add(nct, T), add(n0, 14, log2(comb(N, 2)), T)
    x2 = add(1.5 + u, 1 + u, v + n1 / 2, v + n2 / 2, x0)
    e2 = add(2 + n - 256, s + add(n1, n2) - 256, 2 * add(n1, n2) - 256, e0, col)
    xs = [1 + (D + Q + add(-255, n + DEL)) / 2, n + (1 + s + DEL) / 2, 1 + u, 1 + u, v + 11.5, 1 + (D + Q + T + n + DEL) / 2, v]
    es = [76 + add(-256, -256, -11 * LQ), n - 255, n + 1 - 256, s + 23 - 256, 46 - 256, T + 2 * n + DEL, tal, s - 256]
    return root(x0, add(e0, ek, root(add(xk, x2, *xs), add(e2, *es, y))))


luck = lambda share, Q, D, n: QT.luck([share], QT.W, QT.NU, Q, D, n, QT.NS)


def forgery(N, f, Q, D, n, named=False):
    s, th = add(Q, n), QT.theta(Q, D, n)
    sw = s + A + add(DEL, -627)
    known = luck(log2(sum(comb(N, j) for j in range(f + 1))) - 319, Q, D, n)
    y = add(known, n + DEL, A - 370, 66 - 160)
    return add(luck(CALL, Q, D, n), inner(N, f, Q, D, n, add(QT.col(Q, D, n), th + DEL, 0.01 + add(-216, root((1 + sw) / 2, add(y, 1 + sw)))), named))


theta1 = lambda Q, D1, nt: (2 * sqrt(D1 * Q) + sqrt(Q + nt + 2 * (1 + 2 * sqrt(D1)) * sqrt(Q * nt))) ** 2      # Theta_1, on plain numbers
window = lambda t, Q, D1, nt: -8 * t + log2(theta1(2.0 ** Q, 2.0 ** D1, 2.0 ** nt))
tags = lambda t, Q, D, D1, n: min(-8 * t + QT.theta(Q, D, n), window(t, Q, D1, n))      # Lemma 3, where all queries and calls may lie under the label of tags


def sums(Q, n):
    v2 = add(Q, n) - 256
    return root((1 + v2) / 2, add(1 + v2, 1 + n - 256, n - 11 * LQ))


def first(N, f, Q, D, n, share=PLUS, named=False):
    return add(luck(share, Q, D, n), inner(N, f, Q, D, n, NONE, named))


def second(N, f, Q, D, n, t, D1, share=PLUS, named=False):
    return add(luck(share, Q, D, n), inner(N, f, Q, D, n, add(tags(t, Q, D, D1, n), sums(Q, n)), named))


def sharp(Q, n, events):
    s = add(Q, n)
    v = s / 2 - 128
    x = add(log2(1 + sqrt(2)) + v, 3 + (s + n + DEL) / 2, 3 + s + (n + DEL) / 2)
    e = add(log2(3) + 2 * v, log2(3) + n - 256, 3 + add(s, n) + n + DEL, 3 + 2 * s + add(s, n) + DEL, -240, -256, NB - 320, A - 129, log2(events) - 64)
    return x, e


def xsharp(N, f, Q, D, n, t, D1, **k):
    return add((1 + second(N, f, Q, D, n, t, D1, **k)) / 2, sharp(Q, n, f)[0])


SIZES = ((4, 1), (7, 2), (13, 4), (25, 8))
print("1. Controls")
got = [up(forgery(N, f, 128, 64, 100, x)) for x in (False, True) for N, f in ((4, 1), (13, 4), (25, 8))]
check("with the bracket on forgery the rule returns Table 2 of the adaptive file: %s" % got, got == ["-53.1", "-50.8", "-49.1", "-53.8", "-53.8", "-53.8"])
check("shares of a call: forgery %.2f, lucky or at a node %.2f, with the shorter weights %.2f" % (CALL, PLUS, SHORT), CALL < PLUS < SHORT < -246.5)

print("\n2. Theorems 1 to 3 at Q = 2^128, n = 2^100, tags of 32 bytes: N; f | Theorem 1; Theorem 2; x# | with named inputs | with the shorter weights | with both")
for D in (64, 40):
    for N, f in SIZES:
        row = lambda **k: "%s; %s; %s" % (up(first(N, f, 128, D, 100, **k)), up(second(N, f, 128, D, 100, 32, D, **k)), up(xsharp(N, f, 128, D, 100, 32, D, **k)))
        print("   D = 2^%d, %d; %d | %s | %s | %s | %s" % (D, N, f, row(), row(named=True), row(share=SHORT), row(share=SHORT, named=True)))
x, e = sharp(128, 100, 8)
print("   parts among 25 at D = 2^64: luck %s, with the shorter weights %s, tags %s, sums %s, the writes and extraction in x# %s, e# %s, extraction %s and %s" % (
    up(luck(PLUS, 128, 64, 100)), up(luck(SHORT, 128, 64, 100)), up(tags(32, 128, 64, 64, 100)), up(sums(128, 100)), up(x), up(e), up(131 + (100 + DEL) / 2), up(3 + 384 + DEL)))
rest = lambda N, f, D, named: inner(N, f, 128, D, 100, add(tags(32, 128, D, D, 100), sums(128, 100)), named)
print("   at D = 2^64 luck has %.2f, and all other terms have %s, or %.2f with named inputs" % (
    luck(PLUS, 128, 64, 100), ", ".join("%.2f" % rest(N, f, 64, False) for N, f in SIZES), max(rest(N, f, 64, True) for N, f in SIZES)))
check("luck leads among four and with named inputs, and the other terms from seven holders on",
      all((luck(PLUS, 128, D, 100) > rest(N, f, D, x)) == (x or N == 4) for D in (64, 40) for N, f in SIZES for x in (False, True)))
over = lambda share, named, base: max(second(N, f, 128, D, 100, 32, D, share, named) - base(N, f, D, named) for D in (64, 40) for N, f in SIZES)
below = (lambda N, f, D, x: forgery(N, f, 128, D, 100, x), lambda N, f, D, x: second(N, f, 128, D, 100, 32, D, PLUS, x), lambda N, f, D, x: first(N, f, 128, D, 100, PLUS, x))
print("   Theorem 2 above the bound on forgery: %.2f; named %.2f; with the shorter weights %.2f; named %.2f" % tuple(over(h, x, below[0]) for h in (PLUS, SHORT) for x in (False, True)))
check("the shorter weights add up to %.2f, and Theorem 2 lies within %.2f of Theorem 1" % (max(over(SHORT, x, below[1]) for x in (False, True)), max(over(PLUS, x, below[2]) for x in (False, True))),
      max(over(SHORT, x, below[1]) for x in (False, True)) < 0.6 and max(over(PLUS, x, below[2]) for x in (False, True)) < 0.1)

mean = lambda w, k, xs: (sqrt(w + 2.0 ** (k + e)) + 2.0 ** (xs + k / 2)) ** 2
check("the mean of min(nu_b, 2^30) among 25, with one of 36 audited: %.2f" % mean(280, 30, xsharp(25, 8, 128, 64, 100, 32, 64)), mean(280, 30, xsharp(25, 8, 128, 64, 100, 32, 64)) < 280.1)

print("\n3. beta Theta_1 at n_t = Q' + 2^72: Q' | 16 bytes at D1 = 2^10, 2^20, 2^30, 2^40 | 24 bytes | 32 bytes")
show = lambda x: "void" if x >= 0 else up(x)
for Q in (64, 80, 96, 128):
    print("   2^%d | %s | %s | %s" % (Q, *[", ".join(show(window(t, Q, x, add(Q, NT))) for x in (10, 20, 30, 40)) for t in (16, 24, 32)]))
void = lambda D1: next(Q / 10 for Q in range(400, 1400) if tags(16, Q / 10, Q / 10, min(D1, Q / 10), add(Q / 10, NT)) >= 0)
print("   16 bytes: void from Q' = 2^%.1f at D1 = Q', and from 2^%.1f, 2^%.1f, 2^%.1f, 2^%.1f at D1 = 2^10, 2^20, 2^30, 2^40" % tuple(void(x) for x in (128, 10, 20, 30, 40)))
print("   Theorem 2 among 25 with 16 bytes, n = 2^80, D = 2^64, D1 = 2^20, Q' = Q, n_t = n: " + ", ".join("Q = 2^%d: %s" % (Q, show(second(25, 8, Q, 64, 80, 16, 20, share=SHORT))) for Q in (64, 80, 96)))

check("with no query in superposition Theta_1 is the number of classical calls", abs(theta1(0, 0, 1000) - 1000) < 1e-9)

# Grover's search inside one round, on k addresses side by side and with c classical calls at each, against Lemma 3
worst = 0
for bits in (8, 12):
    beta, M = 2.0 ** -bits, 2 ** (bits + 4)
    mass = [comb(M, j) * beta ** j * (1 - beta) ** (M - j) for j in range(80)]
    for D1 in (1, 2, 4, 8, 16):
        one = sum(m * sin((2 * D1 + 1) * asin(sqrt(j / M))) ** 2 for j, m in enumerate(mass))
        for k in (1, 2, 4):
            for c in (0, 10, 100):
                worst = max(worst, k * (1 - (1 - one) * (1 - beta) ** c) / (beta * theta1(k * D1, D1, k * (c + 1))))
check("Grover's search in one round reaches up to %.2f of the bound of Lemma 3" % worst, 0.5 < worst <= 1)

print("\n4. Bent attempts: the best strategy against the tail of Theorem 3 (i)")


def best(b, a, events, w):
    miss = [Fraction(comb(b - m, a), comb(b, a)) for m in range(b - a + 1)]

    @lru_cache(None)
    def value(left, c):
        if left <= 0:
            return Fraction(1)
        return Fraction(0) if c == 0 else max(miss[m] * value(left - m, c) + (1 - miss[m]) * value(left, c - 1) for m in range(1, b - a + 1))
    for x in range(1, w + 1):
        value(x, events)
    return value(w, events)


tail = lambda b, a, events, w: sum(comb(w + events - 1, j) * Fraction(a, b) ** j * Fraction(b - a, b) ** (w + events - 1 - j) for j in range(events))
cases = [(b, a, c, w) for b, a in ((4, 1), (12, 1), (12, 2), (36, 1), (36, 4)) for c in (1, 2, 4) for w in (1, 5, 40, 120)]
check("on %d cases the best strategy stays at or under the tail, and meets it" % len(cases), all(best(*x) == tail(*x) for x in cases))
check("control: with one event fewer in the tail the best strategy passes it", best(12, 1, 2, 40) > tail(12, 1, 1, 40))
for a in (1, 2, 4):
    at = lambda k: next(w for w in range(1, 6000) if tail(36, a, 8, w) < Fraction(1, 2 ** k))
    print("   8 events, %d of 36 audited: mean %d; y_k under 2^-10, 2^-20, 2^-40 from k = %d, %d, %d" % (a, 8 * (36 - a) // a, at(10) - 1, at(20) - 1, at(40) - 1))

print("\n5. Loads")
ch = log2(comb(256, 49)) + 49
check("2^%.1f challenges, each within 1 +- 2^-60 of its share, with 2^%.1f nats against %.0f" % (ch, 384 - ch - 120 - log2(3), (ch + 257) * log(2)), 2 ** (384 - ch - 120) / 3 > (ch + 257) * log(2))
check("on batches of under 2^14 rounds a witness for the weights of a dispute holds at most %d entries, under 2^20" % (33 * 2 ** 14 + 36), 33 * 2 ** 14 + 36 < QT.W)

print("\n6. The specification, among 25 at Q = 2^128: the keys of the coordinator, for 2^62 batches and 2^30 processes")
for D in (64, 40):
    s, u, th = add(128, 100), (D + 128) / 2 - 128, QT.theta(128, D, 100)
    xc, ec = add(2 + u, (s + NB - 256) / 2, (s + 30 - 256) / 2), add(101, s + NB, s + 30, 2 * NB, 60) - 256
    print("   D = 2^%d: the pair (x_c, e_c) comes to %s; if all keys of batches stayed hidden for good, %s" % (D, up(root(xc, ec)), show(NB + th - 256)))
print("   the keys of 2^62 batches put 2^%.1f into x#" % ((add(128, 100) + NB - 256) / 2))
check("the load of coins of accounts: 2^%.0f nats against tests of under 2^27 bits" % (512 - 256 - 12 - log2(3)), 512 - 256 - 12 - log2(3) > 27 > 18 + log2(6 * 49))
spec = log2(14) + add(-256, -11 * LQ, -6 * log2(P))
check("shares: an account %.2f, under -247.9; a firm batch with nodes %.2f, under %.2f" % (log2(1.02 * 257) - 256, log2(1.02 * 58) - 256, spec), log2(1.02 * 257) - 256 < -247.9 and log2(1.02 * 58) - 256 < spec)
print("   all terms but tags at Q = 2^80, D = 2^64, n = 2^80: %s" % up(first(25, 8, 80, 64, 80, SHORT)))
print("%d checks failed" % len(bad))
sys.exit(bool(bad))
