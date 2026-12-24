"""Terms of proofs/frazil-large-quantum-specified.md: the quantum bound for Frazil for large groups as specified.

Run:  python3 frazil_large_quantum_specified.py        (seconds)
All terms are base-2 logarithms. Advantages are put to zero, or priced as a search for 32 bytes.
"""
import sys
from functools import lru_cache
from math import ceil, comb, log, log2, sqrt
from pathlib import Path

HERE, q, bad = Path(__file__).resolve().parent, 8380417, []
sys.setrecursionlimit(10 ** 5)
QT = {}
exec((HERE / "engine_quantum_terms.py").read_text().split("\ndef controls():")[0], QT)
add, root, col, theta, hc, c_d, DEL = (QT[k] for k in ("add", "root", "col", "theta", "hc", "c_d", "DEL"))
LQ, NONE = log2(q), -1e9
Q, n, NB, QTEST, QA = 128, 100, 64, 76, 65          # queries, classical calls, batches, tests, attempts
ROWS = ((5, 7, 2, 2), (9, 13, 4, 3), (17, 25, 8, 5), (34, 50, 16, 9), (67, 100, 33, 17))      # T, N, f, slots


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


@lru_cache(None)
def johnson(m, h, u):
    """Johnson's bound on sets of u among m of which each two differ in h members or more."""
    u = min(u, m - u)
    if u <= h:
        return 1 if u < h else m // h
    den = u * u - u * m + h * m
    return min(comb(m, u), h * m // den if den > 0 else comb(m, u), m * johnson(m - 1, h, u - 1) // u, m * johnson(m - 1, h, u) // (m - u))


def counts(M, f, k):
    """n_F and the bound on n_sys for M preparers on k slots."""
    d = f + k - 1
    return log2(comb(M, d + 2)) - log2(comb(max(M - f, d + 2) - 1, d + 1)), log2(johnson(M, M - f - d, f))


def worst(T, N, f, k0):
    """The greatest n_F and n_sys over all parts that the proof admits."""
    parts = [counts(M, f, k) for M in range(T, N + 1) for k in range(1, k0 + 1) if M >= 2 * (f + k - 1) + 1]
    return max(a for a, _ in parts), max(b for _, b in parts)


def ring(more):
    """Bits of a binary check ring on points of eight bits, and the degree over F_q, for 'more' bits over the printed size."""
    return -(-(256 + ceil(more)) // 8) * 8, 11 + ceil(more / LQ)


def terms(N, f, D, nF=0, L=0, adaptive=False, wide=False, priced=False, named=False, runs=0, three=None, nb=NB, n=n, qt=QTEST, old=False, parts=False):
    """All oracle terms of Theorem 1 for one key. runs: log2 R; three: log2 R', or None with no keys of three.
    old: the counts of Table 3 on adaptive corruption (a link, four rings, drawn own streams, masses summed)."""
    s, th, u, m = add(Q, n), theta(Q, D, n), (D + Q) / 2 - 128, log2(N)
    v, nct = s / 2 - 128, runs + log2(N * (N - 1))
    H = lambda e: hc(e, QT["W"], QT["NU"], Q, D, n)
    (a, b), (c, d) = (ring(L), ring(nF)) if wide else (ring(0), ring(0))
    rows = add(log2(3 if old else 2) - a, -b * LQ)
    if old:
        om = add(nb + m - 256, 1 + L - a)
        games = (H(1 + nF + add(log2(3) - c, -d * LQ)), H(log2(14) + L + rows), H(L + 1 - a))
    else:
        om = m - 256
        games = (H(nF + max(-c, -d * LQ)), H(log2(1.02) + max(-300, log2(14) + L + rows)), H(-263))
    luck = root((s + om) / 2, add(*games, 2 * n + DEL, add(n, s) + om))          # at most n salts
    circ = add(qt - 256, nb + add(L, log2(f + 2)) + rows, -256, L + add(-9 * LQ, 66 - a) if old else n - 256)          # n: draws of zero bytes
    xl, el = add(1 + (D + Q + add(-255, n + DEL)) / 2, n + (1 + s + DEL) / 2), add(n - 255, 1 + 2 * n + DEL, s + n + DEL)
    sw = s + (QA + add(-256, -627) if old else add(-256, QA - 627))
    B = add(col(Q, D, n), th + DEL, log2((1 + 2 ** -13) / 0.98) + N * 2.0 ** (QA - 88.4) / log(2) + add(-216, root((1 + sw) / 2, add(n - 256, QA - 370, 1 + QA - 166, 1 + sw))))
    x0, e0 = add(1 + (D + Q + n + DEL) / 2, (s + n + DEL) / 2), add(1 + 2 * n + DEL, s + n + DEL, nct - 174.8, 2 * nct - 256)
    kem, r2, r3 = nct + (2 + 2 * u if priced else NONE), 2.0 ** (runs + 1), 2.0 ** (three or 0)
    if not adaptive:
        keys = log2(5 if old else 1 + r2 + r3) + th - 256
        rest = add(luck, circ, keys, m + QA + th - 384 if old else n + th + DEL, el, col(Q, D, n), add(log2(5) + n, 2 * nct) - 256, B)
        xk = add(2 + u, 1.5 + nct + v)
        if parts:
            return luck, keys, 2 * xk, 2 * xl, s + om + 2, 3 + sw
        return root(x0, add(e0, kem, root(xl, add(rest, 1 + th - 256)) if named else root(add(xk, xl), rest)))
    A = 2 + Q - 256 + 0.01
    if named:
        xk, ek = add(log2(c_d(D)) + kem / 2, 2 + (D + A) / 2), add(1 + kem, root(1 + (D + A) / 2, 2 + n - 256 + 0.01))
    else:
        xk, ek = add(log2(c_d(D)) + kem / 2, 2 + u + (1 + nct) / 2), add(1 + kem, nct + th - 255, 2 * nct - 256)
    n3 = NONE if three is None else three + log2(comb(N, 3))
    if old:
        n3 = add(log2(comb(N, 3)), log2(comb(N, 2)), m)
    x2 = add(1 + u + log2((0 if old else 1) + sqrt(r2) + sqrt(r3)), v + nct / 2, v + n3 / 2, x0)
    e2 = add(log2(2 + r2 + r3) + n - 256, s + add(nct, n3) - 256, 2 * add(nct, n3) - 256, e0, col(Q, D, n))
    if parts:
        return luck, 2 * x2, 2 * xk, 2 * xl, s + om + 2, 3 + sw
    return root(x0, add(e0, ek, root(add(xk, x2, xl), add(luck, e2, circ, el, B))))


up = lambda x: "void" if x > -1 else QT["up"](x)

print("1. Controls")
check("the bound on sets gives the known sizes 14, 759, 22 and 112", (johnson(8, 2, 4), johnson(24, 4, 8), johnson(12, 3, 6), johnson(16, 3, 6)) == (14, 759, 22, 112))
nF, L = counts(100, 33, 17)
x = [up(terms(100, 33, D, nb=62, old=True)) for D in (64, 40)] + [up(terms(100, 33, D, nF, L, True, w, nb=62, old=True)) for w in (False, True) for D in (64, 40)]
check("the counts of the proof's form return its Table 3 among 100: %s" % x, x == ["-53.3", "-57.1", "-10.8", "-34.8", "-45.2", "-57.1"])
check("the slots of each row are the most that it admits", all(k == (N + 1 - 2 * f) // 2 for _, N, f, k in ROWS))
calls = lambda b: log2(3 * (2 ** b * (2 ** 22 + 2 ** 8 * 100 ** 2) + (2 ** 65 + 2 ** 67) * (2 ** 22 + 4 * 67 ** 3)))      # our count among 100
tests = lambda b: log2(5 * 100 * 2 ** b + 100 * 2 ** 65)
check("honest calls at 2^64 batches, 2^65 attempts and 2^67 kits stay under 2^100, and tests under 2^76", calls(64) < n and tests(64) < QTEST)
check("at 2^96 batches they stay under 2^122 and 2^106", calls(96) < 122 and tests(96) < 106)
ways = [1] + [0] * 49          # SampleInBall: 248 bytes after the signs; step i takes a byte under 208 + i
for _ in range(248):
    ways = [ways[i] * (256 if i == 49 else 48 - i) + (ways[i - 1] * (207 + i) if i else 0) for i in range(50)]
short = log2(sum(ways[:49])) - 8 * 248
check("256 bytes give fewer than 49 places with chance 2^%.1f, and the stops on the 16 values of an attempt fit 2^-370" % short, short < -420 and add(4 - 420, log2(comb(16, 2)) - 384, log2(comb(16, 2)) - 627) < -370)
least = min(log2(14) + x + add(1 - a, -b * LQ) for _, N, f, k in ROWS for L in (0, counts(N, f, k)[1]) for a, b in (ring(L),) for x in (0, L))
check("the load of an expansion: the least share on all rows and rings, static or adaptive, is 2^%.1f, over 2^-300" % least, least > -300)
P0, LACK, ERR = 0.588, 2 ** -68.1, 2 ** -40.4 + 2 ** -52 + 2 ** -67.1 + 2 ** -100      # Lemma 6 and the theorem of proofs/frazil.md, Lemma 3 of proofs/frazil-large.md
RENYI = 128 / 256 + 2 ** QA * (1.01 * P0 * (2 * (2 ** -61.4 + 2 ** -200) / 256 + LACK + 256 * ERR ** 2 * (1 + P0 / (2 - 2 * P0))) + 3 * 2 ** -109) / log(2)
check("the Renyi step loses %.4f bit at 2^-128, under the printed 0.69" % RENYI, RENYI < 0.69)

print("2. n_F and n_sys: whole list; worst part")
SIZE = {}
for T, N, f, k in ROWS:
    SIZE[N] = (counts(N, f, k), worst(T, N, f, k))
    print("   %d of %d, %d: %.1f, %.1f; %.1f, %.1f" % (T, N, f, *SIZE[N][0], *SIZE[N][1]))

print("   loss on key-only forgery at 2^-128, static and adaptive:", ", ".join("%d: %.2f, %.2f" % (N, *(ceil(100 * (RENYI + log2((1 + 2 ** -13) / 0.98) + N * 2.0 ** (QA - 88.4) / log(2) + x)) / 100 for x in (0, log2(comb(N, f)) / 256))) for _, N, f, _ in ROWS))

print("3. All oracle terms at Q = 2^128, one run and one key: static, priced | adaptive on whole keys, priced | on parts | wider rings, priced | with keys of three: static, adaptive")
for D in (64, 40):
    for T, N, f, k in ROWS:
        w, p = SIZE[N]
        print("   D 2^%d, %d of %d: %s %s | %s %s | %s | %s %s | %s %s" % (D, T, N, *map(up, (
            terms(N, f, D), terms(N, f, D, priced=True), terms(N, f, D, *w, True), terms(N, f, D, *w, True, priced=True), terms(N, f, D, *p, True),
            terms(N, f, D, *w, True, True), terms(N, f, D, *w, True, True, True), terms(N, f, D, three=0), terms(N, f, D, *w, True, three=0)))))
    for name, ad in (("static", False), ("adaptive", True)):
        print("   parts among 100, %s: luck %s, keys %s, secrets of ML-KEM %s, shut values %s, notes %s, coin %s" % (name, *map(up, terms(100, 33, D, *(SIZE[100][0] if ad else (0, 0)), ad, parts=True))))

print("4. log2 of the least count of runs at which the bound passes 2^-33 at depth 2^64 (0: already for one run); with keys of three each run has one set-up")
first = lambda N, f, size, three, **k: next((r for r in range(61) if terms(N, f, 64, *size, runs=r, three=r if three else None, **k) > -33), "over 60")
for T, N, f, k in ROWS:
    w = SIZE[N][0]
    print("   %d of %d: static %s, priced %s, keys of three %s | adaptive %s, priced %s | wider rings %s, priced %s, named %s, named on keys of three %s" % (
        T, N, first(N, f, (0, 0), False), first(N, f, (0, 0), False, priced=True), first(N, f, (0, 0), True), first(N, f, w, False, adaptive=True), first(N, f, w, False, adaptive=True, priced=True),
        first(N, f, w, False, adaptive=True, wide=True), first(N, f, w, False, adaptive=True, wide=True, priced=True),
        first(N, f, w, False, adaptive=True, wide=True, named=True), first(N, f, w, True, adaptive=True, wide=True, named=True)))

print("5. What the names in labels save, among 100 at 2^64 batches")
for D in (64, 40):
    th = theta(Q, D, n)
    print("   D 2^%d: one level of strings at addresses %s; with no name and owner in the label %s; as a sum of masses %s; notes by blocks %s, by a sum of masses %s; the coin %s and %s" % (
        D, up(th - 256), up(NB + log2(100) + th - 256), up(Q + NB + log2(100) - 256), up(2 + Q + log2(100) - 256), up(2 + Q + NB + log2(100) - 256), up(3 + Q - 256), up(3 + Q + QA - 256)))
print("   static total among 100 at depth 2^40, for 2^64 batches and for 2^96 with 2^122 calls and 2^106 tests: %s" % [up(terms(100, 33, 40)), up(terms(100, 33, 40, nb=96, n=122, qt=106))])
sys.exit(1 if bad else 0)
