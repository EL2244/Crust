"""Terms of proofs/frazil-robust-quantum-specified.md: robust Frazil as specified, against quantum queries.

Run: python3 code/calc/variants/frazil_robust_quantum.py
All terms are base-2 logarithms. Advantages are put to zero, or priced as a search for 32 bytes, at 4u^2.
"""
import os
import sys
import types
from math import comb, e, log, log2

HERE = os.path.dirname(os.path.abspath(__file__))
FQ = types.ModuleType("fq")
FQ.__file__ = os.path.join(HERE, "falls_quantum_terms.py")
exec(open(FQ.__file__).read().split('\nprint("1. Controls')[0], FQ.__dict__)
add, root, col, theta, up, luck, kem = FQ.add, FQ.root, FQ.col, FQ.theta, FQ.up, FQ.luck, FQ.kem
DEL, LQ, W, NU, NONE = FQ.DEL, FQ.LQ, FQ.W, FQ.NU, FQ.NONE
bad = []


def check(text, ok):
    print(("ok   " if ok else "FAIL ") + text)
    if not ok:
        bad.append(text)


KEYGEN = add(-256, -11 * LQ, -6 * log2(FQ.PF))               # key generation on f + 1 slots, which does not fold
CALL = log2(14) + KEYGEN                                     # the share of the form that aborts, kept so that the columns compare
FIRM = log2(1.02 * 28) - 256                                 # a firm batch, two rings, with the load of its coins
n, A, NS, TESTS, ROOTS = FQ.n, 65, 69, 76, 76                # calls; attempts; salts; tests in key generation; roots of tallies
ITEMS, PARTS = 80, 80                                        # items of all batches, and accounts given or answered, for spare strings
SIZES = [(3 * f + 1, f) for f in range(1, 9)]
sets = lambda N, k, low=0: log2(sum(comb(N, j) for j in range(low, k + 1)))


def tallies(N, Q, D):
    """Lemma 7 of proofs/robust-seeds-adaptive.md."""
    s = add(Q, n)
    cc = 2 * add((ROOTS + add(-11 * LQ, s + DEL)) / 2, 1 + (D + Q + log2(2 + N * (N + 2)) + s + DEL) / 2, n + (log2(N + 1) + s + DEL) / 2)
    return root(1 + (D + Q) / 2 - 128, add(n - 256, col(Q, D, n), log2(N) + cc))


def bound(N, f, Q, D, form="weak", priced=False, R=0, K=None, old=False, tags=0, starts=None, fields=False, parts=False, call=CALL):
    """Theorem 1, for 2^R set-ups and 2^K keys in service (K = R if not given), one key generation for each key.
    form: static, guess, or adaptive by weak tests, named inputs or phases.
    old: the terms of Theorem 5 of proofs/robust-seeds-adaptive.md, for the controls.
    tags: log2 of the writes whose masses add. starts: log2 of the processes, if their coins hung on 32 bytes.
    fields: firm-key names the set-up, and firm-pad names the key. call: the share of lucky answers for a call."""
    K = R if K is None else K
    mR, mK = (0, 0) if fields else (R, K)
    s, th, T = add(Q, n), theta(Q, D, n), log2(N)
    u, v = (D + Q) / 2 - 128, s / 2 - 128
    nct, n0, adv = R + log2(N * (N - 1)), log2(comb(N, f)), 2 + 2 * u if priced else NONE
    static = form in ("static", "guess")
    lk = luck([FQ.FRAZIL], W, NU, Q, D, n, FQ.NS) if old else add(luck([call], W, NU, Q, D, n, T + NS), -256)
    x0 = add(1 + (D + Q + n + DEL) / 2, (s + n + DEL) / 2)
    e0 = add(1 + 2 * n + DEL, s + n + DEL, nct - 174.8, 2 * nct - 256)
    wrap = lambda e1, x, ee: root(x0, add(e0, e1, root(x, ee)))
    xl = add(1 + (D + Q + add(-255, n + DEL)) / 2, n + (1 + s + DEL) / 2)
    el = add(n - 255, 1 + 2 * n + DEL, s + n + DEL)
    known = luck([(0 if static else sets(N, f)) - 319], W, NU, Q, D, n, T + NS)
    sw, k = s + A + add(DEL, -627), log2(1.0018) + N * 2.0 ** (A - 88.4) * log2(e)
    core = add(col(Q, D, n), th + DEL, K + k + add(-216, root((1 + sw) / 2, add(known, n + DEL, A - 370, 1 + A - 160, 1 + sw))))
    spare = n0 + add(12 + ITEMS, 14 + T + K, 20 + PARTS) - 265
    tal, xt = tallies(N, Q, D), v + tags / 2
    rest = add(TESTS + add(-256, -11 * LQ), tal, spare, el, 2 * xt, core)
    own = [1 + (D + Q + T + n + DEL) / 2] if old else []
    xp = add(2 + (D + Q + n + DEL) / 2, 1 + (s + n + DEL) / 2) if starts is None else 1 + u + starts / 2
    plus = lambda y: y if old else add(col(Q, D, n), 2 * n + DEL, root(xp, add(1 + 2 * n + DEL, s + n + DEL, T + R + adv, y)))
    xk, small = add(2 + u, 1.5 + nct + v), add(col(Q, D, n), add(log2(5) + n, 2 * nct) - 256)
    if static:
        ef = add(log2(3 + 2.0**mR + 2.0**mK) + th - 256, n + th + DEL)
        cell = lambda h: wrap(R + log2(h * (h - 1)) + adv, add(xk, xl, xt, *own), add(rest, ef, small))
        if parts:
            return lk, 2 * xk, ef, 2 * xl, tal, 2 * xt, known, 2 * xp
        if form == "static":
            return plus(add(lk, cell(N)))
        pair = wrap(R + 1 + adv, xk, add(log2(3) + th - 256, small))
        return plus(add(lk, log2(comb(N, 2)) + pair, *[log2(comb(N, j)) + cell(N - j) for j in range(f + 1)]))
    xa, ea = kem(nct, Q, D, priced, form == "named", f if form == "phases" else None)
    counts = [nct, R + n0, K + sets(N, f + 2, 2), K + log2(comb(N, 2))]
    if old:
        counts = [add(nct, T), add(n0, 14, log2(comb(N, 2)), T), 23]
    x2 = add(1.5 + u, 1 + u + mR / 2, 1 + u + mK / 2, 1 + u, *[v + c / 2 for c in counts], x0, *own)
    e2 = add(log2(4 + 2.0**mR + 2.0**mK) + n - 256, s + add(*counts) - 256, 2 * add(*counts) - 256, e0, col(Q, D, n))
    if parts:
        return lk, 2 * xa, ea, 2 * x2, 2 * xl, tal, 2 * xt, known, 2 * xp
    return plus(add(lk, wrap(ea, add(xa, x2, xl, xt), add(e2, rest))))


print("1. Controls: on the terms of Theorem 5 of the adaptive file the rule returns its Table 2, for 4, 13 and 25 holders")
three = ((4, 1), (13, 4), (25, 8))
for name, kw, want in (("no guess", {}, "-53.1 -50.8 -49.1"), ("named", dict(form="named"), "-53.8 -53.8 -53.8"), ("the guess", dict(form="guess"), "-53.2 -46.7 -36.1"),
                       ("priced, weak tests", dict(priced=True), "-48.9 -45.4 -43.5"), ("priced, phases", dict(priced=True, form="phases"), "-52.0 -47.7 -45.0"),
                       ("priced, the guess", dict(priced=True, form="guess"), "-53.1 -45.0 -32.8")):
    got = " ".join(up(bound(N, f, 128, 64, old=True, **kw)) for N, f in three)
    check("%s: %s (printed %s)" % (name, got, want), got == want)
check("the share of a call is 2^%.3f, under 2^-249; a firm batch needs 2^%.2f and key generation 2^%.2f" % (CALL, FIRM, KEYGEN), KEYGEN < FIRM < CALL < -249)

FQ.SIGNER["Frazil 3"]["luck"] = [CALL]
for D in (64, 40):
    print("\n2. All sizes at Q = 2^128, D = 2^%d, one set-up, one key generation and one key: static; adaptive; the guess; named | priced: static; weak tests; phases; the guess | the form that aborts, adaptive | search %d" % (D, D + 128 - 225))
    for N, f in SIZES:
        b = lambda form, pr=False: up(min(0, bound(N, f, 128, D, form, pr)))
        base = FQ.signer("Frazil 3", N, f, 128, D, spec=True)
        print("  %d of %d, %d: %s; %s; %s; %s | %s; %s; %s; %s | %s" % (2 * f + 1, N, f, b("static"), b("weak"), b("guess"), b("named"), b("static", True), b("weak", True), b("phases", True), b("guess", True), up(base[2])))

print("\n3. Parts at 17 of 25")
for Q, D in ((96, 64), (128, 40), (128, 64), (128, 96)):
    print("  Q 2^%d, D 2^%d, static: checks %s, pair keys %s, keys of F %s, shut values %s, tallies %s, tags %s, known errors %s, coins of processes %s" % (Q, D, *map(up, bound(25, 8, Q, D, "static", parts=True))))
    print("     adaptive: checks %s, secrets of ML-KEM %s and %s, keys %s, shut values %s, tallies %s, tags %s, known errors %s, coins of processes %s" % tuple(map(up, bound(25, 8, Q, D, parts=True))))
print("  with the share of a firm batch, Q 2^128, D 2^64: checks %s; static %s; adaptive %s among 4, %s among 13, %s among 25" % (
    up(bound(25, 8, 128, 64, "static", parts=True, call=FIRM)[0]), up(bound(25, 8, 128, 64, "static", call=FIRM)), *[up(bound(N, f, 128, 64, call=FIRM)) for N, f in three]))
check("this share lowers the adaptive bound by under half a bit at all sizes", all(0 < bound(N, f, 128, 64) - bound(N, f, 128, 64, call=FIRM) < 0.5 for N, f in SIZES))

print("\n4. Set-ups, each with one key generation and one key, at which the bound reaches the search among challenges, Q = 2^128, D = 2^64")
first = lambda fn: next(r / 10 for r in range(1000) if fn(r / 10) > -33)
for N, f in three:
    print("  %d holders: static 2^%.1f, priced 2^%.1f; adaptive 2^%.1f, priced 2^%.1f, by phases 2^%.1f; named 2^%.1f; keys on one set-up: static 2^%.1f, adaptive 2^%.1f" % (
        N, *[first(lambda r: bound(N, f, 128, 64, form, pr, R=r)) for form, pr in (("static", False), ("static", True), ("weak", False), ("weak", True), ("phases", True), ("named", False))],
        *[first(lambda r: bound(N, f, 128, 64, form, K=r)) for form in ("static", "weak")]))
print("  among 25, if firm-key named the set-up and firm-pad the key: static 2^%.1f, priced 2^%.1f; adaptive 2^%.1f, priced 2^%.1f, by phases 2^%.1f; named 2^%.1f" % tuple(
    first(lambda r: bound(25, 8, 128, 64, form, pr, R=r, fields=True)) for form, pr in (("static", False), ("static", True), ("weak", False), ("weak", True), ("phases", True), ("named", False))))
print("  with 2^20 set-ups among 25: static %s, adaptive %s; with these fields %s and %s" % tuple(up(bound(25, 8, 128, 64, form, R=20, fields=x)) for x in (False, True) for form in ("static", "weak")))

print("\n5. Bits lost on key-only forgery at 2^-128, beside the roots and log2 of the count of keys")
q = FQ.QT.q
lv, k2, et = 9.13, 43, -42.4
p0 = e ** -(lv * 3140 / ((8 / 3) ** 0.5 * 12 * k2 * q / 2**17))
ep = 2**et + 2**-52 + 2 * 2**-68.1 + 2**-100
lam = 1.01 * p0 * (2 * 2**-61.4 / 256 + 2**-68.1 + 256 * ep**2 * (1 + p0 / (2 * (1 - p0))))
loss = lambda N, f, cells: 128 / 256 + (2**A * lam + 3 * 2**A * 2 * 2**-110 + N * 2.0 ** (A - 88.4)) * log2(e) + log2(1.0018) + (log2(comb(N, f)) / 256 if cells else 0)
print("  static %.3f; adaptive " % loss(25, 8, False) + ", ".join("%.3f among %d" % (loss(N, f, True), N) for N, f in three))
check("these are the 0.69 and 0.70 to 0.77 of the adaptive file", loss(25, 8, False) < 0.69 and loss(4, 1, True) < 0.70 and loss(25, 8, True) < 0.77)

print("\n6. Loads and stops")
rows = 16 + 1 + 26 + log2(9 * 8)
check("a check has under 2^%.1f rows, so a test has under 2^%.1f bits, and the load of its coins has 2^%.1f nats" % (rows, rows + 8, 512 - 256 - 12 - log2(3)), rows + 8 < 60 < 512 - 256 - 12 - log2(3))
check("control: with digests of 32 bytes it has 2^%.1f" % (256 - 256 - 12 - log2(3)), 256 - 256 - 12 - log2(3) < 60)
check("a witness holds at most %d entries, under 2^20" % (2**16 + 255 + 3), 2**16 + 255 + 3 < W)
share = add(1 - 320.4, -364, -450)
have = 512 - 320.4 + log2(2 * log(2) - 1) - 42
check("known errors: twice 2^-320.4 and the two small shares give 2^%.2f, with 2^%.1f nats against lists of 2^36 bits" % (share, have), share < -319 and have > 36)
stops = add(log2(120) - 384, 4 - 420, 125 + DEL, 125 - 627)
check("the stops on the values of an attempt, with short challenges, at n = 2^125: 2^%.1f, under 2^-370" % stops, stops < -370)
check("sets of 2 to f + 2 holders among 25: 2^%.2f; each misses a set of f that holds the corrupt ones" % sets(25, 10, 2), all(N - (f + 2) >= f for N, f in SIZES))

print("\n7. What fields in the inputs save, among 25 at Q = 2^128: adaptive, D = 2^64; 2^40")
both = lambda **k: "%s; %s" % (up(min(0, bound(25, 8, 128, 64, **k))), up(min(0, bound(25, 8, 128, 40, **k))))
print("  as specified %s | masses of all tags add %s | coins on 32 bytes, 2^30 processes %s" % (both(), both(tags=A + log2(17)), both(starts=30)))
many = lambda D, c: up(min(0, 2 + D + 128 - 256 + c))
print("  one input meets all noise keys, term keys or salts of leaves (2^%.1f): %s; %s | all salts of tallies (2^%d): %s; %s" % (A + log2(17 * 9), many(64, A + log2(17 * 9)), many(40, A + log2(17 * 9)), ROOTS, many(64, ROOTS), many(40, ROOTS)))

print("%d checks failed" % len(bad))
sys.exit(bool(bad))
