"""Terms of proofs/frazil-quantum-as-specified.md: Frazil as specified, against quantum queries.

Run: python3 code/calc/variants/frazil_quantum_specified.py
All terms are base-2 logarithms. Advantages are put to zero, or priced as a search for 32 bytes, at 4u^2.
"""
import itertools
import os
import sys
import types
from math import comb, e, lgamma, log, log2

HERE = os.path.dirname(os.path.abspath(__file__))
FQ = types.ModuleType("fq")
FQ.__file__ = os.path.join(HERE, "falls_quantum_terms.py")
exec(open(FQ.__file__).read().split('\nprint("1. Controls')[0], FQ.__dict__)
add, root, col, theta, up, luck = FQ.add, FQ.root, FQ.col, FQ.theta, FQ.up, FQ.luck
DEL, LQ, n, W, NU, NS, TESTS, NONE = FQ.DEL, FQ.LQ, FQ.n, FQ.W, FQ.NU, FQ.NS, FQ.TESTS, FQ.NONE
bad = []


def check(text, ok):
    print(("ok   " if ok else "FAIL ") + text)
    if not ok:
        bad.append(text)


CALL = log2(14) + add(-256, -11 * LQ, -6 * log2(FQ.PF))      # the check of the specification
A, SPARE = 65, add(12 + 68, 14) - 265                        # attempts; spare strings, for 2^68 attempts and kits
# T, N, f, and whether two rounds take row 2 (no far end to speak of)
ROWS = ((3, 3, 1, 0), (3, 4, 1, 0), (5, 5, 2, 0), (5, 7, 2, 0), (7, 10, 3, 0), (9, 9, 4, 0), (9, 13, 4, 0), (13, 13, 6, 0), (13, 19, 6, 1), (17, 17, 8, 0), (17, 25, 8, 1))


def shown(y, Q, D):
    """The bound y+ for salts whose bytes a corruption shows."""
    s = add(Q, n)
    first = add(col(Q, D, n), 2 * n + DEL, n + theta(Q, D, n) + DEL)
    return add(first, root(add(1 + (D + Q + NS + DEL) / 2, (s + NS + DEL) / 2), add(add(n, s, NS - 1) + NS + DEL, y)))


def bound(N, f, two, Q, D, priced=False, R=0, m=None, a=4, call=CALL, row2=False, parts=False):
    """Theorem 1 and Corollary 2 (a), for 2^R set-ups and one key."""
    m = m or (f + 1 if two else 2)
    s, th = add(Q, n), theta(Q, D, n)
    u, v = (D + Q) / 2 - 128, s / 2 - 128
    nct, adv = R + log2(N * (N - 1)), 2 + 2 * u if priced else NONE
    lk = luck([call], W, NU, Q, D, n, NS)
    x0 = add(1 + (D + Q + n + DEL) / 2, (s + n + DEL) / 2)
    e0 = add(1 + 2 * n + DEL, s + n + DEL, nct - 174.8, 2 * nct - 256)
    wrap = lambda e1, x, ee: root(x0, add(e0, e1, root(x, ee)))
    xl = add(1 + (D + Q + add(log2(m) - 256, n + DEL)) / 2, n + (1 + s + DEL) / 2)
    el = add(n + log2(m) - 256, 1 + 2 * n + DEL, s + n + DEL)
    xk, known, sw = add(2 + u, 1.5 + nct + v), luck([-319], W, NU, Q, D, n, NS), s + A + add(DEL, -627)
    k = log2(1.0018) + N * 2.0 ** (A - 88.4) * log2(e)
    y = add(known, n + DEL, A - 370, -430 if two and row2 else 1 + A - 160)
    core = add(col(Q, D, n), th + DEL, k + add(-216, root((1 + sw) / 2, add(y, 1 + sw))))
    small = add(col(Q, D, n), add(log2(5) + n, 2 * nct) - 256)

    def cell(honest, a):
        rest = add(TESTS + add(-256, -11 * LQ), log2(a) + th - 256, n + th + DEL, log2(N) + A + th + add(-384, DEL), SPARE, el, small, core)
        return wrap(R + log2(honest * (honest - 1)) + adv, add(xk, xl), rest)

    if parts:
        return lk, 2 * xl, 2 * xk, log2(a) + th - 256, known
    static = add(col(Q, D, n), 2 * n + DEL, n + th + DEL, lk, cell(N, a))
    pair = wrap(R + 1 + adv, xk, add(log2(3) + th - 256, small))
    guess = add(lk, log2(comb(N, 2)) + pair, *[log2(comb(N, j)) + cell(N - j, 4) for j in range(f + 1)])
    return static, shown(guess, Q, D)


def no_guess(N, f, two, Q, D, priced=False, R=0, call=CALL):
    """Corollary 2 (b): Theorem 5 of the ledger, with turns in two rounds, labels as specified and hashed salts."""
    name = "Frazil 2" if two else "Frazil 3"
    old, FQ.SIGNER[name]["luck"] = FQ.SIGNER[name]["luck"], [call]
    y = FQ.signer(name, N, f, Q, D, priced, R=R, turns=two, spec=True)[2]
    FQ.SIGNER[name]["luck"] = old
    return shown(add(y, log2(comb(N, f)) + SPARE), Q, D)


print("1. Controls: with the check of Serac's rings the rule returns the figures of the two files that it joins, at 8 of 25, Q = 2^128, D = 2^64")
x = bound(25, 8, False, 128, 64, a=5, call=FQ.FRAZIL)
check("a fixed turn, two values at a point: %s (printed -54.3), the guess %s (printed -36.3)" % (up(x[0]), up(x[1])), up(x[0]) == "-54.3" and up(x[1]) == "-36.3")
x = bound(25, 8, True, 128, 64, m=18, a=5, call=FQ.FRAZIL, row2=True)
check("18 values at a point: %s (printed -54.0), the guess %s (printed -35.1)" % (up(x[0]), up(x[1])), up(x[0]) == "-54.0" and up(x[1]) == "-35.1")
x = no_guess(25, 8, True, 128, 64, call=FQ.FRAZIL)
check("no guess, with turns: %s (printed -49.1)" % up(x), up(x) == "-49.1")
x = bound(25, 8, True, 128, 64, call=FQ.FRAZIL, row2=True)
print("     nine values at a point, on the same check: %s, the guess %s" % (up(x[0]), up(x[1])))
check("the check of the specification has 2^%.3f for a call, under 2^-249" % CALL, CALL < -249)

print("\n2. Parts at 17 of 25 in two rounds: checks, shut values, pair keys, keys of F, known errors | static in three rounds, in two; the guess; no guess | search")
for Q, D in ((96, 64), (128, 40), (128, 64), (128, 96)):
    p, a, b = bound(25, 8, True, Q, D, row2=True, parts=True), bound(25, 8, False, Q, D), bound(25, 8, True, Q, D, row2=True)
    print("  Q 2^%d, D 2^%d: %s | %s %s; %s %s; %s %s | %d" % (Q, D, " ".join(map(up, p)), up(a[0]), up(b[0]), up(min(0, a[1])), up(min(0, b[1])), up(no_guess(25, 8, False, Q, D)), up(no_guess(25, 8, True, Q, D)), D + Q - 225))

for D in (64, 40):
    print("\n3. All rows at Q = 2^128, D = 2^%d, three rounds and two: static; the guess; no guess | the same priced" % D)
    for T, N, f, row2 in ROWS:
        out = []
        for pr in (False, True):
            a, b = bound(N, f, False, 128, D, pr), bound(N, f, True, 128, D, pr, row2=row2)
            out.append("%s %s; %s %s; %s %s" % (up(a[0]), up(b[0]), up(min(0, a[1])), up(min(0, b[1])), up(no_guess(N, f, False, 128, D, pr)), up(no_guess(N, f, True, 128, D, pr))))
        print("  %d of %d, %d: %s | %s" % (T, N, f, *out))

print("\n4. Set-ups at which the bound in two rounds reaches the search among challenges, 17 of 25, Q = 2^128, D = 2^64")
first = lambda fn: next(r / 10 for r in range(1000) if fn(r / 10) > -33)
print("  static 2^%.1f, priced 2^%.1f; no guess 2^%.1f, priced 2^%.1f" % (first(lambda r: bound(25, 8, True, 128, 64, R=r, row2=True)[0]), first(lambda r: bound(25, 8, True, 128, 64, True, R=r, row2=True)[0]),
      first(lambda r: no_guess(25, 8, True, 128, 64, R=r)), first(lambda r: no_guess(25, 8, True, 128, 64, True, R=r))))

print("\n5. The load of names, with one corrupt set")
n0, need = comb(25, 8), log2((256 + 2.0**36) * log(2))
check("256 values share a name with chance 2^%.0f over all names" % (512 - lgamma(257) / log(2)), 512 - lgamma(257) / log(2) < -1100)
tail = 2.0**34 * log2(2.0**34 / (e * n0)) - 512 - 2.0**36
check("a key of pages that serves 2^34 pairs has 2^%.1f bits to spare after the union" % log2(tail), tail > 257)
mean = log2(comb(n0, 2))
tail = 2.0**46 * (46 - mean - log2(e)) - 2.0**36
check("names with two equal keys: 2^%.1f expected, 2^46 have 2^%.1f bits to spare, so values have a share under 2^%d" % (mean, log2(tail), 46 + 8 - 512), tail > 260)
have = 512 - 321 + log2(3 * log(3) - 2) - 42
check("a share of 3 2^-321 has 2^%.1f nats with 2^42 readers of a key, and lists of seeds ask for 2^%.1f" % (have, need), have > need)
check("control: with 2^160 readers it has 2^%.1f" % (have + 42 - 160), have + 42 - 160 < need)
check("the stops on the values of an attempt, with short challenges, at n = 2^125: 2^%.1f, under 2^-370" % add(log2(120) - 384, 4 - 420, 125 + DEL, 125 - 627), add(log2(120) - 384, 4 - 420, 125 + DEL, 125 - 627) < -370)

print("\n6. The field of the first garbler outside the set")
moves = []
for T, N, f, _ in ROWS[:7]:
    worst = 0
    for C in itertools.combinations(range(N), f):
        fields = set()
        for tau in range(N):
            g = sorted((tau + i) % N for i in range(f + 1))
            fields.add(next(i for i, h in enumerate(g) if h not in C))
        worst = max(worst, len(fields))
    moves.append((N, f, worst))
check("over all turns the first garbler outside the set stands in up to " + ", ".join("%d of %d fields (N = %d)" % (w, f + 1, N) for N, f, w in moves), all(1 < w <= f + 1 for N, f, w in moves))

print("\n7. Keys off the path, on a toy: primes 2 and 3, last prime 5, vectors of one residue, row 0 of each first table made zero")
P1, P2, PL = 2, 3, 5
step = lambda p, x: (2 * PL * (x * pow(6 // p, -1, p) % p) + p) // (2 * p) % PL


def spread(v, own_step=True):
    """For each key of the last table off the path: is it uniform, given the rows that were sent and the covers on the path?"""
    rows = [(p, x) for p in (P1, P2) for x in range(p)]
    seen = {}
    for cover in itertools.product(range(PL), repeat=len(rows)):
        c = dict(zip(rows, cover))
        for delta in (range(PL) if own_step else (1,)):
            sent = tuple((c[p, x] - c[p, 0] + step(p, x) * delta) % PL for p, x in rows if x)
            view = sent + tuple(c[p, v % p] for p in (P1, P2))
            seen.setdefault(view, []).append(((-c[P1, 0] - c[P2, 0]) % PL, delta))
    path = sum(step(p, v % p) for p in (P1, P2)) % PL
    return all(len({sum((b + d * t) % PL == k for b, t in vals) for k in range(PL)}) == 1 for vals in seen.values() for d in range(PL) if d != path)


check("all keys off the path are uniform, for each opened value", all(spread(v) for v in range(6)))
check("control: with a known step they are not", not any(spread(v, own_step=False) for v in range(6)))
print("%d checks failed" % len(bad))
sys.exit(bool(bad))
