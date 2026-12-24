"""Terms of proofs/serac-quantum-as-specified.md: Serac as specified, against quantum queries.

Run: python3 code/calc/variants/serac_quantum_specified.py
All terms are base-2 logarithms. Advantages are put to zero, or priced as a search for 32 bytes, at 4u^2.
"""
import os
import sys
import types
from math import comb, e, log2

HERE = os.path.dirname(os.path.abspath(__file__))


def load(name, path, stop):
    m = types.ModuleType(name)
    m.__file__ = path
    exec(open(path).read().split(stop)[0], m.__dict__)
    return m


FQ = load("fq", os.path.join(HERE, "falls_quantum_terms.py"), '\nprint("1. Controls')
RS = load("rs", os.path.join(HERE, "..", "security", "resets-lift-seeds-terms.py"), "\ncontrols()")
add, root, col, theta, up, luck = FQ.add, FQ.root, FQ.col, FQ.theta, FQ.up, FQ.luck
DEL, LQ, W, NU, NS, NB, TESTS, NONE, LINK = FQ.DEL, FQ.LQ, 2**25, FQ.NU, FQ.NS, FQ.NB, FQ.TESTS, FQ.NONE, FQ.QT.LINK
RS.W = W
TREE, WEIGHTS, CALL = FQ.QT.TREE, FQ.QT.STEP8, -249
A, SUM = 67, 68      # attempts under a key; attempts and kits
FAR, FACTOR = 1 + A - 167, log2(1.0044) + 2.0**-17 * log2(e)
ROWS = ((2, 3, 1), (3, 3, 1), (3, 4, 1), (3, 5, 2), (5, 5, 2), (5, 7, 2), (5, 9, 4), (7, 10, 3), (9, 13, 4), (17, 25, 8))
bad = []


def check(text, ok):
    print(("ok   " if ok else "FAIL ") + text)
    if not ok:
        bad.append(text)


class Game:
    """One row, 2^R set-ups at a holder, 2^keys key generations, all keys of the kind of the row."""

    def __init__(g, T, N, f, Q=128, D=64, priced=False, R=0, keys=0, n=100, ns=NS, dealt=False, old=False):
        g.T, g.N, g.f, g.Q, g.D, g.R, g.keys, g.n, g.ns, g.old = T, N, f, Q, D, R, keys, n, ns, old
        g.first = T == f + 1
        g.s, g.th, g.col = add(Q, n), theta(Q, D, n), col(Q, D, n)
        g.u, g.v = (D + Q) / 2 - 128, g.s / 2 - 128
        g.nct, g.adv, g.priced = R + log2(N * (N - 1)), 2 + 2 * g.u if priced else NONE, priced
        g.shares = [FQ.QT.CALL["Serac"] if old else CALL, TREE] + ([] if g.first and not old else [WEIGHTS])
        g.luck = luck(g.shares, W, NU, Q, D, n, ns)
        g.x0 = add(1 + (D + Q + n + DEL) / 2, (g.s + n + DEL) / 2)
        g.e0 = add(1 + 2 * n + DEL, g.s + n + DEL, g.nct - 174.8, 2 * g.nct - 256)
        g.first_step = add(g.col, 2 * n + DEL, n + g.th + DEL, g.th - 256 if dealt else NONE)
        lock = -256 if g.first and not old else -11 * LQ
        g.xl, g.el = 1 + (D + Q + lock) / 2, n + lock
        g.a = log2(5) if old else log2(4 + 2 * 2**keys) if g.first else 2
        g.circ = add(TESTS + add(-256, -11 * LQ), log2(1.02) + NB + LINK, -256)
        g.spare = keys + add(log2(9) + SUM, 10) - 261
        g.tag = add(keys + SUM - 250, keys + SUM + log2(T) + add(-11 * LQ, -256) + 0.01 if g.first or old else NONE)
        sw = g.s + A + 1 - 3072
        g.core = add(g.col, g.th + DEL, keys + FACTOR + add(-217, root(sw / 2, add(FAR, 1 + sw))))
        g.small = add(g.col, add(log2(5) + n, 2 * g.nct) - 256)
        g.xk = add(2 + g.u, 1.5 + g.nct + g.v)

    def wrap(g, e1, x, ee):
        return root(g.x0, add(g.e0, e1, root(x, ee)))

    def cell(g, honest):
        seed = log2(g.N) + g.keys + SUM + g.th + add(-384, DEL)
        rest = add(g.circ, g.a + g.th - 256, g.n + g.th + DEL, seed, g.tag, g.spare, g.el, g.small, g.core)
        return g.wrap(g.R + log2(honest * (honest - 1)) + g.adv, add(g.xk, g.xl), rest)

    def shown(g, y):
        xs = add(1 + (g.D + g.Q + g.ns + DEL) / 2, (g.s + g.ns + DEL) / 2)
        return add(g.first_step, root(xs, add(add(g.n, g.s, g.ns - 1) + g.ns + DEL, y)))

    def static(g):
        return add(g.first_step, g.luck, g.cell(g.N))

    def guess(g):
        pair = g.wrap(g.R + 1 + g.adv, g.xk, add(log2(3) + g.th - 256, g.small))
        return g.shown(add(g.luck, log2(comb(g.N, 2)) + pair, *[log2(comb(g.N, j)) + g.cell(g.N - j) for j in range(g.f + 1)]))

    def late(g):
        n0, N = log2(comb(g.N, g.f)), log2(g.N)
        xk, ek = FQ.kem(g.nct, g.Q, g.D, g.priced, False)
        m = g.keys if g.first or g.old else 0
        n1 = add(g.nct, N + g.keys)
        n2 = add(g.R + add(n0, log2(FQ.COVERS.get((g.N, g.f), 1))), g.keys + log2(comb(g.N, 2)), N + g.keys)
        ns, both = N + SUM + g.keys, add(n1, n2)
        x2 = add(1.5 + g.u, 1 + m / 2 + g.u, g.v + n1 / 2, g.v + n2 / 2, (g.s + ns - 384) / 2, g.x0)
        e2 = add(add(log2(3), m) + g.n - 256, g.s + both - 256, 2 * both - 256, add(g.s, ns) + ns - 384, g.e0, g.col)
        tag = add(g.tag, g.keys + SUM + log2(g.T) - 254, n0 + g.spare)
        return g.shown(add(g.luck, g.wrap(ek, add(xk, x2, g.xl), add(e2, g.circ, tag, g.el, g.core))))

    def sealed(g):
        """The sealed engine counts the names for a pair on which either end encapsulates: twice the count of one holder."""
        s = RS.Setting(g.N, g.f, g.D, Q=g.Q, R=g.R + (not g.old), priced=g.priced, ns=g.ns, n=g.n)
        tag = add(76 + add(-11 * LQ, -256) if g.first else NONE, 76 - 254, g.tag, log2(comb(g.N, g.f)) + g.spare)
        static = add(s.luck(g.shares), s.static(g.N, a=4, x=g.xl, e=add(tag, g.el, g.core)))
        s.falls(m3=0 if g.first else (g.N if g.old else g.T) - 1)
        return static, s.wf(s.luck(g.shares, s.nr), add(s.circ(s.nr), tag, g.el, g.core), g.xl)


print("1. Controls: on the check, the locks and the count of keys of the proof files the rule returns their figures, 8 of 25, Q = 2^128, D = 2^64")
g = Game(25, 25, 8, old=True)
for name, x, printed in (("static", g.static(), "-54.1"), ("the guess", g.guess(), "-35.5"), ("no guess", g.late(), "-49.2"),
                         ("sealed, static", Game(25, 25, 12, old=True).sealed()[0], "-54.3"), ("sealed, no guess", g.sealed()[1], "-52.8")):
    check("%s: %s (printed %s)" % (name, up(x), printed), up(x) == printed)
g = Game(25, 25, 8, priced=True, old=True)
check("priced: %s and %s (printed -32.7 and -43.5)" % (up(g.guess()), up(g.late())), (up(g.guess()), up(g.late())) == ("-32.7", "-43.5"))
x = log2(14) + add(-256, -11 * LQ, -6 * FQ.QT.LPP)
check("three check rings of the specification have 2^%.3f for a call, under 2^-249" % x, x < CALL)

print("\n2. Parts at 17 of 25 and 5 of 9: luck, locks, secrets of ML-KEM, keys of F, first step | static; the guess; no guess | search")
for Q, D in ((96, 64), (128, 40), (128, 64), (128, 96)):
    for row in ((17, 25, 8), (5, 9, 4)):
        g = Game(*row, Q=Q, D=D)
        print("  Q 2^%d, D 2^%d, %d of %d: %s | %s; %s; %s | %d" % (Q, D, row[0], row[1], " ".join(map(up, (g.luck, 2 * g.xl, 2 * g.xk, g.a + g.th - 256, g.first_step))),
              up(g.static()), up(min(0, g.guess())), up(g.late()), D + Q - 225))

for D in (64, 40):
    print("\n3. All rows at Q = 2^128, D = 2^%d: static; the guess; no guess; sealed static; sealed, no guess | the same priced" % D)
    for row in ROWS:
        out = []
        for pr in (False, True):
            g = Game(*row, D=D, priced=pr)
            out.append("; ".join(map(up, (g.static(), min(0, g.guess()), g.late(), *g.sealed()))))
        print("  %d of %d, %d (%s kind): %s | %s" % (*row, "first" if row[0] == row[2] + 1 else "second", *out))

print("\n4. What moves the figures, Q = 2^128, D = 2^64")
five = lambda g: (g.static(), g.guess(), g.late(), *g.sealed())
gap = max(abs(a - b) for r in ROWS for D in (40, 64) for pr in (False, True) for a, b in zip(five(Game(*r, D=D, priced=pr, n=110, ns=110)), five(Game(*r, D=D, priced=pr))))
check("2^110 classical calls and as many salts, in place of 2^100 and 2^67, move no entry by more than %.4f bit" % gap, gap < 0.01)
fall = lambda pr: [a - b for r in ROWS for a, b in zip(five(Game(*r, priced=pr)), five(Game(*r, D=40, priced=pr)))]
print("  from D = 2^64 to 2^40 the entries fall by %.1f to %.1f, priced by %.1f to %.1f" % (min(fall(False)), max(fall(False)), min(fall(True)), max(fall(True))))
gap = max(getattr(Game(*r, dealt=True), k)() - getattr(Game(*r), k)() for r in ROWS for k in ("static", "guess", "late"))
check("a dealt set-up beside own runs adds at most %.3f bit" % gap, gap < 0.02)
g = Game(17, 25, 8)
print("  hashed salts, deals of keys and digests: 2^%s; fresh bytes and seeds of the noise: 2^%s; writes: 2^%s" % (up(g.first_step), up(log2(25) + SUM + g.th + add(-384, DEL)), up(g.s + A + 1 - 3072)))
first = lambda fn: next(r / 10 for r in range(1000) if fn(r / 10) > -33)
print("  set-ups at which a bound reaches the search among challenges, 17 of 25: static 2^%.1f, priced 2^%.1f; no guess 2^%.1f, priced 2^%.1f" % tuple(
    first(lambda r: getattr(Game(17, 25, 8, R=r, priced=pr), k)()) for k in ("static", "late") for pr in (False, True)))
for row in ((5, 9, 4), (17, 25, 8)):
    print("  %d of %d at 2^10, 2^20 and 2^30 keys: static %s; no guess %s" % (row[0], row[1], " ".join(up(Game(*row, keys=k).static()) for k in (10, 20, 30)), " ".join(up(Game(*row, keys=k).late()) for k in (10, 20, 30))))
print("  keys of the first kind at which the bounds reach the search, 5 of 9: static 2^%.1f, no guess 2^%.1f" % (first(lambda k: Game(5, 9, 4, keys=k).static()), first(lambda k: Game(5, 9, 4, keys=k).late())))
print("  the seed of a stock key, in the step to the standard's game: 2^%s at D = 2^40, 2^%s at 2^64" % tuple(up(theta(128, D, 100) - 256) for D in (40, 64)))

print("\n5. The caps on witnesses")
calls = 256 * 2**16 + 25 * 26 // 2 + 8
check("256 batches of under 2^16 rounds with their names, a tree of depth 25 and 8 calls on the message: %d calls, under 2^25" % calls, calls < W)
check("a name holds at most %d digests, under 2^16" % (2 + 255 + 25), 2 + 255 + 25 < NU)
check("the leaves of a dealer, 2^20 numbers of 23 bits with 9 x 66 bits and fill, number under 2^25", 2**20 * 23 + 9 * 66 + 64 * 2**12 < 2**25)

print("%d checks failed" % len(bad))
sys.exit(bool(bad))
