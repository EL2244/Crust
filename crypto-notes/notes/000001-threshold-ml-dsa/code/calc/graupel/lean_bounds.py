#!/usr/bin/env python3
"""The static bounds that Lean states for Graupel, evaluated with all advantages at zero.

Run: python3 code/calc/graupel/lean_bounds.py
The functions are those of lean/Graupel: Statement/Claim (calls, rejection, bound), Statement/Quantum (quantumBound),
KeySeed/Statement (loss) and KeySeed/StatementQuantum (share, raised), at 2^64 messages, 128 seeds and the proved rate 3/4
of the key test. The figures are those that the comments give for these bounds in Statement/Release, Statement/Strong,
KeySeed, Acyclic and Turns/Request, and that lean/GUIDE-graupel.md repeats. Part 1 tests the
functions against figures that Lean proves. It tests quantumBound at these sizes and raised from above only.
"""
from mpmath import mp, mpf, sqrt, log

mp.prec = 400
two, RATE, M, SEEDS = mpf(2), mpf(3) / 4, mpf(2) ** 64, 128
p = lambda e: two ** mpf(e)
bits = lambda x: "2^%.2f" % float(log(x, 2))


def calls(q, m=M):
    return 2 * q + p(21) * m + p(66)


def rejection(core):
    return p("0.1151") * (p("0.0001") / RATE * core) ** (mpf(449) / 450) + p("-136.6")


def bound(n, eps, core=0, cells=255):
    return eps + (mpf("1.048") * (n / p(cells) + rejection(core))) ** (mpf(4095) / 4096)


def quantum(d, eps, core=0, cells=252):
    z = (sqrt(rejection(core)) + sqrt(d / p(cells))) ** 2
    return (sqrt(eps + p(-193) + (mpf("1.048") * z) ** (mpf(4095) / 4096)) + sqrt(d / p(316)) + d / p(250)) ** 2


share = 1 / p(256) / RATE
loss = lambda q: (q + 2 * SEEDS) * share + (1 - RATE) ** SEEDS
raised = lambda q, d, h, x: (sqrt(x + (1 - RATE) ** SEEDS + h * share) + 2 * sqrt(d * q * share)) ** 2 + 4 * SEEDS**2 / p(256)


def strong(q, eps, more=7):
    n = calls(q + more)
    return n**2 / p(387) + bound(n, eps)


def quantum_plain(q, d, h, eps, more=0):
    return quantum(d * q + calls(q + h + more), eps)


def collisions(q, d, h, more):
    n = calls(q + h + more)
    return (d * q + n) * n / p(379)


def quantum_strong(q, d, h, eps, more=7):
    return collisions(q, d, h, more) + quantum_plain(q, d, h, eps, more)


def void(f, low=64, high=260):
    """The exponent e from which f(2^e) is 1 or more."""
    for _ in range(60):
        mid = (low + high) / mpf(2)
        low, high = (low, mid) if f(p(mid)) >= 1 else (mid, high)
    return "2^%.2f" % float(high)


E9, E = p("-130.9"), p("-130.91")
print("Part 1. Figures that Lean proves")
for name, x, low, high in [
    ("Sizes.Least and Floor", bound(calls(p(84)), 0), -136.6, -136.4),
    ("Sizes.Loss", bound(calls(p(84)), E9, p(-128)), None, -126.9),
    ("Sizes.AtLastMessage, classical", bound(calls(p(84)), E9, p("1.21") * p(-128)), None, -125.8),
    ("Sizes.AtLastMessage, quantum", quantum(p(90), E9, p("1.21") * p(-128)), None, -125.8),
    ("Sizes.Searched, quantum", quantum(p(120), E9, p("1.21") * p(-103)), None, -100.8),
    ("Sizes.Searched, classical", bound(calls(p(84)), E9, p("1.21") * p(-97)), None, -94.8),
    ("Sizes.QuantumFloor", quantum(p(120), E9), None, -130),
    ("Sizes.Empty, classical", bound(p(255), 0), 0, None),
    ("Sizes.Empty, quantum", quantum(p(252), 0), 0, None),
    ("Sizes.Collisions, depth 2^40", collisions(p(128), p(40), p(64), p(66)), -82, -81),
    ("Sizes.Collisions, depth 2^64", collisions(p(128), p(64), p(64), p(66)), -58, -57),
    ("Resets.Sizes.Floor", bound(calls(p(128), 2 * M), E), -126, -125.8),
    ("Control.CollisionTerm", strong(p(128), 0), -125.8, None),
    ("KeySeed.Figure", loss(p(128)), -128, -127.5),
    ("KeySeed.QuantumFigure at p = 0", raised(p(64), p(64), p(120), 0), None, -124.4),
]:
    good = (low is None or p(low) <= x) and (high is None or x <= p(high))
    ends = ["at least 2^%s" % low] * (low is not None) + ["at most 2^%s" % high] * (high is not None)
    print("  %-4s %s: %s, %s" % ("ok" if good else "FAIL", name, bits(x), " and ".join(ends)))
x = bound(calls(p(128), 2 * M), E, cells=256)
print("  control, 2^256 in place of 2^255 in bound: %s %s" % (bits(x), "leaves [2^-126, 2^-125.8], as it must" if x < p(-126) else "DID NOT FAIL"))
x = quantum(p(120), E9, cells=248)
print("  control, 2^248 in place of 2^252 in quantumBound: %s %s" % (bits(x), "passes 2^-130, as it must" if x > p(-130) else "DID NOT FAIL"))

print("Part 2. Direct draws; at the error 2^-130.9, 2^-130.91 and twice 2^-130.91 (in the clear)")
row = lambda name, f: print("  %s: %s" % (name, "; ".join(bits(f(e)) for e in (E9, E, 2 * E))))
row("floor, at no calls and no messages", lambda e: bound(calls(0, 0), e))
row("classical, 2^128 calls", lambda e: bound(calls(p(128)), e))
row("one-more and by points, 2^128 calls, 2^61 signatures", lambda e: bound(calls(p(128) + 11 * p(61)), e))
row("strong, 2^128 calls", lambda e: strong(p(128), e))
for q in (64, 96, 128):
    row("quantum, 2^%d calls at depth 2^64" % q, lambda e: quantum_plain(p(q), p(64), 0, e))
row("quantum strong, 2^64 calls at depth 2^64", lambda e: quantum_strong(p(64), p(64), 0, e))
row("quantum strong, 2^127 classical calls", lambda e: quantum_strong(0, 0, p(127), e))
print("  the strong term leads from %s calls" % void(lambda q: calls(q + 7) ** 2 / p(387) / bound(calls(q + 7), E), 100))
print("  strong bounds reach 1 at %s calls; quantum form at %s classical calls, or d q^2 = %s at depth 2^64" % (
    void(lambda q: strong(q, E)), void(lambda h: quantum_strong(0, 0, h, E)),
    void(lambda x: quantum_strong(sqrt(x / p(64)), p(64), 0, E), 200, 400)))

print("Part 3. A dealer on seeds, with as many calls of the expansion")
row("classical, 2^128 calls", lambda e: bound(calls(p(128)), e) + loss(p(128)))
row("one-more and by points, 2^128 calls, 2^61 signatures", lambda e: bound(calls(p(128) + 11 * p(61)), e) + loss(p(128)))
row("strong, 2^128 calls", lambda e: strong(p(128), e) + loss(p(128)))
for h, name in ((0, "no"), (p(120), "2^120"), (p(128), "2^128")):
    row("quantum, d = q = 2^64, %s classical calls" % name, lambda e: raised(p(64), p(64), h, quantum_plain(p(64), p(64), h, e, 11 * p(61))))
    row("quantum strong, d = q = 2^64, %s classical calls" % name, lambda e: raised(p(64), p(64), h, quantum_strong(p(64), p(64), h, e)))
for name, f in (("plain", quantum_plain), ("strong", quantum_strong)):
    print("  quantum %s reaches 1 at d q = %s with d = q, and at q = %s with d = 1" % (
        name, void(lambda x: raised(sqrt(x), sqrt(x), 0, f(sqrt(x), sqrt(x), 0, E))), void(lambda q: raised(q, 1, 0, f(q, 1, 0, E)))))
print("  strong reaches 1 at %s classical calls" % void(lambda q: strong(q, E) + loss(q)))
for h in (120, 128):
    x = 2 * ((1 - RATE) ** SEEDS + p(h) * share) + 8 * p(128) * share + 4 * SEEDS**2 / p(256)
    print("  raised is at most 2 p + %s at d q = 2^128 and 2^%d classical calls" % (bits(x), h))
