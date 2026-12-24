"""Terms of proofs/seed-engine-falls-quantum.md: falls and quantum queries together.

Run: python3 code/calc/variants/falls_quantum_terms.py
All terms are base-2 logarithms. Advantages are put to zero, or priced as a search for 32 bytes, at 4u^2.
"""
import os
import sys
import types
from math import comb, e, lgamma, log, log2

QT = types.ModuleType("qt")
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "engine_quantum_terms.py")).read().split("\ncontrols()")[0], QT.__dict__)
add, root, col, theta, up, luck, c_d = QT.add, QT.root, QT.col, QT.theta, QT.up, QT.luck, QT.c_d
DEL, LQ, n, W, NU, NS, NB, TESTS = QT.DEL, QT.LQ, QT.N_, QT.W, QT.NU, QT.NS, QT.NB, QT.QT
NONE = -1e9
bad = []


def check(text, ok):
    print(("ok   " if ok else "FAIL ") + text)
    if not ok:
        bad.append(text)


PF = 60392640 * QT.q + 1
FRAZIL = add(log2(14) + add(-256, log2(3) - 256, -11 * LQ, -6 * log2(PF)), 1 - 6 * log2(PF))
# luck, attempts, kappa e^Lambda, far end, a link, tags, locks
SIGNER = {
    "Nunatak": dict(luck=[QT.CALL["cores"], QT.TREE], A=67, link=True, tags=True),
    "plain": dict(luck=[QT.CALL["cores"], QT.TREE], A=67, link=True, tags=True),
    "Serac": dict(luck=[QT.CALL["Serac"], QT.TREE, QT.STEP8], A=67, link=True, tags=True, k=log2(1.0044) + 2.0**-17 * log2(e), far=1 + 67 - 167),
    "Frazil 3": dict(luck=[FRAZIL], A=65, link=False, tags=False, k=log2(1.0018) + 25 * 2.0 ** (65 - 88.4) * log2(e), far=1 + 65 - 160),
    "Frazil 2": dict(luck=[FRAZIL], A=65, link=False, tags=False, k=log2(1.0018) + 25 * 2.0 ** (65 - 88.4) * log2(e), far=-430),
}
COVERS = {(25, 8): 11792}      # keys of covers on nine slots; they move no figure


def kem(nct, Q, D, priced, named, f=None):
    """The pair (x'_K, e'_K): weak tests, their named form, or phases if f is given."""
    u, th = (D + Q) / 2 - 128, theta(Q, D, n)
    k = nct + (2 + 2 * u if priced else NONE)
    if f is not None:
        return 1 + (log2(2 * f + 1) + add(k, nct + th - 255)) / 2, add(1 + k, nct + th - 255, 2 * nct - 256)
    if named:
        a = 2 + Q - 256 + 0.01
        return add(log2(c_d(D)) + k / 2, 2 + (D + a) / 2), add(1 + k, root(1 + (D + a) / 2, 2 + n - 256 + 0.01))
    return add(log2(c_d(D)) + k / 2, 2 + u + (1 + nct) / 2), add(1 + k, nct + th - 255, 2 * nct - 256)


def signer(name, N, f, Q, D, priced=False, named=False, R=0, keys=0, owner=False, parts=False, phases=False, turns=False, spec=False):
    """static, guess and falls, for 2^R set-ups and 2^keys keys. owner: the label under an own key names kid and owner.
    turns: a request picks Frazil's garblers. spec: labels under layer keys name kid, as specified (Serac: its second kind)."""
    g, s, th = SIGNER[name], add(Q, n), theta(Q, D, n)
    u, v = (D + Q) / 2 - 128, s / 2 - 128
    nct, n0, T, A = R + log2(N * (N - 1)), log2(comb(N, f)), log2(N), g["A"]
    adv, sets = 2 + 2 * u if priced else NONE, log2(sum(comb(N, j) for j in range(f + 1)))
    lk = luck(g["luck"], W, NU, Q, D, n, NS)
    x0 = add(1 + (D + Q + n + DEL) / 2, (s + n + DEL) / 2)
    e0 = add(1 + 2 * n + DEL, s + n + DEL, nct - 174.8, 2 * nct - 256)
    wrap = lambda e1, x, ee: root(x0, add(e0, e1, root(x, ee)))
    circ = add(TESTS + add(-256, -256, -11 * LQ), *([log2(1.02) + NB + QT.LINK, -256] if g["link"] else []))
    tag = add(A + T + add(-11 * LQ, -256) if g["tags"] else NONE, A - 250 if name == "Serac" else NONE, A + T - 254 if name == "Serac" else NONE)

    def shut(m):
        if name == "Serac":
            return 1 + (D + Q - 11 * LQ) / 2, n - 11 * LQ
        if name.startswith("Frazil"):
            return add(1 + (D + Q + add(log2(m) - 256, n + DEL)) / 2, n + (1 + s + DEL) / 2), add(n + log2(m) - 256, 1 + 2 * n + DEL, s + n + DEL)
        return NONE, NONE

    def core(share):
        if name == "plain":
            return keys + A - 299
        if name == "Nunatak":
            return keys + add(1 + A + (s - 4604) / 2, A - 299, col(Q, D, n), n + DEL)
        if name == "Serac":
            sw = s + A + 1 - 3072
            return add(col(Q, D, n), th + DEL, keys + g["k"] + add(-217, root(sw / 2, add(g["far"], 1 + sw))))
        sw = s + A + add(DEL, -627)
        y = add(luck([share], W, NU, Q, D, n, NS), n + DEL, A - 370, g["far"])
        return add(col(Q, D, n), th + DEL, keys + g["k"] + add(-216, root((1 + sw) / 2, add(y, 1 + sw))))

    # static, as in the lift: a counts the hidden strings that one point may hold
    xs, es = shut(2 * (f + 1) if turns else 2)

    def static(honest, best=False):
        if name == "plain":
            a = log2(4 + 2**R * 2**keys + (1 if owner else (honest if best else N) * 2**keys))
        else:
            a = log2(3 + 2**R * 2**keys + (0 if best and name != "Serac" else 2**keys))
        k = R + log2(honest * (honest - 1)) + adv
        rest = add(circ, a + th - 256, T + A + keys + th - 384, tag, es, col(Q, D, n), add(log2(5) + n, 2 * nct) - 256, core(-319))
        if named:
            return wrap(k, xs, add(rest, 1 + th - 256))
        return wrap(k, add(2 + u, 1.5 + nct + v, xs), rest)

    st = add(lk, static(N))
    # the guess: each cell with the keys of its honest parties, and the terms for keys of one honest pair
    pair = add(log2(3) + th - 256, col(Q, D, n), add(log2(5) + n, 2 * nct) - 256)
    pair = wrap(R + 1 + adv, NONE, add(pair, 1 + th - 256)) if named else wrap(R + 1 + adv, add(2 + u, 1.5 + nct + v), pair)
    guess = add(lk, log2(comb(N, 2)) + pair, *[log2(comb(N, j)) + static(N - j, True) for j in range(f + 1)])
    # falls
    xk, ek = kem(nct, Q, D, priced, named, f if phases else None)
    lay = keys if name[0] in "SF" else R + keys      # a key of Serac or Frazil names one set-up
    own = NONE if name in ("Nunatak", "Frazil 3", "Frazil 2") or spec and name == "Serac" else 0 if owner else T + keys if name == "plain" else keys
    m = max(0, NONE if spec else lay, own)
    n1 = add(nct, T + keys)
    n2 = add(R + add(n0, log2(COVERS.get((N, f), 1))), lay + log2(comb(N, 2)), T + keys)
    ns = T + A + keys
    x2 = add(1.5 + u, 1 + m / 2 + u, v + n1 / 2, v + n2 / 2, (s + ns - 384) / 2, x0)
    n12 = add(n1, n2)
    e2 = add(add(log2(3), m) + n - 256, s + n12 - 256, 2 * n12 - 256, add(s, ns) + ns - 384, e0, col(Q, D, n))
    xl, el = shut(2 * (f + 1) if turns else max(2, f + 1) if name == "Frazil 2" else 2)
    falls = add(lk, wrap(ek, add(xk, x2, xl), add(e2, circ, tag, el, core(sets - 319))))
    if parts:
        return lk, 2 * xk, 2 * x2, 2 * xl, luck([sets - 319], W, NU, Q, D, n, NS), ek
    return st, guess, falls


def erasure(N, f, Q, D, priced=False, named=False, fresh=0, chains=True, P=1):
    """Yedoma with erased keys of pads: one set-up and 2^fresh fresh runs at a party."""
    s, u = add(Q, n), (D + Q) / 2 - 128
    v = s / 2 - 128
    nct, seeds = add(0, fresh) + log2(N * (N - 1)), log2(comb(N, f))
    lk = luck([QT.CALL["Yedoma"], QT.TREE], W, NU, Q, D, n, NS)
    rest = add(col(Q, D, n), TESTS + add(-256, -256, -11 * LQ), log2(1.02) + NB + QT.LINK, -256)
    x0 = add(1 + (D + Q + n + DEL) / 2, (s + n + DEL) / 2)
    e0 = add(1 + 2 * n + DEL, s + n + DEL, nct - 174.8, 2 * nct - 256, nct - 249)
    xk, ek = kem(nct, Q, D, priced, named)
    x1 = add(1.5 + u, v + nct / 2, 1 + u, v + seeds / 2, x0, 1 + u if chains else NONE)      # the last term hides the chains
    e1 = add(log2(5) + n - 256, s + add(nct, seeds) - 256, 2 * add(nct, seeds) - 256, e0)
    inner = log2(P) + QT.THETA + root(add(x1, xk, x0), add(e1, ek, rest, e0))
    return add(lk, root(x0, add(e0, ek, root(add(xk, x1), add(e1, rest, inner)))))


def prf(name, N, f, Q, D, P, priced=False, own=True, guess=False):
    """The signers on cores with a PRF and one signer that never falls, for one set-up and one key; or the guess with a PRF."""
    g, s = SIGNER[name], add(Q, n)
    u, v = (D + Q) / 2 - 128, s / 2 - 128
    nct, n0, T, A = log2(N * (N - 1)), log2(comb(N, f)), log2(N), g["A"]
    adv = 2 + 2 * u if priced else NONE
    lk = luck(g["luck"], W, NU, Q, D, n, NS)
    x0 = add(1 + (D + Q + n + DEL) / 2, (s + n + DEL) / 2)
    xp = add(1 + x0, 1 + u if own else NONE, v + T / 2, (s + T + A - 384) / 2)
    ep = add(1 + add(1 + 2 * n + DEL, s + n + DEL, nct - 174.8, 2 * nct - 256), add(n, s + T, 2 * T) - 256, add(s, T + A) + T + A - 384)
    xk, ek = kem(nct, Q, D, priced, False)
    h, th = N - f, theta(Q, D, n)
    if guess:
        def static(h, core=True):
            keys = log2(h * (h - 1) + comb(h, 2) + 2 + (h if name == "plain" else 0)) + adv
            rest = add(keys, col(Q, D, n), add(log2(5) + n, 2 * nct) - 256, *([TESTS - 251.9, log2(1.02) + NB + QT.LINK, T + A + th - 384, th - 256 if name == "plain" else NONE] if core else []))
            return root(x0, add(ep, log2(h * (h - 1)) + adv, root(add(2 + u, 1.5 + nct + v), rest)))
        return add(lk, log2(comb(N, 2)) + static(2, False), *[log2(comb(N, j)) + static(N - j) for j in range(f + 1)])
    cell = add(TESTS + add(-256, -11 * LQ), A + T + add(-11 * LQ, -256), log2(h * (h - 1) + comb(h, 2) + h + 1) + adv)
    b0 = A - 299 if name == "plain" else add(1 + A + (s - 4604) / 2, A - 299, col(Q, D, n))
    y = add(col(Q, D, n), log2(N * (N - 1) + comb(N, 2) + N) + adv, T + TESTS + 2 - 256, n0 + add(cell, log2(1.02) + NB + QT.LINK, -256),
            log2(P) + root(add(xk, xp), add(ek, ep)), n0 + add(b0, cell))
    return add(lk, root(xp, add(ep, ek, root(xk, y))))


print("1. Controls: the rule returns printed figures of the static lifts, at 2^128 queries in depth 2^64 among 25")
for name, printed in (("Nunatak", -54.7), ("plain", -54.4), ("Serac", -54.1), ("Frazil 3", -54.3)):
    x = signer(name, 25, 8, 128, 64)[0]
    check("%s, static: %s (printed %.1f)" % (name, up(x), printed), abs(x - printed) < 0.11)
x = signer("Frazil 3", 25, 8, 128, 64)[1]
check("Frazil, the guess at 8 of 25, at its best form: %s (printed -36.2)" % up(x), -36.6 < x < -36.1)
y = QT.yedoma(25, 8, 128, 64, False)
check("Yedoma under falls, from its own script: %s and %s (printed -49.3 and -46.5)" % (up(y[3]), up(y[4])), up(y[3]) == "-49.3" and up(y[4]) == "-46.5")

for pr, nm, k in ((False, False, 3), (False, True, 3), (True, False, 3)):
    a, b = signer("Nunatak", 25, 8, 128, 64, pr, nm)[2], QT.yedoma(25, 8, 128, 64, pr, nm)[k]
    check("Nunatak under falls has no step beyond Yedoma's: %.2f against %.2f" % (a, b), abs(a - b) < 0.05)
for pr in (False, True):
    a, b = erasure(25, 8, 128, 64, pr, fresh=NONE, chains=False, P=25 / 17), QT.yedoma(25, 8, 128, 64, pr)[4]
    check("erasure with no chain, no fresh run and P = 25/17 is Theorem 3 (a): %.2f against %.2f" % (a, b), abs(a - b) < 0.02)
a, b = prf("Nunatak", 25, 8, 128, 64, 1.07 * 25 / 17, own=False), QT.yedoma(25, 8, 128, 64, False)[6]
check("cores with a PRF, with Yedoma's factor and no own key, is Theorem 3 (b): %.2f against %.2f" % (a, b), abs(a - b) < 0.05)

print("\n2. Parts at 8 of 25: checks, ML-KEM searches, keys, shut values, known errors, e'_K")
for Q, D in ((96, 64), (128, 40), (128, 64), (128, 96)):
    for name in SIGNER:
        p = signer(name, 25, 8, Q, D, parts=True)
        print("  Q 2^%d, D 2^%d, %s: %s %s %s %s %s %s | search %d" % (Q, D, name, up(p[0]), up(p[1]), up(p[2]), up(p[3]) if p[3] > -1e8 else "none", up(p[4]) if name.startswith("F") else "none", up(p[5]), D + Q - 225))

ROWS = {"Nunatak": ((5, 2), (9, 4), (13, 6), (17, 8), (25, 8), (25, 12)), "plain": ((5, 2), (9, 4), (13, 6), (17, 8), (25, 8), (25, 12)),
        "Serac": ((5, 2), (9, 4), (13, 4), (17, 8), (25, 8), (25, 12)), "Frazil 3": ((4, 1), (10, 3), (13, 4), (17, 8), (25, 8), (25, 12)),
        "Frazil 2": ((4, 1), (10, 3), (13, 4), (17, 8), (25, 8), (25, 12))}
for D in (64, 40):
    print("\n3. Bounds at Q = 2^128, D = 2^%d: static, guess, falls, falls named; then the same priced, and phases priced; static and guess named" % D)
    for name, rows in ROWS.items():
        for N, f in rows:
            a, b, c, d = (signer(name, N, f, 128, D, pr, nm) for pr in (False, True) for nm in (False, True))
            print("  %s, %d of %d: %s %s %s %s | %s %s %s %s %s | %s %s" % (name, f, N, up(a[0]), up(min(0, a[1])), up(a[2]), up(b[2]), up(c[0]), up(min(0, c[1])), up(c[2]), up(d[2]), up(signer(name, N, f, 128, D, True, phases=True)[2]), up(b[0]), up(b[1])))
    a, b = (signer("Frazil 2", 25, 8, 128, D, False, nm, turns=True) for nm in (False, True))
    print("  Frazil 2 with turns, 8 of 25: %s %s %s %s, shut values %s" % (up(a[0]), up(a[1]), up(a[2]), up(b[2]), up(signer("Frazil 2", 25, 8, 128, D, turns=True, parts=True)[3])))
print("  priced, D = 2^64: the most holders at which the guess lies under phases")
for name in SIGNER:
    last = lambda f: max([N for N in range(2 * f + 1, 26) if signer(name, N, f, 128, 64, True)[1] < signer(name, N, f, 128, 64, True, phases=True)[2]], default=None)
    print("  %s: %s" % (name, ", ".join("f = %d: %s" % (f, last(f)) for f in (1, 2, 3, 4))))
gaps = [(signer(nm, N, f, 128, 64, False, True)[2] - signer(nm, N, f, 128, 64, False, True)[0]) for nm, rows in ROWS.items() for N, f in rows]
print("  named: the bound with no guess lies %.2f to %.2f above the static bound" % (min(gaps), max(gaps)))
for nm_ in (False, True):
    y = QT.yedoma(25, 8, 128, 64, False, nm_)[3]
    print("  8 of 25, named %s: the signers lie up to %.2f above Yedoma" % (nm_, max(signer(k, 25, 8, 128, 64, False, nm_)[2] - y for k in SIGNER)))


def cross(fn):
    """log2 of the count at which the bound reaches the search among challenges."""
    lo, hi = 0.0, 100.0
    if fn(hi) <= -33:
        return "none"
    for _ in range(40):
        lo, hi = (lo, (lo + hi) / 2) if fn((lo + hi) / 2) > -33 else ((lo + hi) / 2, hi)
    return "%.1f" % lo



print("\n4. Counts that the adversary steers, 8 of 25, Q = 2^128, D = 2^64: log2 of the count at which the bound passes the search")
for name in SIGNER:
    c = lambda **k: cross(lambda r: signer(name, 25, 8, 128, 64, **{x: r if y == "r" else y for x, y in k.items()})[2])
    print("  %s: set-ups %s, priced %s, by phases %s, named %s, named as specified %s; keys on one set-up %s, as specified %s" % (
        name, c(R="r"), c(R="r", priced=True), c(R="r", priced=True, phases=True), c(R="r", named=True), c(R="r", named=True, spec=True), c(keys="r"), c(keys="r", spec=True)))
a, b = signer("plain", 25, 8, 128, 64, named=True)[2], signer("plain", 25, 8, 128, 64, named=True, owner=True)[2]
print("  plain, named, with the owner in the label of an own key: %s in place of %s" % (up(b), up(a)))
print("  keys under Theorem 3, one set of f + 1 signers: %s (plain), %s (Nunatak); under Theorem 6: %s, priced %s, named %s" % (
    *(cross(lambda k: prf(name, 25, 8, 128, 64, 9 * 2**k)) for name in ("plain", "Nunatak")),
    *(cross(lambda k: erasure(25, 8, 128, 64, pr, nm, P=2**k)) for pr, nm in ((False, False), (True, False), (False, True)))))

print("\n5. Yedoma with erased keys, Q = 2^128: one fresh run, named, priced, named and priced; Theorem 3 (a) beside it")
for N, f in ((3, 1), (5, 2), (10, 3), (17, 8), (25, 8), (25, 12)):
    for D in (40, 64):
        y, z = QT.yedoma(N, f, 128, D, False), QT.yedoma(N, f, 128, D, True)
        print("  %d of %d, D 2^%d: %s %s %s %s | %s %s" % (f, N, D, up(erasure(N, f, 128, D)), up(erasure(N, f, 128, D, False, True)), up(erasure(N, f, 128, D, True)), up(erasure(N, f, 128, D, True, True)), up(y[4]), up(z[4])))
first = lambda pr, nm: cross(lambda r: erasure(25, 8, 128, 64, pr, nm, r))
print("  log2 of the fresh runs at which the bound passes the search, 8 of 25, D 2^64: %s, priced %s, named %s, named and priced %s" % (first(False, False), first(True, False), first(False, True), first(True, True)))
s = add(128, n)
print("  chains: one Hide %s at depth 2^64; control, one gift for each of 2^75 keys of 32 bytes: root %s" % (up(2 + 192 - 256), up(75 + (1 + s - 256) / 2)))
check("the control is void", 75 + (1 + s - 256) / 2 > 0)

print("\n6. Cores with a PRF, Q = 2^128, D = 2^64, one set of f + 1 signers: no advantages; priced | the guess with a PRF | all sets may sign")
for name in ("Nunatak", "plain"):
    for N, f in ((5, 2), (9, 4), (17, 8), (25, 8), (25, 12)):
        print("  %s, %d of %d: %s; %s | %s; %s | %s" % (name, f, N, up(prf(name, N, f, 128, 64, f + 1)), up(min(0, prf(name, N, f, 128, 64, f + 1, True))),
              up(prf(name, N, f, 128, 64, 1, guess=True)), up(prf(name, N, f, 128, 64, 1, True, guess=True)), up(prf(name, N, f, 128, 64, comb(N, f)))))

print("\n7. The load of names under marks")
need = log2((256 + 2.0**36) * log(2))
for n0, n1 in ((4, 5), (comb(25, 12), 2**24)):
    have = 512 + log2(n1) - 321 + log2(4 * log(4) - 3)
    k = 2.0**34
    tail = k * log2(k / (e * 2 * n0)) - 512 - 2.0**36
    check("n1 = %d: a share of n1 2^-319 has 2^%.1f nats, 2^%.1f with pages read by 2^34 names, and addresses ask for 2^%.1f; such a load has 2^%.1f bits to spare" % (n1, have, have - 34, need, log2(tail)), have - 34 > need and tail > 256)
k = 2.0**30
check("names that are hashed once more: 256 preimages have 2^%.0f over all names, and 2^42 readers leave 2^%.1f nats" % (512 - lgamma(257) / log(2), 512 + log2(5) - 321 + log2(4 * log(4) - 3) - 42), 512 - lgamma(257) / log(2) < -1100)
check("control: a load of 2^30 does not survive the union over addresses", k * log2(k / (e * 2 * comb(25, 12))) - 512 - 2.0**36 < 0)
check("two keys of one name agree for a share 2^%.1f of names, under 2^-321" % (2 * log2(2 * comb(25, 12)) - 512), 2 * log2(2 * comb(25, 12)) - 512 < -321)
CAP = 125
x = CAP + log2(comb(25, 12)) - 512
check("at the cap n = 2^%d a value holds one of n listed keys of pages with share 2^%.1f" % (CAP, x), x < -364)
six = lambda calls: 513 + 6 * (260 + calls - 512) - lgamma(7) / log(2)
check("six values of a coin with a listed digest, over all names and both coins: 2^%.1f at the cap; five values are a share 2^%.1f, under 0.004 of the least term of a link, 2^%.1f" % (six(CAP), log2(5) - 256, log2(0.004) - 9 * LQ), six(CAP) < -256 and log2(5) - 256 < log2(0.004) - 9 * LQ)
check("control: at twice the cap the same union gives 2^%.1f, over 2^-256" % six(CAP + 1), six(CAP + 1) > -256)
print("%d checks failed" % len(bad))
sys.exit(bool(bad))
