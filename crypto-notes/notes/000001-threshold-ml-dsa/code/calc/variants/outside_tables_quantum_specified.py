"""Terms of proofs/outside-tables-quantum-specified.md: Frazil for outside signers as specified, against quantum queries.

Run: python3 code/calc/variants/outside_tables_quantum_specified.py   (it reads specs/outside-tables.md)
All terms are base-2 logarithms. Advantages are put to zero, or priced as a search for 32 bytes, at 4u^2.
"""
import itertools
import os
import random
import re
import sys
import types
from math import comb, e, lgamma, log, log2, pi

HERE = os.path.dirname(os.path.abspath(__file__))
FQ = types.ModuleType("fq")
FQ.__file__ = os.path.join(HERE, "falls_quantum_terms.py")
exec(open(FQ.__file__).read().split('\nprint("1. Controls')[0], FQ.__dict__)
add, root, col, theta, up, luck, kem = FQ.add, FQ.root, FQ.col, FQ.theta, FQ.up, FQ.luck, FQ.kem
DEL, LQ, W, NU, NONE, LP = FQ.DEL, FQ.LQ, FQ.W, FQ.NU, FQ.NONE, log2(FQ.PF)
bad = []


def check(text, ok):
    print(("ok   " if ok else "FAIL ") + text)
    if not ok:
        bad.append(text)


text = open(os.path.join(HERE, "..", "..", "..", "specs", "outside-tables.md")).read()
cells = lambda start: next(x for x in text.split("\n") if x.startswith(start)).split("|")[2:-1]
ROWS = [tuple(map(int, re.findall(r"\d+", c))) for c in cells("| $`M; h")]
T2 = dict(zip(ROWS, (int(re.findall(r"\d+", c)[1]) for c in cells("| $`T_1, T_2"))))
CALL = log2(14) + add(-256, -11 * LQ, -6 * LP)      # the check of the specification
A = 65                                              # attempts under one key
some = lambda m, h: log2(sum(comb(m, j) for j in range(h + 1)))


def covers(M, h):
    """Keys for covers of one set-up: an anchor and one more helper (section 9 of the engine)."""
    k = M - 2 * h
    if k < 2:
        return 0
    c = (M - h - 1) // (k - 1)
    sizes = [len(range(g, h + c * (k - 1) + 1, c)) for g in range(c)]
    return sum(comb(s, k + 1) + comb(s, k) * (M - s) for s in sizes)


def small_range(Q, D, n, k, delta=DEL):
    """The root x_sr: Theorem 9 of the quantum lift at 2kQ queries in 2D layers and kn classical ones."""
    return log2(2 * pi) + (log2(3 * k) + add(1 + Q, n) + delta) / 2 + add(1 + (log2(k) + D + Q) / 2, log2(k) + n)


def bound(M, h, N, Q, D, priced=False, T=None, Rs=0, Rp=0, K=0, drop=(), old=False, n=None, more=0):
    """Theorem 1 (a) and (b), and their parts, at the caps 2^Rs on set-ups, 2^Rp on runs of pair keys and 2^K on key generations.
    Salts, tests and items grow with K and with more, and so does n up to its cap, which part 6 checks for K <= 30. T: phases for h + T - 1 corruptions.
    drop names rules or steps that are left out. old: the counts of Theorem 5 in proofs/outside-adaptive.md, as a control."""
    n, ns, tests, items = n or min(125, 100 + K), 67 + K + more, 76 + K + more, 67 + K + more
    G = K + (log2(M) if "halt" in drop else 0)         # keys in the guess and under layer keys
    s, th = add(Q, n), theta(Q, D, n)
    u, v, n0, P = (D + Q) / 2 - 128, s / 2 - 128, log2(comb(M, h)), M + N
    nct = Rp + log2(P * (P - 1)) if old else add(Rs + log2(M * (M - 1)), Rp + log2(P * (P - 1)))
    adv = 2 + 2 * u if priced else NONE
    lk = luck([FQ.FRAZIL if old else CALL], W, NU, Q, D, n, ns)
    x0 = add(1 + (D + Q + n + DEL) / 2, (s + n + DEL) / 2)
    e0 = add(1 + 2 * n + DEL, s + n + DEL, nct - 174.8, 2 * nct - 256)
    wrap = lambda e1, x, ee: root(x0, add(e0, e1, root(x, ee)))
    first = NONE if old else add(col(Q, D, n), 2 * n + DEL, n + th + DEL)
    pairs = 1 + Rp if old or "run" in drop else 1      # pair keys that one input meets
    layer = 0 if "kid" in drop else G                  # layer keys that one input meets
    el = log2(h + 1) - 256
    write = NONE if old else s + el + (57 + K if "classes" in drop else 0)
    xl, e_l = add(1 + (D + Q + el) / 2, write / 2), add(n + el, write)
    xs = small_range(Q, D, n, h + 1 if old else h, -256 if "long commitments" in drop else DEL)
    tag = add(tests - 256, tests - (244 if old else 248), -255, items - 4 * LP + 1e-9, 1 + items - 256 + 1e-9, th - 256)
    circ, spare = tests + add(-256, -11 * LQ), add(12 + items, 14 + K + log2(M)) - 265
    k = log2(1.0018) + T2.get((M, h), M) * 2.0 ** (A - 88.4) * log2(e)

    def core(share):
        sw = s + A - 627 + (1 if old else 0)
        y = add(luck([share], W, NU, Q, D, n, ns), A - 370, 1 + A - 160)
        return add(col(Q, D, n), th + DEL, G + k + add(-216, root(sw / 2, add(y, sw))))

    keys = add(pairs, 0, layer) + th - 256
    rest = add(circ, keys, n + th + DEL, log2(M) + items + th + add(-384, DEL), spare, tag, e_l, col(Q, D, n), add(log2(5) + n, 2 * nct) - 256, core(-319))
    xk = add(2 + u, 1.5 + nct + v)
    static = add(first, lk, wrap(nct + adv, add(xk, xl, xs), rest))
    keep, FQ.n = FQ.n, n
    xa, ea = kem(nct, Q, D, priced, False, h + T - 1 if T else None)
    FQ.n = keep
    n2 = add(Rs + log2(M * (comb(M, h) + covers(M, h))), G + log2(comb(P, 2)))
    sig, both = log2(M) + items, add(nct, n2)
    x2 = add(1 + pairs / 2 + u, 1 + layer / 2 + u, v + nct / 2, v + n2 / 2, (s + sig - 384) / 2, x0)
    e2 = add(add(pairs, 0, layer) + n - 256, s + both - 256, 2 * both - 256, add(s, sig) + sig - 384, e0, col(Q, D, n))
    y = add(lk, wrap(ea, add(xa, x2, xl, xs), add(e2, circ, tag, n0 + spare, e_l, core(some(M, h) - 319))))
    shown = y if old else add(first, root(add(1 + (D + Q + ns + DEL) / 2, (s + ns + DEL) / 2), add(add(n, s, ns - 1) + ns + DEL, y)))
    return static, shown, dict(check=lk, pairs=2 * xk, keys=keys, shut=2 * xl, writes=write, showings=th - 256, range=2 * xs, kem=2 * xa, ekem=ea,
                               levels=2 * x2, known=luck([some(M, h) - 319], W, NU, Q, D, n, ns), nct=nct)


print("1. Controls: on the counts of Theorem 5 for the text of the proof the rule returns its figures, at Q = 2^128, D = 2^64")
for M, h, N, a, b, c, d in ((4, 1, 5, "-54.3", "-51.8", "-53.9", "-46.5"), (13, 4, 100, "-54.2", "-45.0", "-48.3", "-39.1"), (25, 8, 100, "-54.2", "-44.7", "-48.0", "-38.8")):
    x, y = bound(M, h, N, 128, 64, old=True), bound(M, h, N, 128, 64, True, old=True)
    check("%d; %d, %d holders: %s, %s; priced %s, %s" % (M, h, N, up(x[0]), up(x[1]), up(y[0]), up(y[1])), (up(x[0]), up(x[1]), up(y[0]), up(y[1])) == (a, b, c, d))
check("ten profiles; 11,792 keys for covers among 25 on nine slots; the check has 2^%.3f for a call" % CALL, len(ROWS) == 10 and covers(25, 8) == 11792 and CALL < -249)

TABLE = ((3, 1, 3, 5), (4, 1, 3, 5), (7, 2, 7, 10), (13, 4, 17, 25), (25, 8, 17, 25), (13, 4, 43, 64), (25, 8, 43, 64))
for D in (64, 40):
    print("\n2. Q = 2^128, D = 2^%d, search among challenges %d: ciphertexts | static; priced | adaptive; priced; priced by phases" % (D, D + 128 - 225))
    for M, h, T, N in TABLE:
        x, y, z = bound(M, h, N, 128, D), bound(M, h, N, 128, D, True), bound(M, h, N, 128, D, True, T)
        print("  %d; %d, %d of %d: %.1f | %s; %s | %s; %s; %s" % (M, h, T, N, x[2]["nct"], up(x[0]), up(y[0]), up(x[1]), up(y[1]), up(z[1])))
span = lambda i, D, pr: [bound(M, h, N, 128, D, pr)[i] for M, h in ROWS for N in range(2, 65)]
print("  all profiles, 2 to 64 holders, D = 2^64: static %s to %s, adaptive %s to %s, priced %s to %s and %s to %s" % tuple(up(f(span(i, 64, pr))) for pr in (False, True) for i in (0, 1) for f in (min, max)))
fall = [a - b for i in (0, 1) for pr in (False, True) for a, b in zip(span(i, 64, pr), span(i, 40, pr))]
print("  at D = 2^40 all these entries are lower by %.1f to %.1f" % (min(fall), max(fall)))
entries_at = lambda M, h, T, N, D, more: [up(bound(M, h, N, 128, D, pr, t, more=more)[i]) for pr, t in ((False, None), (True, None), (True, T)) for i in (0, 1)]
check("no entry moves at M times the salts, tests and items", all(entries_at(*r, D, 0) == entries_at(*r, D, log2(r[0])) for r in TABLE for D in (64, 40)))

print("\n3. Parts at 25; 8 with 64 holders")
for D in (64, 40):
    print("  D = 2^%d: " % D + ", ".join("%s %s" % (k, up(x)) for k, x in bound(25, 8, 64, 128, D)[2].items() if k != "nct"))

print("\n4. Counts at which the bound passes the search among challenges, Q = 2^128, D = 2^64: static; priced; adaptive; priced")
first = lambda fn, top=60: next((r for r in range(top + 1) if fn(r) > -33), None)
for M, h, T, N in TABLE[1:]:
    row = lambda k, top: "; ".join(str(first(lambda r: bound(M, h, N, 128, 64, pr, **{k: r})[i], top)) for i in (0, 1) for pr in (False, True))
    print("  %d; %d, %d of %d: runs of pair keys %s | set-ups %s | keys %s" % (M, h, T, N, row("Rp", 60), row("Rs", 60), row("K", 30)))
check("the count 29 for keys holds at n = 2^100 and at n = 2^125",
      {first(lambda r: bound(M, h, N, 128, 64, K=r, n=n)[i], 30) for M, h, T, N in TABLE for n in (100, 125) for i in (0, 1)} == {29})
print("  at 2^30 keys and n = 2^125, if all labels under layer keys named kid: static %s, adaptive %s at 25; 8, 64" % tuple(map(up, bound(25, 8, 64, 128, 64, K=30, drop=("kid",))[:2])))

print("\n5. Steps and rules left out, at 25; 8 with 25 holders: static at D = 2^64; 2^40")
for name, drop, kw in (("as proved", (), {}), ("no halt, so M times the cap on key generations", ("halt",), {}), ("the masses of 2^57 batches added", ("classes",), {}),
                       ("2^20 runs", (), dict(Rp=20)), ("2^20 runs, no run in the labels of pair keys", ("run",), dict(Rp=20)), ("commitments of 32 bytes", ("long commitments",), {})):
    print("  %s: %s; %s" % (name, *(up(min(0, bound(25, 8, 25, 128, D, drop=drop, **kw)[0])) for D in (64, 40))))

print("\n6. Loads and caps")
load = lambda L, bits: bits + 256 - lgamma(L + 1) / log(2)
check("told names: 256 keys give one value under one input of 66 bytes with chance 2^%.0f over all inputs and values" % load(256, 528), load(256, 528) < -256)
check("control: 128 keys do so with 2^%.0f" % load(128, 528), load(128, 528) > -256)
check("two strings of 32 bytes under one stem of 132 bytes share 2,048 bits with chance 2^%d, under 2^-400" % (8 * 132 + 511 - 2048), 8 * 132 + 511 - 2048 < -400)
check("an input under cover holds a new token with chance 2^%.2f, under 2 2^-256" % add(-6 * LP, -256), add(-6 * LP, -256) < -255)
stops = add(log2(120) - 384, 4 - 420, 125 - 627)
check("the stops on the values of an attempt, at n = 2^125: 2^%.1f, under 2^-370" % stops, stops < -370)
check("a request names %d digests at most and a list %d, under 2^16; 768 items, under 2^19" % (2 + 25 + 64, 3 + 9 + 2 * 16), 2 + 25 + 64 < NU and 768 < 2 ** 19)
BLOCKS = (457177, 215354, 2244, 47616)              # the four long streams of a largest batch, from outside_tables_streams.out
pages = 57 + log2(25 * comb(24, 8) * sum(-(-b // 68) + 1 for b in BLOCKS))
check("calls for keys and pages of long streams at 25; 8, for 2^57 largest batches at each helper: 2^%.1f, under n = 2^100" % pages, pages < 100)
check("2^30 keys at these caps stay under n = 2^125, and 2^31 do not", pages + 30 < 125 < pages + 31)

print("\n7. The turn")
check("over all turns each helper stands at each place of a coin, on each profile",
      all({((tau + y + p) % M, p) for tau in range(M)} == {(a, p) for a in range(M)} for M, h in ROWS for y in (0, 5) for p in range(h + 1)))
rnd = random.Random(1)
M, strings, digests = 5, range(12), 5
f = {(a, x): rnd.randrange(digests) for a in range(M) for x in strings}      # commitments, with collisions
table = [rnd.getrandbits(64) for _ in range(digests)]


def entries(tau, cm, read):
    """The entries under shift of all pairs of seeds that pass, for places 1 and 2 with told commitments beside an honest keeper at place 0."""
    keeper = lambda t, p: (t + p) % M
    passing = [[x for x in strings if f[keeper(tau, p), x] == cm[p - 1]] for p in (1, 2)]
    return {tuple(table[f[keeper(read, p), x]] for p, x in zip((1, 2), xs)) for xs in itertools.product(*passing)}


cases = [(tau, cm) for tau in range(M) for cm in itertools.product(range(digests), repeat=2)]
check("on a toy with colliding commitments all seeds that pass meet one entry, in %d cases" % len(cases), all(len(entries(t, cm, t)) <= 1 for t, cm in cases))
check("control: read at the keepers of another turn they meet several", any(len(entries(t, cm, t + 1)) > 1 for t, cm in cases))
print("%d checks failed" % len(bad))
sys.exit(bool(bad))
