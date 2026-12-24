"""Outside signers and few signers under falls and quantum queries (proofs/outside-adaptive.md).

Run:  python3 outside_adaptive.py          (about one minute)
Prices and terms, exact counts of the hand-off, of the rule for Answer and of the shifts, and two searches over schedules with falls.
Most tests have a control that fails. The rule for Answer on the number and the count of the stop have none, and the line on told names is only printed.
"""
import itertools
import os
import random
import sys
import types
from collections import Counter
from math import comb, e, exp, log, log2

import numpy as np

QT = types.ModuleType("terms")      # the rules of the lift, without its tables
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "engine_quantum_terms.py")).read().split("\ncontrols()")[0], QT.__dict__)
add, root = QT.add, QT.root
bad = []


def check(text, ok):
    print(("ok   " if ok else "FAIL ") + text, flush=True)
    if not ok: bad.append(text)


print("1. Bits lost on key-only forgery, beside log2 n_key")


def frazil(k, cells=1, lam=9.13 * 0.0583, et=-42.4):      # row 3, alpha = 256, Q = 2^65, with key generation
    p0, a = exp(-lam), 256
    eps = 2 ** et + 2.0 ** -52 + 2 * 2 ** -68.1 + 2.0 ** -100
    big = 1.01 * p0 * (2 * 2 ** -61.4 / a + 2 ** -68.1 + a * eps ** 2 * (1 + p0 / 2 / (1 - p0)))
    return 2.0 ** 65 * big * log2(e) + (k + log2(cells)) / a + log2(1.0018)


def serac(k, cells=1):      # constants as printed, best order, with key generation and noise
    q = QT.q
    top = exp(-9.05 * 843 / (3 * 480 * q / 2 ** 17) + 2.0 ** -17)
    eps = 2.0 ** -41.5 + 2.0 ** -69.5 + 2 * 2.0 ** -68.7 + 2.0 ** -100
    kap = (1 + 2.0 ** -23) ** 1280 * (QT.P / (329 * 2 ** 40)) ** 2
    return min(2.0 ** 65 * 1.01 * (2 * a * 2.0 ** -81.5 + 2.0 ** -68.7 + a * eps * eps * (1 + top / (2 * (1 - top)))) / log(2) + (k + log2(cells)) / a for a in range(2, 1025)) + log2(kap) + 2.0 ** -17 / log(2)


check("control: Serac at 12 of 25 loses %.3f and %.3f (printed 0.336 and 0.399); Frazil's row 3 stays under the printed 0.72 and 0.97: %.3f, %.3f" % (serac(128, comb(25, 12)), serac(192, comb(25, 12)), frazil(128), frazil(192)),
      abs(serac(128, comb(25, 12)) - 0.336) < 0.001 and abs(serac(192, comb(25, 12)) - 0.399) < 0.001 and frazil(128) < 0.72 and frazil(192) < 0.97)
some = lambda n, t: log2(sum(comb(n, j) for j in range(t + 1)))
check("control: the guess of the tools, %.1f at 17 of 25 and %.1f at 67 of 100" % (some(25, 16), some(100, 66)), "%.1f %.1f" % (some(25, 16), some(100, 66)) == "24.9 100.0")
print("   helpers; corrupt | guess with 3 of 5, 17 of 25, 67 of 100, 667 of 1000 signers | far end under it at 17 of 25, Frazil, Serac | no guess: Frazil, Serac at 2^-128 and 2^-192")
for M, h in ((3, 1), (4, 1), (7, 2), (13, 4), (17, 8), (25, 8), (25, 12)):
    g = [log2(comb(M, h)) + some(N, T - 1) for T, N in ((3, 5), (17, 25), (67, 100), (667, 1000))]
    print("   %d; %d | %s | %.1f, %.1f | %.2f, %.2f; %.3f, %.3f" % (M, h, ", ".join("%.1f" % x for x in g), g[1] - 94, g[1] - 99, frazil(128, comb(M, h)) + .005, frazil(192, comb(M, h)) + .005, serac(128, comb(M, h)) + .0005, serac(192, comb(M, h)) + .0005))
print("   cells over holders too would cost, Frazil; Serac at 2^-128:", ", ".join("%.2f; %.2f at %d of %d" % (frazil(128, comb(N, T - 1)) - frazil(128), serac(128, comb(N, T - 1)) - serac(128), T, N) for T, N in ((17, 25), (67, 100), (667, 1000))))
print("   static: Frazil %.3f, %.3f; Serac %.3f, %.3f" % (frazil(128) + .0005, frazil(192) + .0005, serac(128) + .0005, serac(192) + .0005))
print("   few signers, row 3s or 3 | the guess | no guess")
for T, N, f in ((2, 3, 1), (3, 5, 2), (5, 9, 4), (9, 17, 8), (13, 25, 12), (5, 13, 4), (9, 25, 8)):
    w = lambda k: max(frazil(k, comb(N, f)), frazil(k, comb(N, f), 9.14 * 0.0618, -42))
    print("   %d of %d, %d | %.1f | %.2f, %.2f" % (T, N, f, some(N, f), w(128) + .005, w(192) + .005))
import exact_outside_costs as OC
import exact_seeds_costs as EC
wa, _, _, _, we = EC.wave(1)
check("control: the count of the static file gives %.0f and %.0f kB (printed 145 and 46)" % (OC.servers(3, 1, 3, 1)["up"], OC.servers(25, 8, 25, 9)["up"]), round(OC.servers(3, 1, 3, 1)["up"]) == 145 and round(OC.servers(25, 8, 25, 9)["up"]) == 46)
print("   servers; corrupt; online; slots | guess of servers and of 17 of 25 or 67 of 100 signers | of servers alone | one party carries the shift: bits; kB before and after all send")
for N, f, T, sl in ((3, 1, 3, 1), (4, 1, 3, 1), (4, 1, 4, 1), (5, 2, 5, 1), (7, 2, 7, 1), (13, 4, 13, 1), (17, 8, 17, 1), (25, 8, 17, 1), (25, 8, 25, 1), (4, 1, 3, 2), (4, 1, 4, 2), (7, 2, 7, 3), (13, 4, 13, 5), (25, 8, 17, 9), (25, 8, 25, 9)):
    b0, half = OC.servers(N, f, T, sl)["up"], (f + 1) / T
    b1 = b0 + ((we * 4416 + we * EC.BAND[f][0] * EC.BAND[f][1] * 23 / 8 + 3680) * (1 - half) + wa * 768 * (1 - (1 if T < N else 1 / sl if sl > 1 else half))) / 1e3
    print("   %d; %d; %d; %d | %.1f, %.1f | %.1f | %.2f; %.0f, %.0f (+%.1f, %.0f%%)" % (N, f, T, sl, log2(comb(N, f)) + some(25, 16), log2(comb(N, f)) + some(100, 66), log2(comb(N, f)), log2(comb(N, f) / comb(T - 1, f)), b0, b1, b1 - b0, 100 * (b1 / b0 - 1)))
print("   any 9 of 13 online: %.1f bits" % log2(comb(13, 4) / comb(8, 4)))
print("   told names: the load of one label of 38,000 bits is under 2^12:", sum(log2(i) for i in range(1, 4097)) > 38000 + 512, "; control, 2^11:", sum(log2(i) for i in range(1, 2049)) > 38000 + 512)
print("   calls of H_+ with h + 1 fields at 2^128 calls:", ", ".join("2^%.1f at h = %d" % (128 - 256 + log2(h + 4), h) for h in (1, 4, 12)), "(static 2^-126)")
SO_ = {"__file__": os.path.join(os.path.dirname(os.path.abspath(__file__)), "seed_outside_costs.py"), "__name__": "rows"}
exec(open(SO_["__file__"]).read().split('print("1. Cores with')[0], SO_)
print("   helpers on cores, a ring for the sum of the masks: kB of a helper; bits before and after; kB more")
for name, en in SO_["ENGINES"]:
    y = SO_["SV"]["search"](en, 17, 2, 1); W_ = y[10][4]; b0, b1 = (8 * W_ - 1).bit_length(), ((en.f + 1) * (8 * W_ - 1)).bit_length()
    print("     %s: %.0f; %d, %d; %.1f" % (name, y[0], b0, b1, 160 * (b1 - b0) * (en.f + 1) / en.M * y[7] / 1e3))

print("\n2. Quantum terms, log2, at n = 2^100, one set-up, one run of pair keys and one key, advantages put to zero")
PF = 60392640 * QT.q + 1
CALLF = add(log2(14) + add(-256, log2(3) - 256, -11 * QT.LQ, -6 * log2(PF)), 1 - 6 * log2(PF))


def small_range(Q, D, n, k):      # Theorem 9 of the lift at 2kQ queries in 2D layers and kn classical ones; the root x
    Q2, D2, n2 = Q + log2(2 * k), D + 1, n + log2(k)
    return log2(2 * 3.14159266) + (log2(3) + add(Q2, n2) - 512) / 2 + add((D2 + Q2) / 2, n2)


check("control: Small range with one cell, read at Q and D as in Table 4 of the quantum lift, gives 2^%.0f (printed -185)" % (2 * small_range(127, 63, 0, 1)), round(2 * small_range(127, 63, 0, 1)) == -185)


def outside(kind, M, h, N, Q, D, priced=False, named=False, phases=0, rule=True, control=False, R=0):
    """The bound of the ledger (proofs/seed-engine-falls-quantum.md, Theorem 1) with the step on commitments: static, falls, and three parts."""
    n, fr, NONE = QT.N_, kind == "frazil", -1e9
    A, s, th = 65 if fr else 67, add(Q, n), QT.theta(Q, D, n)
    u, v, nct = (D + Q) / 2 - 128, s / 2 - 128, R + log2((M + N) * (M + N - 1))
    kem = nct + (2 + 2 * u if priced else NONE)
    lk = QT.luck([CALLF] if fr else [QT.CALL["Serac"], QT.TREE], QT.W, QT.NU, Q, D, n, QT.NS)
    x0, e0 = add(1 + (D + Q + n - 512) / 2, (s + n - 512) / 2), add(1 + 2 * n - 512, s + n - 512, nct - 174.8, 2 * nct - 256)
    wrap = lambda e1, x, ee: root(x0, add(e0, e1, root(x, ee)))
    shut = lambda m: (1 + (D + Q + m) / 2, n + m)
    xs = small_range(Q, D, n, h + 1 if fr else 1) if not control else NONE
    tag = add(76 - 244, A + 2 - 4 * log2(PF if fr else QT.P), A + 2 - 11 * QT.LQ, th - 256 if fr else NONE) if not control else NONE
    circ = add(76 + add(-256, -256, -11 * QT.LQ), *([] if fr else [log2(1.02) + 62 + QT.LINK, -256]))
    def core(share):
        sw = s + A + ((-627 if rule else -256) if fr else 1 - 6144)
        y = add(QT.luck([share], QT.W, QT.NU, Q, D, n, QT.NS), A - 370, A + 1 - 160) if fr else A + 1 - 167
        return add(QT.col(Q, D, n), th - 512, 0.01 + add(-216, root((1 + sw) / 2, add(y, 1 + sw))))
    x, e_ = shut(log2(h + 1) - 256 if fr else -11 * QT.LQ)
    rest = add(circ, add(0, 1 + R, 0) + th - 256, log2(M) + A + th - 384, tag, e_, QT.col(Q, D, n), add(log2(5) + n, 2 * nct) - 256, core(some(M, h) - 319))
    static = add(lk, wrap(kem, add(x, xs), add(rest, 1 + th - 256)) if named else wrap(kem, add(2 + u, 1.5 + nct + v, x, xs), rest))
    if phases: xk, ek = 1 + (log2(2 * phases + 1) + add(kem, nct + th - 255)) / 2, add(1 + kem, nct + th - 255, 2 * nct - 256)
    elif named: xk, ek = add(log2(QT.c_d(D)) + kem / 2, 2 + (D + 2 + Q - 256 + .01) / 2), add(1 + kem, root(1 + (D + 2 + Q - 256 + .01) / 2, 2 + n - 256 + .01))
    else: xk, ek = add(log2(QT.c_d(D)) + kem / 2, 2 + u + (1 + nct) / 2), add(1 + kem, nct + th - 255, 2 * nct - 256)
    n1, n2, ns = add(nct, log2(M)), add(R + log2(comb(M, h)), nct - R - 1, log2(M)), log2(M) + A
    x2 = add(1.5 + R / 2 + u, 1 + u, v + n1 / 2, v + n2 / 2, (s + ns - 384) / 2, x0)
    e2 = add(2 + R + n - 256, s + add(n1, n2) - 256, 2 * add(n1, n2) - 256, add(s, ns) + ns - 384, e0, QT.col(Q, D, n))
    xl, el = shut(log2(2 if control else h + 1) - 256 if fr else -11 * QT.LQ)
    return static, add(lk, wrap(ek, add(xk, x2, xl, xs), add(e2, circ, tag, el, core(some(M, h) - 319)))), 2 * xk, 2 * xl, 2 * xs


check("control: with no holders and two shut values it returns Frazil's figures among 25, %s under falls and %s named (printed -49.2 and -54.1)" % (QT.up(outside("frazil", 25, 8, 0, 128, 64, control=True)[1]), QT.up(outside("frazil", 25, 8, 0, 128, 64, named=True, control=True)[1])),
      QT.up(outside("frazil", 25, 8, 0, 128, 64, control=True)[1]) == "-49.2" and QT.up(outside("frazil", 25, 8, 0, 128, 64, named=True, control=True)[1]) == "-54.1")


def channels(nch, Q, D, priced=False):
    th, u2 = QT.theta(Q, D, QT.N_), D + Q - 256
    return add(log2(3 * nch) + th - 256, log2(nch) + (2 + u2 if priced else -999), log2(nch) - 174.8, 76 + 10 - 256, QT.col(Q, D, QT.N_))


up = QT.up
for Q, D in ((128, 40), (128, 64)):
    print("   Q = 2^%d, D = 2^%d; search among challenges %d" % (Q, D, D + Q - 225))
    print("     signer, helpers; corrupt, holders: static | falls; named | priced: static; falls | ML-KEM, shut values, small range")
    for kind, M, h, N in [(k_, M, h, N) for k_ in ("frazil", "serac") for M, h, N in ((4, 1, 5), (13, 4, 25), (13, 4, 100), (25, 8, 100), (13, 4, 1000))]:
        a, b, c = outside(kind, M, h, N, Q, D), outside(kind, M, h, N, Q, D, named=True), outside(kind, M, h, N, Q, D, True)
        print("     %s, %d; %d, %d: %s | %s; %s | %s; %s | %s, %s, %.0f%s" % (kind, M, h, N, up(a[0]), up(a[1]), up(b[1]), up(c[0]), up(c[1]), up(a[2]), up(a[3]), a[4],
              "; a coin of 256 bits that is written at the closing: %s static, %s named" % (up(outside(kind, M, h, N, Q, D, rule=False)[0]), up(outside(kind, M, h, N, Q, D, named=True, rule=False)[1])) if kind == "frazil" else ""))
    print("     servers; corrupt, signers: channels; priced | all, static; pads set late; one party carries the shift | priced")
    for N, f, S in ((4, 1, 5), (4, 1, 25), (13, 4, 100), (25, 8, 100), (13, 4, 1000)):
        y, z, ch, cp = QT.yedoma(N, f, Q, D, False), QT.yedoma(N, f, Q, D, True), channels(2 * N * S, Q, D), channels(2 * N * S, Q, D, True)
        print("     %d; %d, %d: %s; %s | %s; %s; %s | %s; %s; %s" % (N, f, S, up(ch), up(cp), *[up(add(ch, y[i])) for i in (1, 3, 4)], *[up(add(cp, z[i])) for i in (1, 3, 4)]))
ROWS = ((4, 1, 5, 3), (13, 4, 100, 67), (25, 8, 100, 67), (13, 4, 1000, 667))
worse = lambda M, h, N, **k: max(outside(x, M, h, N, 128, 64, **k)[1] for x in ("frazil", "serac"))
print("   at D = 2^64, priced, by phases:", ", ".join(up(worse(M, h, N, priced=True, phases=h + T - 1)) for M, h, N, T in ROWS), "| Yedoma, pads set late:", ", ".join(up(add(channels(2 * M * N, 128, 64, True), QT.yedoma(M, h, 128, 64, True, phases=True)[3])) for M, h, N, T in ROWS))
first = lambda g: next(R for R in range(80) if g(R) > -33)
print("   log2 of the runs of pair keys at which the bound meets the search:", [first(lambda R: worse(M, h, N, R=R)) for M, h, N, T in ROWS], "priced", [first(lambda R: worse(M, h, N, R=R, priced=True)) for M, h, N, T in ROWS], "named", [first(lambda R: worse(M, h, N, R=R, named=True)) for M, h, N, T in ROWS])
print("   renewals of all channels:", [first(lambda R: add(channels(2 * M * N * 2 ** R, 128, 64), QT.yedoma(M, h, 128, 64, False)[3])) for M, h, N, T in ROWS])
print("   servers that run Frazil on approvals (not proved):", ", ".join(up(add(channels(2 * M * N, 128, 64), outside("frazil", M, h, 0, 128, 64, control=True)[1])) for M, h, N, T in ROWS), "| the step on commitments at h = 12: %.1f" % outside("frazil", 25, 12, 100, 128, 64)[4])

print("\n3. Exact counts modulo 5. A view is an affine image of uniform values, and products read values that are listed one by one")
p, H, SLOT = 5, (1, 2, 3), (0, 4)
V = lambda *k: {k: 1}
inv = lambda x: pow(x % p, -1, p)


def lin(*ts):
    o = {}
    for a, fm in ts:
        for k, x in (fm.items() if isinstance(fm, dict) else ((1, fm),)): o[k] = (o.get(k, 0) + a * x) % p
    return {k: x for k, x in o.items() if x}


def lag(xs, j, at):
    o = 1
    for x in xs:
        if x != j: o = o * (at - x) * inv(j - x) % p
    return o


def rref(rows):
    a = np.array(rows, dtype=np.int64).reshape(len(rows), -1) % p; r = 0
    for c in range(a.shape[1]):
        nz = np.nonzero(a[r:, c])[0]
        if not len(nz): continue
        k = r + nz[0]; a[[r, k]] = a[[k, r]]; a[r] = a[r] * inv(int(a[r, c])) % p
        m = np.nonzero(a[:, c])[0]; m = m[m != r]; a[m] = (a[m] - np.outer(a[m, c], a[r])) % p
        r += 1
        if r == a.shape[0]: break
    return a[:r]


def parts(view):      # directions, offset and the functionals that vanish on the directions
    ks = {k: i for i, k in enumerate({k for fm in view for k in fm if k != 1})}
    m = np.zeros((max(1, len(ks)), len(view)), dtype=np.int64)
    for j, fm in enumerate(view):
        for k, x in fm.items():
            if k != 1: m[ks[k], j] = x
    W = rref(m); piv = [int(np.nonzero(r)[0][0]) for r in W]; free = [c for c in range(len(view)) if c not in piv]
    ann = np.zeros((len(free), len(view)), dtype=np.int64)
    for i, c in enumerate(free): ann[i, c] = 1; ann[i, piv] = -W[:, c] % p
    return W, np.array([fm.get(1, 0) for fm in view]), ann


def law(a, b):      # two lists of views with equal weights, each with the public values that its replies read: are the mixtures equal?
    tag = lambda x: x if isinstance(x, tuple) else ((), x)
    a, b = [tag(x) for x in a], [tag(x) for x in b]
    for key in {x[0] for x in a + b}:
        pa, pb = [parts(x[1]) for x in a if x[0] == key], [parts(x[1]) for x in b if x[0] == key]
        if len({len(y[1]) for y in pa + pb}) > 1: return False
        phi = rref(np.vstack([y[2] for y in pa + pb] + [np.zeros((1, len((pa + pb)[0][1])), dtype=np.int64)]))
        def mass(ps):
            c = Counter()
            for W, off, _ in ps:
                img, o = rref(W @ phi.T % p) if len(phi) else [], phi @ off % p
                assert len(img) <= 6
                for co in itertools.product(range(p), repeat=len(img)):
                    c[tuple((o + np.array(co, dtype=np.int64) @ img) % p) if len(img) else tuple(o)] += p ** (6 - len(img))
            return c
        if mass(pa) != mass(pb): return False
    return True


phi = lambda U, at, a: (a - U) * inv(at - U) % p
point = lambda pieces, at, a: lin(*[(phi(U, at, a), pieces[U]) for U in H if U != a])


class Pad:
    """Lemma Z's system for one label among S: real edges, or the simulator that reads sums at a closing and values at falls."""
    def __init__(s, name, S, sim): s.n, s.S, s.sim, s.sent, s.m, s.edge, s.shut = name, S, sim, {}, {}, {}, True
    def r(s, i, j): return lin((1 if i < j else -1, s.edge.get((min(i, j), max(i, j)), V("pad", s.n, min(i, j), max(i, j)))))
    def put(s, i, j, fm): s.edge[min(i, j), max(i, j)] = lin((1 if i < j else -1, fm))
    def send(s, i, val, C, total):
        s.sent[i] = val; Hn = [j for j in s.S if j not in C]
        if not s.sim: s.m[i] = lin((1, val()), *[(1, s.r(i, j)) for j in s.S if j != i])
        elif set(Hn) <= set(s.sent): s.shut = False; s.m[i] = lin((1, total()), *[(-1, s.m[j]) for j in Hn if j != i], *[(1, s.r(j, k)) for j in Hn for k in s.S if k in C])
        else: s.m[i] = V("msg", s.n, i)
        return s.m[i]
    def fall(s, k, C, total):      # C holds k
        Hn = [j for j in s.S if j not in C]; old = [j for j in s.S if j in C and j != k]
        if s.sim and Hn:
            if k in s.sent: s.put(k, Hn[0], lin((1, s.m[k]), (-1, s.sent[k]()), *[(-1, s.r(k, j)) for j in old + Hn[1:]]))
            elif s.shut and s.sent and set(Hn) <= set(s.sent):
                s.shut = False; s.put(Hn[0], k, lin(*[(1, s.m[j]) for j in Hn], (-1, total()), *[(-1, s.r(j, x)) for j in Hn for x in old], *[(-1, s.r(j, k)) for j in Hn[1:]]))
        return [s.r(k, j) for j in Hn]


class Hand:
    """The hand-off of one bundle: givers with values val(a), takers S. Real edges, or edges that are drawn at falls."""
    def __init__(s, name, G, S, val, sim, fit=True): s.n, s.G, s.S, s.val, s.sim, s.fit, s.e, s.row = name, G, S, val, sim, fit, {}, {}
    def r(s, a, j): return s.e.get((a, j), V("edge", s.n, a, j))
    def give(s, C, zero=False):
        for a in s.G:
            if a not in C: s.row[a] = {} if zero else V("row", s.n, a) if s.sim else lin((1, s.val(a)), *[(-1, s.r(a, j)) for j in s.S])
        return [s.row[a] for a in s.G if a not in C]
    def fall(s, k, C):
        if k in s.G:
            Hn = [j for j in s.S if j not in C]
            if s.sim and s.fit and k in s.row: s.e[k, Hn[0]] = lin((1, s.val(k)), (-1, s.row[k]), *[(-1, s.r(k, j)) for j in s.S if j != Hn[0]])
            return [s.r(k, j) for j in Hn]
        return [s.r(a, k) for a in s.G if a not in C] if k in s.S else []
    def share(s, j, w): return lin(*[(w(a), s.r(a, j)) for a in s.G])
    def honest(s, w, C, value):      # the sum of the honest shares, from the value, the rows, points of C and exposed edges
        return lin((1, value), *[(-w(a), s.val(a)) for a in s.G if a in C], *[(-w(a), s.row.get(a, V("late", s.n, a))) for a in s.G if a not in C],
                   *[(-w(a), s.r(a, j)) for a in s.G if a not in C for j in s.S if j in C], *[(w(a), s.r(a, j)) for a in s.G if a in C for j in s.S if j not in C])


def orders(S, helper, falls, steps=1):
    """All orders of: the rows, one message of each signer for each step, a fall of the helper and falls of signers."""
    for F in itertools.permutations(S, falls):
        ev = [("send", j, t) for t in range(steps) for j in S]
        for cut in itertools.product(range(len(ev) + 2), repeat=falls + 1):
            if list(cut[1:]) != sorted(cut[1:]): continue
            out, full, C = [], [("rows",)] + ev, set()
            for i in range(len(full) + 1):
                for x, c in zip((helper,) + F, cut):
                    if c == i: out.append(("fall", x)); C.add(x)
                if i < len(full) and not (full[i][0] == "send" and full[i][1] in C): out.append(full[i])
            yield tuple(out)


def bundle(order, sim, fit=True, swap=False, S=("a", "b", "c")):
    pc = [{U: V("x", i, U) for U in H} for i in range(2)]
    val = lambda a: lin(*[(lag(SLOT, SLOT[i], a), point(pc[i], SLOT[i], a)) for i in range(2)])
    hd, C, out = Hand("x", H, S, val, sim, fit), set(), []
    pads = [Pad(i, S, sim) for i in range(2)]
    w = [lambda a, i=i: lag(H, a, SLOT[i]) for i in range(2)]
    tot = lambda i: (lambda: hd.honest(w[i], C, lin(*[(1, V("x", i, U)) for U in H])))
    for ev in order:
        if ev[0] == "rows": out += hd.give(C)
        elif ev[0] == "send": out += [pads[i].send(ev[1], lambda i=i, j=ev[1]: hd.share(j, w[i]), C, tot(i)) for i in range(2)]
        else:
            k = ev[1]
            if k in H and swap:
                for d in pc: m = 1 + k % 3; d[m], d[k] = d[k], d[m]
            C.add(k); out += hd.fall(k, C)
            out += [d[U] for d in pc for U in H if U != k] if k in H else [x for i in range(2) for x in pads[i].fall(k, C, tot(i))]
    return out + ([lin(*[(1, V("x", i, U)) for U in H]) for i in range(2)] if swap is not False else [V("x", i, U) for i in range(2) for U in H])


random.seed(1)
O2 = random.sample(sorted(set(orders(("a", "b", "c"), 2, 2)), key=str), 150)
ok = lambda f, L: sum(bool(f(x)) for x in L)
check("hand-off of a bundle of two values by three helpers to three signers, one helper and two signers fall: the simulator gives the real view beside all pieces in %d of %d orders" % (ok(lambda o: law([bundle(o, 0)], [bundle(o, 1)]), O2), len(O2)), all(law([bundle(o, 0)], [bundle(o, 1)]) for o in O2))
aft = [o for o in O2 if o.index(("rows",)) < o.index(("fall", 2))]
check("control: edges of a fallen helper that ignore its row differ in %d of %d orders" % (len(aft) - ok(lambda o: law([bundle(o, 0)], [bundle(o, 1, False)]), aft), len(aft)), not any(law([bundle(o, 0)], [bundle(o, 1, False)]) for o in aft))
late = [tuple(x for x in o if x != ("rows",)) + (("rows",),) for o in O2[:40]]
check("control: rows that are given after the sums differ in %d of %d orders" % (len(late) - ok(lambda o: law([bundle(o, 0)], [bundle(o, 1)]), late), len(late)), not any(law([bundle(o, 0)], [bundle(o, 1)]) for o in late))
three = (("rows",), ("fall", "a"), ("fall", "b"), ("fall", "c"))
shows = lambda o, i: (lambda ann: len(ann) > 0 and bool(ann[:, -1].any()))(parts(bundle(o, 0)[:-6] + [lin(*[(1, V("x", i, U)) for U in H])])[2])
check("control: three falls among three signers show both values", all(shows(three, i) and not shows(three[:3], i) for i in (0, 1)))
check("a swap of two hidden pieces at the fall of a helper keeps the view in %d of %d orders" % (ok(lambda o: law([bundle(o, 0, swap=None)], [bundle(o, 1, swap=True)]), aft), len(aft)), all(law([bundle(o, 0, swap=None)], [bundle(o, 1, swap=True)]) for o in aft))
check("control: on edges that are fixed from the start the swap shows in all of them", not any(law([bundle(o, 0, swap=None)], [bundle(o, 0, swap=True)]) for o in aft))


def layer(order, sim, k, hid, reply, field, opt=()):
    """Mask, Open and Answer of three signers on values of three helpers, of which k may fall. hid lists the hidden pieces. Returns the view, or None at the stop."""
    S, K, C, out = ("a", "b", "c"), (1, 2), set(), []
    num = lambda nm: {U: {1: hid[nm] if U == k else (3 * U + len(nm) + 1) % p} for U in H}
    var = lambda *nm: {U: V(*nm, U) for U in H}
    val = lambda d: lin(*[(1, d[U]) for U in H])
    n = lambda fm: fm.get(1, 0)
    w2, w3, one = (lambda a: lag(K, a, 0)), (lambda a: lag(H, a, 0)), (lambda a: 1)
    hands, pads, shown, state = {}, {}, [], {"stop": False}
    def wire(nm, d): hands[nm] = (Hand(nm, K, S, lambda a: point(d, 0, a), sim), w2, val(d)); shown.append(d)
    def prod(nm, d, x): hands[nm] = (Hand(nm, H, S, lambda a: lin((n(point(x, 0, a)), point(d, 0, a))), sim), w3, lin((n(val(x)), val(d))))
    def own(nm, a, row=False): hands[nm] = (Hand(nm, (a,), S, lambda _: V("own", nm), sim), one, V("own", nm), row)
    lam, scr = num("lam"), num("a")
    if "no screen" in opt: scr = {U: {} for U in H}
    wire("lam", lam); wire("a", scr)
    if field == "P":
        r = num("r"); wire("r", r); prod("lam r", r, lam); uses = [(i, "P") for i in K]
    else:
        b = num("b"); b[k] = {1: (hid["b"] - sum(n(b[U]) for U in H if U != k)) % p}; shown.append(b); prod("lam b", b, lam); uses = [(i, x) for i in K for x in (1, 0)]
    for u in uses:
        f = var("f", u if "one factor" not in opt else u[0]); wire(("f", u), f); own(("tok", u), u[0])
        x = scr if u[1] != 0 else {U: lin((1, scr[U]), (-1, lam[U])) for U in H}
        prod(("fa", u), f, x)
        if field == "K" and "no wrap" not in opt:
            for m in K: own(("wrap", m, u), m, True)
    def form(ts, j): return lambda: lin(*[(c, hands[x][0].share(j, hands[x][1])) for c, x in ts])
    def total(ts, extra=lambda: {}): return lambda: lin((1, extra()), *[(c, hands[x][0].honest(hands[x][1], C, hands[x][2])) for c, x in ts])
    L, A = n(val(lam)), n(val(scr))
    def labels(t, j):
        dl, sh = reply[j]
        if field == "P":
            D = n(val(r)); e = (-L * dl - A) % p; es = (e + sh[1] * dl + sh[2]) % p if sh[0] == "seen" else sh[1]
            if t == 0: return [(("mask",), [(1, "r")], None)]
            if t == 1: return [(("open", dl), [(1, "lam r"), (-(D + dl), "lam"), (-1, "a")], None)]
            fair = dl == 0 and es == e
            return [(("ans", dl, es, u), [(1, ("tok", u)), (es, ("f", u)), (1, ("fa", u))], (fair, (es + A) % p == 0, u)) for u in uses]
        bt = hid["b"]; e = (L * (1 - bt) - A) % p; es = (e + sh) % p
        if t == 0: return [(("open",), [(1, "lam"), (-1, "lam b"), (-1, "a")], None)]
        bb = hid.get("coin", bt)
        return [(("ans", es, u), [(1, ("tok", u)), (es, ("f", u)), (1, ("fa", u))] + [(1, ("wrap", m, u)) for m in K if "no wrap" not in opt],
                 (dl == 0 and sh == 0 and u[1] == bb, dl == 0 and (L == 0 or (sh and sh in (L, -L % p))), u)) for u in uses]
    def rule(nm, ts, how):
        if how is None: return total(ts)
        keep = [x for x in ts if x[1][0] in ("tok", "wrap")]
        gone = [x for x in ts if x not in keep]
        known = lambda: lin(*[(c, hands[x][0].honest(hands[x][1], C, {})) for c, x in gone])
        return total(keep, lambda: lin((1, known()), (0 if how[0] else 1, V("fresh", nm))))
    info = {}
    def closed():
        for nm, pd in pads.items():
            if nm[0] == "ans" and pd.sent and set(S) - C <= set(pd.sent) and nm not in state:
                state[nm] = 1; fair, zero, u = info[nm][1]
                if zero and (not fair or field == "K"): state["stop"] = True
                if field == "K" and nm[2] == uses[0] and reply["a"][0] == 0: out.extend(V("own", ("wrap", m, x)) for m in K for x in uses if "no wrap" not in opt)
    for ev in order:
        if ev[0] == "rows":
            for x in hands.values(): g = x[0].give(C, len(x) == 4 and not x[3]); out += g if len(x) == 3 or x[3] else []
        elif ev[0] == "send":
            for nm, ts, how in labels(ev[2], ev[1]):
                info[nm] = (ts, how); pd = pads.setdefault(nm, Pad(nm, S, sim))
                for c_ in C & set(S):
                    if (nm, c_) not in state: state[nm, c_] = 1; out += [pd.r(c_, j) for j in S if j not in C]
                out.append(pd.send(ev[1], form(ts, ev[1]), C, rule(nm, ts, how)))
        else:
            C.add(ev[1])
            for x in hands.values(): out += x[0].fall(ev[1], C)
            if ev[1] in H: out += [d[U] for d in shown for U in H if U != ev[1]]
            else:
                for nm, pd in pads.items(): state[nm, ev[1]] = 1; out += pd.fall(ev[1], C, rule(nm, *info[nm]))
        closed()
    return None if state["stop"] else (tuple(sorted(str(x) for x in pads)) + ((n(val(r)),) if field == "P" else ()), out)


def mix(order, sim, k, names, fix, reply, field, opt=()):
    vs = [layer(order, sim, k, dict(fix, **dict(zip(names, x))), reply, field, opt) for x in itertools.product(range(p), repeat=len(names))]
    return [x for x in vs if x is not None]


send = lambda t, who="abc": tuple(("send", j, t) for j in who)
F = lambda *x: tuple(("fall", y) for y in x)
R = (("rows",),)
PO = [R + send(0) + send(1) + send(2), R + F(1) + send(0) + send(1) + send(2) + F("a", "b"), R + send(0) + send(1) + send(2, "ab") + F("c", 2, "a"),
      R + send(0) + send(1, "ab") + send(2, "ab") + F("c", 3), R + send(0) + send(1) + send(2) + F("b", 1, "c"), F("a") + R + send(0, "bc") + send(1, "bc") + F(2) + send(2, "bc") + F("b")]
who = lambda o: next((x[1] for x in o if x[0] == "fall" and x[1] in H), 3)
RP = [{j: (0, ("seen", 0, 0)) for j in "abc"}, {j: (1, ("seen", 0, 0)) for j in "abc"}, {j: (0, ("seen", 0, 2)) for j in "abc"}, {j: (2, ("seen", g, 0)) for j, g in zip("abc", (1, 2, 3))}, {j: (0, ("early", g)) for j, g in zip("abc", (1, 1, 4))}]
cases = [(o, rp) for o in PO for rp in RP if all(x[1][0] == "early" for x in rp.values()) or len([e_ for e_ in o[:next(i for i, e_ in enumerate(o) if e_[0] == "send" and e_[2] == 2)] if e_[0] == "send" and e_[2] == 1 or e_[0] == "fall" and e_[1] in ("a", "b", "c")]) == 3]
res = [law(mix(o, 0, who(o), ("lam", "a", "r"), {}, rp, "P"), mix(o, 1, who(o), ("lam", "a", "r"), {}, rp, "P")) for o, rp in cases]
check("the rule for Answer on the number, with true, false, split and early replies: off the stop it gives the real view in %d of %d cases" % (sum(res), len(res)), all(res))
o, rp = R + send(0) + send(1) + send(2) + F(1, "a"), RP[3]
at = lambda L, opt=(): mix(o, 0, 1, ("a", "r"), {"lam": L}, rp, "P", opt)
check("three signers with three guesses of the lock key on a false number: before the closing the real view is the same for all five keys, so a lie passes with 1/5", all(law(at(0), at(L)) for L in range(1, p)))
check("control: with no screen it shows the key", not law(at(0, ("no screen",)), at(1, ("no screen",))))
cnt = [len(mix(o + F(x), 1, 1, ("lam", "a", "r"), {}, rp, "P")) for x in "bc"]
check("the stop takes %s of 125 values, whichever signer stays" % " and ".join(str(125 - x) for x in cnt), cnt == [100, 100])
KO = [R + send(0) + send(1), R + send(0) + send(1) + F(1, "a", "b"), R + F(2) + send(0) + send(1, "ab") + F("c"), R + send(0) + F("b") + send(1, "ac") + F(3, "c")]
km = lambda o, sim, b, dl, sh, opt=(), **x: mix(o, sim, who(o), ("lam", "a"), dict(b=b, **x), {j: (dl, sh) for j in "abc"}, "K", opt)
res = [law(km(o, 0, b, 1, sh), km(o, 1, 1 - b, 1, sh)) for o in KO for b in (0, 1) for sh in (0, 2)]
check("on a false number the sums for the verdict are uniform under the wraps, whatever the bit is: %d of %d cases" % (sum(res), len(res)), all(res))
check("control: with no wraps a fallen keeper reads the bit", not any(law(km(o, 0, 0, 1, 0, ("no wrap",)), km(o, 0, 1, 1, 0, ("no wrap",))) for o in KO[1:3]))
res = [law(km(o, 0, b, 0, sh), km(o, 1, bt, 0, sh, coin=b)) for o in KO for b in (0, 1) for bt in (0, 1) for sh in (0, 2)]
check("on a true number a coin may stand for the bit on the tables: %d of %d cases" % (sum(res), len(res)), all(res))
check("control: the view does show the coin, and with one factor for both tokens the rule fails", not law(km(KO[1], 1, 0, 0, 0, coin=0), km(KO[1], 1, 0, 0, 0, coin=1)) and not law(km(KO[1], 0, 1, 0, 2, ("one factor",)), km(KO[1], 1, 1, 0, 2, ("one factor",))))


def shifts(order, mode, kind, c, A, t):
    """The key and the response. Noise is uniform, makers are helpers 1 and 2, and all tokens show once the last label closes."""
    S, R, C, out, sim = ("a", "b", "c"), (1, 2), set(), [], mode != "real" and mode != "fixed"
    k = who(order); pc = {U: V("s", U) for U in H}; s = lin(*[(1, pc[U]) for U in H])
    w = lambda a: lag(R, a, 0)
    key = Hand("s", R, S, lambda a: point(pc, 0, a), sim)
    on = lambda x: mode not in ("real", x)
    if kind == "frazil":
        eta = {a: Hand(("eta", a), (a,), S, lambda _, a=a: V("eta", a), sim) for a in R}
        E = lambda a: V("eta", a) if sim else lin(*[(1, eta[a].r(a, j)) for j in S])
        terms = {"d": lambda a: lin((1, V("n", a)), (A, V("y", a))), "y": lambda a: lin((1, V("y", a)), (-1, E(a)), (-1, V("G", a)))}
        move = {"d": lin((-c * t if on("no commit") else 0, 1)) if mode != "real" else lin((-c * t, 1), (c * t, 1)), "y": {}}
        val = lambda j: lin((c, key.share(j, w)), *[(1, eta[a].r(a, j)) for a in R], (-c if mode == "fixed" and j == "a" else 0, s))
        tot = lambda: lin((c, key.honest(w, C, s)), *[(1, eta[a].honest(lambda _: 1, C, V("eta", a))) for a in R], (-c if on("no respond") else 0, s))
        hands = [key] + list(eta.values())
    else:
        xi = {U: V("xi", U) for U in H}; blk = Hand("xi", H, S, lambda a: point(xi, 0, a), sim); w3 = lambda a: lag(H, a, 0); X = lin(*[(1, xi[U]) for U in H])
        terms = {"d": lambda a: lin((1, V("n", a)), (A, V("y", a)), (-w(a), point(xi, 0, a))), "y": lambda a: lin((w(a), point(xi, 0, a)), (-A, V("y", a)), (-1, V("G", a)))}
        move = {"d": {}, "y": {}}
        val = lambda j: lin((1, blk.share(j, w3)), (c * A, key.share(j, w)), (-c * A if mode == "fixed" and j == "a" else 0, s))
        tot = lambda: lin((1, blk.honest(w3, C, X)), (c * A, key.honest(w, C, s)), (-c * A if on("no respond") else 0, s))
        hands = [key, blk]
    if mode == "fixed" and kind == "frazil": move["d"] = {}
    hp = {x: Pad(x, R, sim) for x in terms}; sp = Pad("last", S, sim)
    ht = lambda x: (lambda: lin((1, move[x]), *[(1, terms[x](a)) for a in R if a not in C]))
    fix = lambda x, a: (lambda: lin((1, terms[x](a)), (-c * t if mode == "fixed" and kind == "frazil" and x == "d" and a == min(set(R) - {k}) else 0, 1)))
    for ev in order:
        if ev[0] == "rows":
            for hd in hands: g = hd.give(C, hd.n[0] == "eta"); out += g if hd.n[0] != "eta" else []
            out += [hp[x].send(a, fix(x, a), C, ht(x)) for x in terms for a in R if a not in C]
        elif ev[0] == "send": out.append(sp.send(ev[1], lambda j=ev[1]: val(j), C, tot))
        else:
            j = ev[1]; C.add(j)
            for hd in hands: out += hd.fall(j, C)
            if j in H:
                out += [d[U] for d in ([pc] if kind == "frazil" else [pc, xi]) for U in H if U != j]
                if j in R: out += [V("y", j), V("n", j), V("G", j)] + [x for pd in hp.values() for x in pd.fall(j, C, ht(pd.n))]
            else: out += sp.fall(j, C, tot)
    out += [V("G", a) for a in R]
    last, hon = tot(), [a for a in R if a not in C]
    gap = lin((1, ht("d")()), (-A, last), (-A, ht("y")()), (c * t, 1), *[(-A, V("G", a)) for a in hon], *[(-1, V("n", a)) for a in hon])
    return out, last, gap


SO = [o for o in O2 if o.index(("rows",)) <= 2][:24]
SO += [tuple((x[0], {2: h_}.get(x[1], x[1])) + x[2:] if x[0] == "fall" else x for x in o) for o in SO[:12] for h_ in (1, 3)]
for kind in ("frazil", "serac"):
    res = [law([shifts(o, "real", kind, c, A, t)[0]], [shifts(o, "sums", kind, c, A, t)[0]]) for o in SO for c, A, t in ((1, 2, 3), (3, 4, 1))]
    hold = lambda md: [not any(x[0] == "s" and x[1] == who(o) for x in shifts(o, md, kind, 2, 3, 1)[1] if x != 1) for o in SO]
    check("%s: shifted sums on a dummy key give the real view in %d of %d cases, and the last sum reads no hidden piece of this key" % (kind, sum(res), len(res)), all(res) and all(hold("sums")))
    check("control: with no shift of the last sum it reads one in all cases", not any(hold("no respond")))
    if kind == "frazil":
        gp = lambda md: [shifts(o, md, kind, 2, 3, 1)[2] for o in SO]
        reads = lambda g, o: any(x != 1 and (x[0] == "y" or x[0] == "s" and x[1] == who(o)) for x in g)
        check("w - (Az - ct) less the narrow noise reads no nonce, no hidden piece and no t; control: it keeps t with no shift of the commitment, and reads the key with no shift of Respond",
              not any(reads(g, o) or g.get(1, 0) for g, o in zip(gp("sums"), SO)) and all(g.get(1, 0) for g in gp("no commit")) and all(reads(g, o) for g, o in zip(gp("no respond"), SO)))
    fa = [o for o in SO if ("send", "a", 0) in o and ("fall", "a") in o and o.index(("send", "a", 0)) < o.index(("fall", "a"))]
    check("control: a shift in the message of one signer, on real pads, shows in %d of %d orders in which it falls later" % (len(fa) - ok(lambda o: law([shifts(o, "real", kind, 1, 2, 3)[0]], [shifts(o, "fixed", kind, 1, 2, 3)[0]]), fa), len(fa)),
          not any(law([shifts(o, "real", kind, 1, 2, 3)[0]], [shifts(o, "fixed", kind, 1, 2, 3)[0]]) for o in fa))


def deposits(order, sim, forms, x, fit=True):
    """Few signers: holders 1 and 2 sign, 3 deposits two products, one holder falls, and several forms read the same deposits."""
    S, C, out = (1, 2), set(), []
    y = [{U: V("y", i, U) for U in H} for i in range(2)]
    term = lambda i, a: lin((lag(H, a, 0) * point({U: {1: x[U]} for U in H}, 0, a).get(1, 0), point(y[i], 0, a)))
    hd = [Hand(("dep", i), (3,), S, lambda a, i=i: term(i, a), sim, fit) for i in range(2)]
    pads = [Pad(g, S, sim) for g in forms]; X = sum(x.values())
    val = lambda g, j: lin(*[(g[i], lin((1, term(i, j)), (1, hd[i].r(3, j)))) for i in range(2)])
    tot = lambda g: (lambda: lin(*[(g[i], lin((X, lin(*[(1, y[i][U]) for U in H])), *[(-1, term(i, a)) for a in C | {3}], (1, hd[i].honest(lambda _: 1, C, term(i, 3))))) for i in range(2)]))
    for ev in order:
        if ev[0] == "rows": out += [z for h_ in hd for z in h_.give(C)]
        elif ev[0] == "send": out += [pd.send(ev[1], lambda g=pd.n, j=ev[1]: val(g, j), C, tot(pd.n)) for pd in pads]
        else:
            C.add(ev[1]); out += [z for h_ in hd for z in h_.fall(ev[1], C)] + [d[U] for d in y for U in H if U != ev[1]]
            if ev[1] in S: out += [z for pd in pads for z in pd.fall(ev[1], C, tot(pd.n))]
    return out + [V("y", i, U) for i in range(2) for U in H]


base = (("rows",), ("send", 1, 0), ("send", 2, 0))
DO = [tuple(e_ for i, e_ in enumerate(base[:c] + (("fall", k),) + base[c:]) if not (e_[0] == "send" and e_[1] == k and i > c)) for k in H for c in range(4)]
res = [law([deposits(o, 0, g, x)], [deposits(o, 1, g, x)]) for o in DO for g in (((1, 0),), ((1, 2), (3, 1), (1, 1))) for x in ({1: 1, 2: 3, 3: 2}, {1: 0, 2: 4, 3: 4})]
check("deposits that up to three forms read, with a fall at each moment: %d of %d views equal the real ones, beside all pieces" % (sum(res), len(res)), all(res))
check("control: hand pads of a fallen helper that ignore its deposit differ", not law([deposits(DO[11], 0, ((1, 0),), {1: 1, 2: 3, 3: 2})], [deposits(DO[11], 1, ((1, 0),), {1: 1, 2: 3, 3: 2}, False)]))

print("\n4. Searches over all schedules, with falls at any moment")


def search(start, step):
    seen, todo = {start}, [start]
    while todo:
        for x in step(todo.pop()):
            if x is True: return True
            if x not in seen: seen.add(x); todo.append(x)
    return False


def lists(T, falls, L, keepers=False, test=True, order=True, masked=True, coins=None):
    """Outside Frazil. A breach is any event that Lemma 3 excludes, or a kit whose Mask closes twice."""
    coins = coins or range(len(L))
    def step(st):
        mark, at, C, cl, bits = st      # mark[j]: spent or held items; at[j][x]: steps of j in list x; cl: closed labels; bits: the verdict of each position
        nxt = []
        for j in range(T):
            if j in C: continue
            if len(C) < falls: nxt.append((mark, at, C | {j}))
            for x, pos in enumerate(L):
                done, items = at[j][x], {("c", coins[x])} | {("a", a) for a, k in pos} | {("k", k) for a, k in pos}
                put = lambda s, m=mark[j]: nxt.append((mark[:j] + (frozenset(m),) + mark[j + 1:], at[:j] + (at[j][:x] + (done | {s},) + at[j][x + 1:],) + at[j + 1:], C))
                if "L" not in done:
                    if not items & mark[j]: put("L", mark[j] | items)
                    continue
                if "end" in done or not (("L", x) in cl or keepers): continue
                for i, (a, k) in enumerate(pos):
                    if ("M", i) not in done and (i == 0 or ("M", i - 1) in done): put(("M", i))
                    if ("M", i) in done and ("A", i) not in done and (i == 0 or ("S0", i - 1) in done or not order): put(("A", i))
                    if ("A", i) in done and ("R", i) not in done: put(("R", i))
                    if ("A", i) in done and ("S0", i) not in done:
                        for b in (0, 1):
                            if keepers or not test or (("A", x, i) in cl and dict(bits)[x, i] == b):
                                keep = {("a", a2) for i2, (a2, k2) in enumerate(pos) if i2 > i and ("A", i2) not in done} | {("k", k2) for i2, (a2, k2) in enumerate(pos) if i2 > i and (("M", i2) not in done or not masked)}
                                put(("S0", i)) if b == 0 else put("end", mark[j] - keep)
        for mark2, at2, C2 in nxt:
            new = set(cl)
            for x, pos in enumerate(L):
                for s in ["L"] + [(y, i) for i in range(len(pos)) for y in "MAR"]:
                    if any(s in at2[j][x] for j in range(T)) and all(s in at2[j][x] for j in range(T) if j not in C2): new.add((s, x) if s == "L" else (s[0], x, s[1]))
            fresh = [x for s, x, *_ in new - set(cl) if s == "L"]
            for bs in itertools.product((0, 1), repeat=sum(len(L[x]) for x in fresh)):
                b2 = dict(bits); b2.update(zip([(x, i) for x in fresh for i in range(len(L[x]))], bs))
                live = lambda x, i: ("L", x) in new and not any(b2[x, i2] for i2 in range(i))
                dead = any(s[0] in "AR" and len(s) == 3 and not live(s[1], s[2]) for s in new)
                twice = any(v > 1 for v in Counter([("R", L[s[1]][s[2]][0]) for s in new if s[0] == "R"] + [("M", L[s[1]][s[2]][1]) for s in new if s[0] == "M"] + [("c", coins[s[1]]) for s in new if s[0] == "L"]
                                                   + [z for x, pos in enumerate(L) for i, (a, k) in enumerate(pos) if live(x, i) for z in (("a", a), ("k", k))]).values())
                later = any(s[0] == "M" and s[1] != x and L[s[1]][s[2]][1] in {k for a, k in L[x]} for x in fresh for s in cl)
                yield True if dead or twice or later else (mark2, at2, C2, frozenset(new), frozenset(b2.items()))
    return search((tuple(frozenset() for _ in range(T)), tuple(tuple(frozenset() for _ in L) for _ in range(T)), frozenset(), frozenset(), frozenset()), step)


FAM = [(((0, 0), (1, 1)), ((1, 1),)), (((0, 0), (1, 1)), ((1, 2),)), (((0, 0), (1, 1)), ((0, 2),)), (((0, 0), (1, 1)), ((1, 2), (0, 1))), (((0, 0),), ((0, 1),)), (((0, 0), (1, 1)), ((1, 1), (0, 0))), (((0, 0), (1, 1)), ((2, 1), (1, 2)))]
check("lists with showings, two signers and one fall: no breach in %d families of two lists, on two coins or on one; three signers and two falls: none in two" % len(FAM),
      not any(lists(2, 1, L) or lists(2, 1, L, coins=(0, 0)) for L in FAM) and not lists(3, 2, FAM[4]) and not lists(3, 2, FAM[0]))
check("control: a breach if all keepers fall, with no test of a showing, with Answers in any order, and if a masked kit is freed", lists(2, 1, FAM[0], keepers=True) and lists(2, 1, FAM[0], test=False) and lists(2, 1, FAM[0], order=False) and lists(2, 1, FAM[0], masked=False))


def ledgers(M, T, falls, at_verdict=True):
    """Servers: one ask, two attempts, each on an online set that the coordinator picks. A breach is a Release by an honest server on both attempts."""
    def play(O):
        def step(st):
            run, used, ver, rel, C = st
            for v in range(M):
                if v in C: continue
                if len(C) < falls: yield (run, used, ver, rel, C | {v})
                for a in (0, 1):
                    if v not in O[a]: continue
                    if (v, a) not in run:
                        if v not in used: yield (run | {(v, a)}, used, ver, rel, C)
                    elif (v, a) not in ver:
                        if v not in used: yield (run, used | ({v} if at_verdict else set()), ver | {(v, a)}, rel, C)
                    elif a not in rel and all(x in C or (x, a) in ver for x in O[a]) and (at_verdict or v not in used):
                        yield True if rel else (run, used | {v}, ver, rel | {a}, C)
        return search((frozenset(),) * 5, step)
    return any(play(O) for O in itertools.product(itertools.combinations(range(M), T), repeat=2))


check("one ask gives one release, at three of four servers online and one fall, and at all three of three", not ledgers(4, 3, 1) and not ledgers(3, 3, 1))
check("control: two releases with two falls among four, and with the mark at Release", ledgers(4, 3, 2) and ledgers(4, 3, 1, False))
print("%d checks failed" % len(bad))
sys.exit(1 if bad else 0)
