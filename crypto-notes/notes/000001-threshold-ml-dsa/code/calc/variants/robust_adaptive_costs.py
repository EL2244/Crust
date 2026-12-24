"""Prices of falls and quantum queries for the robust signers on seeds (proofs/robust-seeds-adaptive.md).

Run:  python3 robust_adaptive_costs.py          (seconds)
Bits lost by a guess and by the theorems, the margin of known errors, the terms that add, work on slower streams, and the quantum terms.
"""
import os
import sys
import types
from itertools import product
from math import comb, exp, log, log2, sqrt

QT = types.ModuleType("terms")      # the rules of the lift, without its tables
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "engine_quantum_terms.py")).read().split("\ncontrols()")[0], QT.__dict__)
add, root, q, bad = QT.add, QT.root, 8380417, []


def check(text, ok):
    print(("ok   " if ok else "FAIL ") + text, flush=True)
    if not ok: bad.append(text)


SIZES = [(3 * f + 1, f) for f in (1, 2, 3, 4, 5, 6, 8)]
guess = lambda N, f: log2(sum(comb(N, j) for j in range(f + 1)))

# ---- Frazil, row 3, and Serac, with the constants of their adaptive files
def frazil(k, cells=1):
    p0, a = exp(-9.13 * 0.0583), 256
    eps = 2 ** -42.4 + 2.0 ** -52 + 2 * 2 ** -68.1
    big = 1.01 * p0 * (2 * 2 ** -61.4 / a + 2 ** -68.1 + a * eps ** 2 * (1 + p0 / 2 / (1 - p0)))
    return 2.0 ** 65 * big / log(2) + (k + log2(cells)) / a + log2(1.0018)


P = 330 * 2 ** 17 * q + 1
L, B = 2 ** 17 / (9 * 320 * q / 2 ** 17), 843 / (3 * 480 * q / 2 ** 17)      # the widest circle and the highest pass rate
top, kappa = exp(-9.05 * B + 2.0 ** -17), (1 + 2.0 ** -23) ** 1280 * (P / (329 * 2 ** 40)) ** 2
eps1 = 24.5 * L / P + L / 2 ** 42      # the errors of one piece of r and one of the kit, in nats


def serac(k, cells=1, more=eps1):
    eps = 2.0 ** -41.5 + more * 1.001 + 2.0 ** -69.5 + 2 * 2.0 ** -68.7 + 2.0 ** -100
    one = lambda a: 2.0 ** 65 * 1.01 * (2 * a * 2.0 ** -81.5 + 2.0 ** -68.7 + a * eps * eps * (1 + top / (2 * (1 - top)))) / log(2) + (k + log2(cells)) / a
    return min(one(a) for a in range(2, 1025)) + log2(kappa) + 2.0 ** -17 / log(2)


print("1. Bits lost on the stock signer or on key-only forgery")
check("control: Frazil under falls among 25 with 8 corrupt loses %.3f on row 3, under the 0.79 printed for the worst row" % frazil(128, comb(25, 8)), 0.7 < frazil(128, comb(25, 8)) <= 0.79)
check("control: Serac under falls loses %.3f and %.3f there (printed 0.334 and 0.397)" % (serac(128, comb(25, 8), 0), serac(192, comb(25, 8), 0)), abs(serac(128, comb(25, 8), 0) - 0.334) < 1e-3 and abs(serac(192, comb(25, 8), 0) - 0.397) < 1e-3)
check("one piece of r and one of the kit move the pass rate by 2^%.1f nat, and the coin on all pieces costs %.3f bit among 25" % (log2(eps1), serac(128, comb(25, 8)) - serac(128, comb(25, 8), 0)), eps1 < 2.0 ** -42)
print("   N; f | guess | Frazil: static, falls at 2^-128; 2^-192 | Serac: static, falls at 2^-128; 2^-192 | far ends under the guess")
for N, f in SIZES:
    n, g = comb(N, f), guess(N, f)
    print(f"   {N}; {f} | %.2f | %.3f, %.3f; %.3f, %.3f | %.3f, %.3f; %.3f, %.3f | %.0f, %.0f" % (
        g, frazil(128), frazil(128, n), frazil(192), frazil(192, n), serac(128, 1, 0), serac(128, n), serac(192, 1, 0), serac(192, n), g - 94, g - 99 + 0.01))

print("\n2. Frazil's known error: all pieces of a kit by Hoeffding's bound, less the marked one, on 2^19 items of a name")
name = lambda n, drop: 1 + 19 - 2 * (10.9 * sqrt(n) - drop) ** 2 / n / log(2)
out = {N: "none" if comb(N, f) - 1 <= 10.9 * sqrt(comb(N, f)) else "%.1f" % name(comb(N, f), 1) for N, f in SIZES}
check("log2 of the chance for a name: %s; control: ten steps less give %.1f among 13" % (out, name(715, 10)), all(x == "none" or float(x) < -320.4 for x in out.values()) and name(715, 10) > -319)

print("\n3. Terms that add, log2, at 2^128 calls, 2^64 signatures and batches, 2^76 tests, one set-up and one key, with no advantage against ML-KEM or ML-DSA-87")
call, link = 14 * (2.0 ** -256 + q ** -11.0 + 1021 ** -26.0), q ** -9.0 + 1021 ** -20.0 + (q + 1) * 2.0 ** (43 - 256)
once, tests, lk, key, th = 3 * 2.0 ** -256 + 2.0 ** 128 * call, 2.0 ** 76 * (2.0 ** -256 + q ** -11.0), 2.0 ** 64 * link, 2.0 ** -128, 1.07
core, more = 2.0 ** -123.6, 3 * 2.0 ** (66.4 - 214)
static = once + tests + lk + th * core + 6 * key
falls = once + tests + lk + th * (core + more) + 7 * key
check("robust Yedoma: static %.2f, under falls %.2f; the new term of the bracket %.1f" % (log2(static), log2(falls), log2(more)), log2(falls) < -120)
print("   the guess, with hashed coins outside its factor:", {N: "%.1f" % log2(once + 2 ** guess(N, f) * (static - once)) for N, f in SIZES})
print("   layout (d) under all seeds among 25, 2^24 values a seed and signature: 2^%.0f" % (64 + 24 + log2(comb(25, 8)) - 277))

print("\n4. If Band went under words from all online parties: bytes more for the busiest party per signature")
import exact_seeds_costs as EC
a, y, _, _, e3 = EC.wave(1)
out = {}
for N, f in SIZES:
    sh, mean = EC.BAND[f] if f in EC.BAND else EC.band(f + 1)
    out[N] = "%.0f" % (e3 * sh * mean * 23 / 8 * (1 - (f + 1) / N))
print("  ", out)

import _cores as CO
import _sets_yedoma_costs as SY
from _sets_yedoma import Par


def work(slow):      # robust Yedoma with its streams slower by a factor. A further sharing of pieces that are drawn reads no stream and keeps its time.
    R = SY.Robust(Par(65)); R.rate, R.again, R.form = CO.AES / slow, 1 / slow, SY.FORM / slow
    return {N: (R.rrow(N, f)["secs"], R.rrow(N, f, 2 * f + 1)["secs"]) for N, f in SIZES}


w1, w10 = work(1), work(10)
check("control: the script gives %.0f and %.0f core-seconds among 25 (printed about 95 and 130)" % w1[25], abs(w1[25][0] - 95) < 3 and abs(w1[25][1] - 130) < 3)
check("control: at the rate of Keccak the slower streams give the row of sets_yedoma_costs.py", abs(work(CO.AES / SY.KMAC)[25][0] - SY.Robust(Par(65), keccak=True).rrow(25, 8)["secs"]) < 1e-6)
print("   core-seconds with streams ten times slower, calm and f left out, and the factor in calm:", {N: "%.3g, %.3g, %.1f" % (*w10[N], w10[N][0] / w1[N][0]) for N, _ in SIZES})
import names_noclock_costs as NK      # after the rows above, since it adds codes under keys of its own


def no_clock(slow, rate=CO.AES, again=NK.AGAIN):      # the form with no clock among 25 in calm, in the same way
    CO.AES, NK.AGAIN = rate / slow, again / slow
    secs = NK.stateful(25, 8)["secs"]
    CO.AES, NK.AGAIN = rate, again
    return secs


c1, c10 = no_clock(1), no_clock(10)
check("control: the form with no clock takes %.0f core-seconds among 25 in calm (printed 170)" % c1, abs(c1 - 170) < 3)
print("   with streams ten times slower: %.0f, a factor of %.1f" % (c10, c10 / c1))

print("\n5. Quantum terms, log2, at n = 2^100, one set-up and one key, by the ledger of proofs/seed-engine-falls-quantum.md")
NONE, LQ, n = -1e9, QT.LQ, QT.N_
PF = 60392640 * q + 1
LUCK = {"Yedoma": [QT.CALL["Yedoma"], QT.TREE], "Serac": [QT.CALL["Serac"], QT.TREE, QT.STEP8],
        "Frazil": [add(log2(14) + add(-256, log2(3) - 256, -11 * LQ, -6 * log2(PF)), 1 - 6 * log2(PF))]}


def closed(m, N, Q, D):
    """One closed chain: 2^m points out of reach of queries, and witnesses of N + 2 entries that name at most N heads each."""
    s = add(Q, n)
    return 2 * add((m + add(-11 * LQ, s - 512)) / 2, 1 + (D + Q + log2(2 + N * (N + 2)) + s - 512) / 2, n + (log2(N + 1) + s - 512) / 2)


def terms(name, N, f, Q, D, robust=True, priced=False, tag=True, form="weak", mB=1):
    """form: weak tests, named inputs or phases under falls, or the guess of the set on an estimate of the static bound.
    mB: the keys k_B that one label does not tell apart. The estimate for the guess charges the search for one key, Theta 2^-256, once for each of them."""
    s, th, T, A, static = add(Q, n), QT.theta(Q, D, n), log2(N), 65 if name == "Frazil" else 67, form == "guess"
    u, v, adv = (D + Q) / 2 - 128, s / 2 - 128, 2 + D + Q - 256 if priced else NONE
    nct, n0, col = log2(N * (N - 1)), log2(comb(N, f)), QT.col(Q, D, n)
    lk = QT.luck(LUCK[name], QT.W, QT.NU, Q, D, n, QT.NS)
    x0 = add(1 + (D + Q + n - 512) / 2, (s + n - 512) / 2)
    e0 = add(1 + 2 * n - 512, s + n - 512, nct - 174.8, 2 * nct - 256)
    wrap = lambda e, x, y: root(x0, add(e0, e, root(x, y)))
    rest = [76 + add(-256, -256, -11 * LQ)] + ([] if name == "Frazil" else [log2(1.02) + QT.NB + QT.LINK, -256]) + ([A - 250, A + T - 254] if name == "Serac" else [])
    xs = []
    if name != "Yedoma":      # shut values, and the bracket with its far end
        el = -11 * LQ if name == "Serac" else -255
        long = robust or name == "Frazil"
        xs += [1 + (D + Q + add(el, n - 512 if long else NONE)) / 2] + ([n + (1 + s - 512) / 2] if long else [])
        sw = s + A + (1 - 3072 if name == "Serac" else add(-512, -627))
        known = QT.luck([(0 if static else guess(N, f)) - 319], QT.W, QT.NU, Q, D, n, QT.NS)
        y = 68 - 167 if name == "Serac" else add(known, n - 512, A - 370, 66 - 160)
        rest += [n + el, col, th - 512, 0.01 + add(-216, root((1 + sw) / 2, add(y, 1 + sw)))]
    if robust:      # the keys k_B (2^23), the level of layer keys, own keys with their bytes, tallies, tokens and tags
        levels = 1 if name == "Yedoma" else 2
        if static: rest += [log2(levels - 1 + mB) + th - 256]
        else: xs += [1 + u + log2(mB) / 2] + [1 + u] * (levels - 1) + [v + 11.5]; rest += [n + log2(1 + mB) - 256, s + 23 - 256, 46 - 256]
        xs += [1 + (D + Q + T + n - 512) / 2]; rest += [T + 2 * n - 512, root(1 + u, add(n - 256, col, T + closed(76, N, Q, D)))]
        if name == "Serac": rest += [th - 256]
        if name == "Frazil":      # tags on reject keys: Lemma 8, or the sum of all masses
            m = 0 if tag else A + log2(2 * f + 1); xs += [v + m / 2]; rest += [s + m - 256]
    if static:
        cell = lambda h: wrap(log2(h * (h - 1)) + adv, add(2 + u, 1.5 + nct + v, *xs), add(*rest, col, log2(3) + th - 256, add(log2(5) + n, 2 * nct) - 256))
        pair = wrap(1 + adv, add(2 + u, 1.5 + nct + v), add(log2(3) + th - 256, col, add(log2(5) + n, 2 * nct) - 256))
        return add(lk, log2(comb(N, 2)) + pair, *[log2(comb(N, j)) + cell(N - j) for j in range(f + 1)])
    k, a = nct + adv, 2 + Q - 256 + 0.01
    xk, ek = {"weak": (add(log2(QT.c_d(D)) + k / 2, 2 + u + (1 + nct) / 2), add(1 + k, nct + th - 255, 2 * nct - 256)),
              "named": (add(log2(QT.c_d(D)) + k / 2, 2 + (D + a) / 2), add(1 + k, root(1 + (D + a) / 2, 2 + n - 256 + 0.01))),
              "phases": (1 + (log2(2 * f + 1) + add(k, nct + th - 255)) / 2, add(1 + k, nct + th - 255, 2 * nct - 256))}[form]
    n1, n2, ns = add(nct, T), add(n0, 14, log2(comb(N, 2)), T), NONE if robust or name == "Yedoma" else T + A
    x2 = add(1.5 + u, 1 + u, v + n1 / 2, v + n2 / 2, (s + ns - 384) / 2, x0)
    e2 = add(2 + n - 256, s + add(n1, n2) - 256, 2 * add(n1, n2) - 256, add(s, ns) + ns - 384, e0, col)
    return add(lk, wrap(ek, add(xk, x2, *xs), add(e2, *rest)))


ctl = [QT.up(terms(x, 25, 8, 128, 64, False, form=y)) for y in ("weak", "named") for x in LUCK]
check("control: with no new step the rule gives %s at 8 of 25 (printed -49.3, -49.2, -49.2, and named -54.5, -53.9, -54.1)" % ctl, ctl == ["-49.3", "-49.2", "-49.2", "-54.5", "-53.9", "-54.1"])
# log2 of 1 / k for each ring of an account: proofs/exact-robust.md, specs/frazil-robust.md (section 3) and proofs/serac-robust.md (Lemma 1). A Galois ring counts by its residue field.
# A ring costs 15 / k a call under pairs of weights. The specification of robust Frazil weighs the rows of e_u by powers, at 257 / k on their ring (proofs/frazil-robust.md, after Theorem 4).
RINGS = {"Yedoma": (-256, -11 * LQ, -26 * QT.LP), "Serac": (-256, -11 * LQ, -256, -256, -256, -6 * QT.LPP), "Frazil": (-256, -11 * LQ, -26 * QT.LP, -256, -256, -6 * log2(PF)),
         "Frazil as specified": (-256, -11 * LQ, -26 * QT.LP, log2(257 / 15) - 256, -256, -6 * log2(PF))}
for D in (64, 40):
    th = QT.theta(128, D, n)
    accounts = ", ".join("%s %s" % (x, QT.up(add(*[QT.hc(log2(15) + k, QT.W, QT.NU, 128, D, n) for k in rings]))) for x, rings in RINGS.items())
    print("   2^128, 2^%d among 25: tallies %s, their closed chains %.0f, accounts summed over the rings: %s; tags of 16 and 32 bytes %.0f and %.0f, the coordinator's bytes %.0f" % (
        D, QT.up(root(1 + (D + 128) / 2 - 128, add(n - 256, QT.col(128, D, n), log2(25) + closed(76, 25, 128, D)))), log2(25) + closed(76, 25, 128, D),
        accounts, th - 127, th - 255, log2(3) + th - 256))
print("   the term for m_B keys under one label, 4 m_B u^2, meets the search among challenges at m_B = 2^%d" % (128 + 64 - 225 - (2 + 128 + 64 - 256)))
print("   Q, D, N, signer | the form that aborts; robust; the guess | named | priced: weak tests, phases, the guess | search among challenges")
for Q, D in ((128, 64), (128, 40)):
    for N, f in ((4, 1), (7, 2), (10, 3), (13, 4), (25, 8)):
        for x in LUCK:
            t = lambda **k: QT.up(terms(x, N, f, Q, D, **k))
            note = " | tags by the sum of all masses " + t(tag=False) if x == "Frazil" else ""
            print(f"   {Q}, {D}, {N}, {x} | {t(robust=False)}; {t()}; {t(form='guess')} | {t(form='named')} | {t(priced=True)}, {t(priced=True, form='phases')}, {t(priced=True, form='guess')} | {D + Q - 225}{note}")
COLUMNS = {"robust": {}, "named": dict(form="named"), "guess": dict(form="guess"), "priced weak": dict(priced=True), "priced phases": dict(priced=True, form="phases"), "priced guess": dict(priced=True, form="guess")}
rise = lambda k: max(terms(x, N, f, 128, 64, mB=2, **k) - terms(x, N, f, 128, 64, **k) for x in LUCK for N, f in ((4, 1), (13, 4), (25, 8)))
step = max(float(QT.up(terms(x, N, f, 128, 64, mB=2, **k))) - float(QT.up(terms(x, N, f, 128, 64, **k))) for k in COLUMNS.values() for x in LUCK for N, f in ((4, 1), (13, 4), (25, 8)))
print("   the largest rise of a term of Table 2 at m_B = 2, by column:", ", ".join("%s %.3f" % (c, rise(k)) for c, k in COLUMNS.items()) + "; of a printed entry %.1f" % step)
# Lemma 8 on eight cells in two classes: a phase query, a measured branch, a write, a second query and a second write
import numpy as np
tabs = np.array(list(product((1, -1), repeat=8)))
query = lambda psi: psi * np.repeat(tabs, 2, 1)      # one row for each table, one column for each input and work bit
keep = lambda psi, x: (psi + psi[np.arange(256) ^ (128 >> x)]) / 2      # the projection that averages over cell x
lost = lambda psi, x: (abs(psi - keep(psi, x)) ** 2).sum()


def writes(start, U, V, twice=False):
    """Gamma of world 0 and Lambda of the third run. The work bit b after U names the first class, and V[x] acts once cell x has shown. twice: the second write is in the same class."""
    psi, out = query(np.tile(start / 16.0, (256, 1))) @ U, [0.0, 0.0]
    for b in (0, 1):
        part = psi * (np.arange(16) % 2 == b)
        for x in range(4 * b, 4 * b + 4):
            for third in (0, 1):
                late, c = query((keep(part, x) if third else part) @ V[x]), b if twice else 1 - b
                out[third] += lost(part, x) / 4 + sum(lost(late, y) for y in range(4 * c, 4 * c + 4)) / 16
    return out


rnd = np.random.default_rng(1)
turn = lambda: (lambda u, r: u * (np.diag(r) / abs(np.diag(r))))(*np.linalg.qr(rnd.normal(size=(16, 16)) + 1j * rnd.normal(size=(16, 16))))      # a uniform unitary
mix = lambda: np.eye(16)[rnd.permutation(16)]
runs = [writes(turn()[0], U(), [V() for _ in range(8)]) for U, V in product((turn, mix), repeat=2) for _ in range(50)]
move = lambda to: np.eye(16)[[2 * to(i // 2) + i % 2 for i in range(16)]]      # input x goes to input to(x)
flat = np.array([.5, 0] * 4 + [0] * 8)
best, same = writes(flat, np.eye(16), [move(lambda x: x ^ 4)] * 8), writes(flat, np.eye(16), [move(lambda x: x ^ 1)] * 8, True)
check("two queries and one write of mass 1/4 in each class, against s w = 0.5: Gamma %.3f to %.3f and Lambda %.3f to %.3f on 200 drawn players, %.3f and %.3f on the best one; control, two writes in one class: %.3f and %.3f"
      % (min(x[0] for x in runs), max(x[0] for x in runs), min(x[1] for x in runs), max(x[1] for x in runs), *best, *same), max(map(max, runs + [best])) < 0.5001 and np.allclose(best, (0.5, 0.4375)) and np.allclose(same, (0.75, 0.625)))
print("\n6. The form with no clock, log2 at 2^128 calls")
hashed, other = 2.0 ** (128 - 248) + 3 * 2.0 ** -256, 2.0 ** 76 * (2.0 ** -256 + q ** -11.0) + 1.013 * core + 4 * key      # a call lies under one kind of name
every = lambda N, f, dq=11, dp=26, lead=False: 1 + add(-dq * LQ + (0 if lead else log2(comb(N, f))), log2(comb(N, f)) + add(-dp * QT.LP, -320))
both = lambda N, f, **k: (QT.up(log2(hashed + other + more + key + 2.0 ** (128 + every(N, f, **k)))), QT.up(log2(hashed + 2.0 ** (128 + every(N, f, **k)) + 2 ** guess(N, f) * other)))
print("   static %s | N: a check by all for a call; all terms, the guess; the same with leaders; with degrees 12 and 28; quantum at depth 2^64, and with these degrees" % QT.up(log2(hashed + other)))
for N, f in SIZES:
    print("   %d: %s; %s, %s; %s, %s; %s; %s, %s" % (N, QT.up(every(N, f)), *both(N, f), *both(N, f, lead=True), both(N, f, dq=12, dp=28)[0],
          QT.up(QT.hc(every(N, f), QT.W, QT.NU, 128, 64, n)), QT.up(QT.hc(every(N, f, 12, 28), QT.W, QT.NU, 128, 64, n))))
# a check by all among seven, modulo 101, on three slots: the share of errors that fit after the adversary picks two victims
m, H7, S3 = 101, range(1, 8), (0, 100, 99)
from itertools import combinations
forms = [[pow(int(np.prod([(a - j) % m for j in H0], dtype=object)) % m, -1, m) for a in S3] for H0 in combinations(H7, 5)]
errs = [e for e in product(range(m), repeat=2)]
fixed = sum((forms[0][0] + forms[0][1] * a + forms[0][2] * b) % m == 0 for a, b in errs) / len(errs)
picked = sum(any((x[0] + x[1] * a + x[2] * b) % m == 0 for x in forms) for a, b in errs) / len(errs)
check("among seven a false sum fits for a fixed set in %.4f of the cases, and for the best of 21 sets in %.3f, under the union %.3f" % (fixed, picked, 21 / m), abs(fixed - 1 / m) < 1e-9 and 15 / m < picked <= 21 / m)
print("%d checks failed" % len(bad))
sys.exit(1 if bad else 0)
