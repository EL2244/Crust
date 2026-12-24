"""Terms and toys of proofs/seed-engine-quantum.md.

Run: python3 engine_quantum_terms.py
All terms are base-2 logarithms.
"""
import hashlib
import random
from itertools import product
from math import asin, ceil, comb, cosh, lgamma, log, log2, sin, sinh, sqrt

q, p, P = 8380417, 1021, 330 * 2**17 * 8380417 + 1
DEL = -512.0


def add(*t):
    m = max(t)
    return m + log2(sum(2.0 ** (x - m) for x in t))


def root(x, e):
    """log2 of (2^x + sqrt(2^e))^2."""
    return 2 * add(x, e / 2)


def hc(eps, w, nu, Q, D, n):
    """Theorems 8 and 8' of the lift for witnesses of at most w entries; the smaller bound."""
    s = add(Q, n)
    g = add(eps / 2, (log2(w * nu + 2) + s + DEL) / 2)
    lam = (log2(nu + 1) + s + DEL) / 2
    a = add(1 + g + (D + Q) / 2, n + lam)
    one = 2 * add(a, add(n + eps, 1 + a + (n + eps) / 2) / 2)
    y = add(n + 2 * lam, n + eps) / 2
    two = 2 * add(log2(8 / 3) + 1 + g + (D + Q) / 2, 1 + log2(w + 3) / 2 + y)
    return min(one, two)


def luck(eps, w, nu, Q, D, n, ns):
    s = add(Q, n)
    sw = s + ns + DEL
    return root(sw / 2, add(*[hc(e, w, nu, Q, D, n) for e in eps], n + ns + DEL, sw))


def col(Q, D, n):
    return 2 + 2 * add(1.5 + (D + Q) / 2, n / 2) + add(Q, n) + DEL


def theta(Q, D, n):
    return 2 * add(1 + (D + Q) / 2, n / 2)


def c_d(D):
    ln = D * log(2)
    return 1 + min(j * sinh(ln / (2 * j)) / sqrt(cosh(ln / (2 * j))) for j in range(1, 80))


def up(x):
    return "%.1f" % (ceil(x * 10 - 1e-9) / 10)


LQ, LP, LPP = log2(q), log2(p), log2(P)
CALL = {
    "Yedoma": log2(14) + add(-256, -11 * LQ, -26 * LP),
    "cores": log2(14) + add(-256, -11 * LQ),      # the binary top at 256 bits, which bounds the ring top at 260
    "Serac": log2(14) + add(-256, log2(3) - 256, -11 * LQ, -6 * LPP),
}
TREE = 1 - 256
STEP8 = add(-11 * LQ, -256)
LINK = add(-9 * LQ, log2(q + 1) + 43 - 256, -20 * LP)
N_, NB, NS, QT, W, NU = 100, 62, 67, 76, 2**20, 2**16
THETA = log2(1.07)


def controls():
    print("controls")
    # the printed figure of nunatak-quantum.md, Table 1: luck = -54.0 at 2^128, 2^64, n = 2^80
    g = add(hc(-11 * LQ, 3, 2, 128, 64, 80), hc(log2(30) - 11 * LQ, 8, 7, 128, 64, 80))
    print("  Nunatak's luck, printed -54.0:", up(g))
    assert up(g) == "-54.0"
    print("  c_D, printed 11.26 and 21.51: %.2f %.2f" % (c_d(32), c_d(64)))
    assert "%.2f %.2f" % (c_d(32), c_d(64)) == "11.26 21.51"
    print("  eps_call:", {k: up(v) for k, v in CALL.items()}, " eps_link:", up(LINK))
    assert CALL["Yedoma"] < -249 + 0.01 and -190.1 < LINK < -189.9
    # parallel Grover search by the closed formula: one call a step with a phase oracle on the test, two calls if a query adds the value
    for Q, D, e in ((20, 8, -40), (24, 10, -44)):
        th = asin(2 ** (e / 2))
        got, two = (log2(1 - (1 - sin((2 * 2**D // k - 1) * th) ** 2) ** (2 ** (Q - D))) for k in (1, 2))
        b = hc(e, 4, 1, Q, D, 1)
        print("  Grover %.2f (phase), %.2f (two calls) <= bound %.2f; the classical count %.2f fails" % (got, two, b, Q + e))
        assert Q + e < two < got <= b < got + 0.05
    for w, nu, name in ((W, NU, "caps"), (2**72 + W, NU, "2^72 colours"), (2**100, NU, "w = n"), (2**233, NU, "control, 2^233 colours")):
        print("  luck at 2^128, 2^64, %s: %.3f" % (name, luck([CALL["Yedoma"], TREE], w, nu, 128, 64, N_, NS)))
    print("  two points of a witness share a colour: 2^%d" % (2 * log2(W) - 73))


def load():
    print("load of an opened coin (nats to spare must be positive)")
    eta = 2.0**-6
    for name, mean, beta in (
        ("weights modulo q, 2^28 ties", 256 - 9 * LQ, 2**33),
        ("weights modulo p", 256 - 20 * LP, 2**33),
        ("exponents", log2(q + 1) + 43, 31 * 68),
    ):
        spare = eta**2 * 2**mean / 3 - (beta + 513 + 8 + 260) * log(2)
        print("  %s: mean 2^%.1f, spare 2^%.1f" % (name, mean, log2(spare)))
        assert spare > 0
    tail = lambda k: (k * log(128) - lgamma(k + 1)) / log(2)
    print("  repeats of a digest at 260 bits, mean 128: 1,024 have 2^%.0f; control, 200 have a bound of 2^%.0f" % (tail(1024), tail(200)))
    assert tail(1024) < -1600 and tail(200) > -513
    short = eta**2 * 2 ** (236 - 9 * LQ) / 3 - 2**33 * log(2)
    print("  control, a coin of 236 bits: spare is negative:", short < 0)
    assert short < 0
    # toy: all gap vectors over Z_7^3 and all constants, one sum, coins of 14 and of 3 bits
    rnd = random.Random(1)
    for bits in (14, 3):
        tab = [[rnd.randrange(7) for _ in range(3)] for _ in range(2**bits)]
        worst = 0
        for gap in product(range(7), repeat=3):
            if any(gap):
                cnt = [0] * 7
                for lam in tab:
                    cnt[sum(a * b for a, b in zip(lam, gap)) % 7] += 1
                worst = max(worst, max(cnt))
        print("  toy, coin of %d bits: worst share %.3f of 1/7" % (bits, worst / 2**bits * 7))
        assert (worst / 2**bits * 7 < 1.12) == (bits == 14)


def late_keys():
    """A false row passes if weight * error vanishes. The cheater picks its seed after the weights, unless a later salt is hashed."""
    k, runs, rnd = 251, 400, random.Random(2)

    def h(*a):
        return int.from_bytes(hashlib.shake_256(repr(a).encode()).digest(8), "big") % k

    wins = {True: 0, False: 0}
    for salted in (True, False):
        for r in range(runs):
            w1, w2 = h("name", r, 0, 1), h("name", r, 0, 2)  # the one call of H' that the cheater makes
            seed = next(s for s in range(10**5) if (w1 + w2 * h("F", s, r)) % k == 0 or w2 == 0)
            salt = rnd.randrange(1, 2**32) if salted else 0
            a, b = h("name", r, salt, 1), h("name", r, salt, 2)
            wins[salted] += (a + b * h("F", seed, r)) % k == 0
    print("late keys: false rows that pass in %d runs: with the salt %d, without %d" % (runs, wins[True], wins[False]))
    assert wins[True] < 10 and wins[False] > 0.98 * runs


def table_luck():
    print("Table: luck and its parts, n = 2^%d" % N_)
    print("  Q D | Yedoma chain, tree, luck | cores luck | Serac luck | Col | both coins hashed | search")
    for Q, D in ((96, 64), (128, 40), (128, 64), (128, 96), (128, 128)):
        y = luck([CALL["Yedoma"], TREE], W, NU, Q, D, N_, NS)
        c = luck([CALL["cores"], TREE, STEP8], W, NU, Q, D, N_, NS)
        s = luck([CALL["Serac"], TREE, STEP8], W, NU, Q, D, N_, NS)
        print("  %d %d | %s %s %s | %s | %s | %s | %s | %d" % (
            Q, D, up(hc(CALL["Yedoma"], W, NU, Q, D, N_)), up(hc(TREE, W, NU, Q, D, N_)), up(y), up(c), up(s),
            up(col(Q, D, N_)), up(min(0, hc(LINK, W, NU, Q, D, N_))), min(0, D + Q - 225)))
    print("  with no query: links %s, tests %s" % (up(log2(1.02) + NB + LINK), up(QT + add(-256, -11 * LQ))))
    h, lk, te = add(128 + CALL["Yedoma"], log2(3) - 256), NB + LINK, QT + add(-256, -256, -11 * LQ)
    print("  classical, 2^128 calls: hashed coins %s, links %s, all static %s, under falls %s" % (up(h), up(lk), up(add(h, lk, te, log2(3) - 128)), up(add(h, lk, te, 2 - 128))))
    print("  Corollary 2, a sum over 2^62 seeds: %s at depth 2^40, %s at 2^64" % tuple(up(min(0, 62 + theta(128, D, N_) - 256)) for D in (40, 64)))


def yedoma(N, f, Q, D, priced, named=False, R=0, call=None, phases=False):
    """Bounds with the stock term and the core's statistical terms put to zero, for 2^R set-ups."""
    n, s = N_, add(Q, N_)
    u, v = (D + Q) / 2 - 128, s / 2 - 128
    adv = 2 + 2 * u if priced else -1e9
    nct, sets = R + log2(N * (N - 1)), log2(comb(N, f))
    seeds, th = R + sets, theta(Q, D, n)
    lk = luck([call or CALL["Yedoma"], TREE], W, NU, Q, D, n, NS)
    rest = add(col(Q, D, n), QT + add(-256, -256, -11 * LQ), log2(1.02) + NB + LINK, -256)
    x0 = add(1 + (D + Q + n + DEL) / 2, (s + n + DEL) / 2)
    e0 = add(1 + 2 * n + DEL, s + n + DEL, nct - 174.8, 2 * nct - 256)
    keys = nct  # PRF terms of pair keys: each end of a pair may hold a key of its own
    wrap = lambda e1, x, e: root(x0, add(e0, e1, root(x, e)))

    def static(honest, ef):
        kem = R + log2(honest * (honest - 1)) + adv
        if named:
            return wrap(kem, -1e9, add(rest, ef, 1 + th - 256))
        return wrap(kem, add(2 + u, 1.5 + nct + v), add(rest, ef, add(log2(5) + n, 2 * nct) - 256))

    ora = log2(3) + th - 256
    st_prf, st_ora = add(lk, static(N, R + log2(N * (N - 1) + 1) + adv)), add(lk, static(N, ora))
    guess = add(lk, log2(comb(N, 2)) + static(N - f, ora), *[log2(comb(N, j)) + static(N - j, ora) for j in range(f + 1)])
    # falls
    kem = nct + adv
    if phases:
        y = add(kem, nct + th - 255)
        xk, ek = 1 + (log2(2 * f + 1) + y) / 2, add(1 + kem, nct + th - 255, 2 * nct - 256)
    elif named:
        a = 2 + Q - 256 + 0.01
        xk = add(log2(c_d(D)) + kem / 2, 2 + (D + a) / 2)
        ek = add(1 + kem, root(1 + (D + a) / 2, 2 + n - 256 + 0.01))
    else:
        xk = add(log2(c_d(D)) + kem / 2, 2 + u + (1 + nct) / 2)
        ek = add(1 + kem, nct + th - 255, 2 * nct - 256)
    x1 = add(1.5 + u, v + nct / 2, 1 + u, v + seeds / 2, x0)
    e1 = add(2 + n - 256, s + add(nct, seeds) - 256, 2 * add(nct, seeds) - 256, e0)
    pads = add(lk, wrap(ek, add(xk, x1), add(e1, rest)))
    P_ = log2(N / (N - f)) + THETA
    passed = add(lk, wrap(ek, add(xk, x1), add(e1, rest, P_ + root(add(x1, xk, x0), add(e1, ek, rest, e0)))))
    tested = add(lk, wrap(ek, add(xk, x1), add(e1, rest, P_ + root(add(x1, x0), add(e1, ek, rest, e0)))))
    cell = sets + log2(1 + 2**THETA) + add(rest, R + log2((N - f) * (N - f - 1) + 1) + adv)
    plain = add(lk, wrap(ek, xk, add(cell, keys + adv, P_ + root(add(xk, x0), add(ek, e0)))))
    return st_prf, st_ora, guess, pads, passed, tested, plain


def table_yedoma():
    rows = ((3, 1), (5, 2), (10, 3), (17, 8), (25, 8), (25, 12))
    for priced in (False, True):
        print("Table: Yedoma, Q = 2^128,", "priced at 4u^2" if priced else "advantages put to zero")
        print("  N f D | static PRF, static oracle | guess | Theorem 2 | 3 (a) | 3 (a) with tests | 3 (b) | named: static, Theorem 2, 3 (a), 3 (b) | Theorem 2 by phases")
        for N, f in rows:
            for D in (40, 64):
                r, m = yedoma(N, f, 128, D, priced), yedoma(N, f, 128, D, priced, True)
                print("  %d %d %d | %s %s | %s | %s | %s | %s | %s | %s %s %s %s | %s" % (
                    N, f, D, *[up(min(0, x)) for x in r], up(m[1]), up(m[3]), up(m[4]), up(m[6]), up(yedoma(N, f, 128, D, priced, phases=True)[3])))
    c12 = log2(14) + add(-256, -12 * LQ, -26 * LP)
    a, b = yedoma(25, 8, 128, 64, False), yedoma(25, 8, 128, 64, False, call=c12)
    print("  one more degree modulo q, 8 of 25: eps_call %.1f, static %.1f, Theorem 2 %.1f bits" % (CALL["Yedoma"] - c12, a[1] - b[1], a[3] - b[3]))
    for D in (40, 64):
        first = lambda k, pr, nm=False: next((R for R in range(60) if yedoma(25, 8, 128, D, pr, nm, R)[k] > D + 128 - 225), None)
        print("  log2 of the set-ups at which the bound passes the search, 8 of 25, D %d: Theorem 2 %s, priced %s, named %s; static %s, priced %s" % (
            D, first(3, False), first(3, True), first(3, False, True), first(1, False), first(1, True)))


def table_cores():
    print("Table: further terms of signers on cores, one key, Q = 2^128, 2^67 attempts, 25 holders")
    Q, A, T = 128, 67, log2(25)
    for D in (40, 64):
        s, th = add(Q, N_), theta(Q, D, N_)
        u, v = (D + Q) / 2 - 128, s / 2 - 128
        sw = s + A + 1 - 3072
        print("  D %d: keys at a = 5: %s, at a = 30: %s; fresh bytes %s; ExpandS %s; tags %s; locks x^2 %s; matrix, two pairs %s" % (
            D, up(log2(5) + th - 256), up(log2(30) + th - 256), up(T + A + th - 384), up(T + A + th - 512), up(A + T + add(-11 * LQ, -256)),
            up(2 + D + Q - 11 * LQ), up(root(v, add(2 * v, root(v, 2 * v))))))
        print("        programming: Nunatak %s; Serac x^2 %s, its cross term at Y = 2^-99 %s" % (up(1 + A + (s - 4604) / 2), up(sw), up(1 + (sw - 99) / 2)))
        print("        AES keys with no name, 2^63 and 2^68 of them: %s, %s; seven that share a block: %s" % (up(min(0, 63 + th - 256)), up(min(0, 68 + th - 256)), up(log2(7) + th - 256)))
        nct = log2(600)
        xs = add(2 + u, 1.5 + nct + v)
        rest = lambda a: add(col(Q, D, N_), col(Q, D, N_), th + DEL, QT - 251.9, log2(1.02) + NB + LINK, log2(a) + th - 256, T + A + th - 384, add(log2(5) + N_, 2 * nct) - 256)
        tags, pts = (luck([CALL["cores"], TREE] + x, W, NU, Q, D, N_, NS) for x in ([], [STEP8]))
        z = add(luck([CALL["Serac"], TREE, STEP8], W, NU, Q, D, N_, NS), root(add(xs, 1 + (D + Q - 11 * LQ) / 2), rest(5)))
        print("        all oracle terms: Nunatak with tags %s, with points %s; the plain form at a = 30 %s; Serac %s; search %d" % (
            up(add(tags, root(xs, rest(5)))), up(add(pts, root(xs, rest(5)))), up(add(tags, root(xs, rest(30)))), up(z), D + Q - 225))


controls()
load()
late_keys()
table_luck()
table_yedoma()
table_cores()
