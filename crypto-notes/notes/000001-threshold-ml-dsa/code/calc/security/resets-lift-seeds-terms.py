"""Terms of proofs/resets-lift-seeds.md (the sealed engine against quantum queries and under falls).

Run: python3 resets-lift-seeds-terms.py
All terms are base-2 logarithms. The formulas for luck, Col, Theta and c_D are those of
variants/engine_quantum_terms.py, and three of its printed figures serve as controls.
"""
import random
from itertools import product
from math import ceil, comb, cosh, log, log2, sinh, sqrt

q, p, P = 8380417, 1021, 330 * 2**17 * 8380417 + 1
DEL, NONE = -512.0, -1e9


def add(*t):
    m = max(t)
    return m + log2(sum(2.0 ** (x - m) for x in t))


def root(x, e):
    """log2 of (2^x + sqrt(2^e))^2."""
    return 2 * add(x, e / 2)


def hc(eps, w, nu, Q, D, n):
    s = add(Q, n)
    g = add(eps / 2, (log2(w * nu + 2) + s + DEL) / 2)
    lam = (log2(nu + 1) + s + DEL) / 2
    a = add(1 + g + (D + Q) / 2, n + lam)
    one = 2 * add(a, add(n + eps, 1 + a + (n + eps) / 2) / 2)
    y = add(n + 2 * lam, n + eps) / 2
    two = 2 * add(log2(8 / 3) + 1 + g + (D + Q) / 2, 1 + log2(w + 3) / 2 + y)
    return min(one, two)


def luck(eps, Q, D, n, ns):
    s = add(Q, n)
    sw = s + ns + DEL
    return root(sw / 2, add(*[hc(e, W, NU, Q, D, n) for e in eps], n + ns + DEL, sw))


def col(Q, D, n):
    return 2 + 2 * add(1.5 + (D + Q) / 2, n / 2) + add(Q, n) + DEL


def theta(Q, D, n):
    return 2 * add(1 + (D + Q) / 2, n / 2)


def c_d(D):
    ln = D * log(2)
    return 1 + min(j * sinh(ln / (2 * j)) / sqrt(cosh(ln / (2 * j))) for j in range(1, 80))


def up(x):
    return "%.1f" % (ceil(min(0, x) * 10 - 1e-9) / 10)


LQ, LP, LPP = log2(q), log2(p), log2(P)
CALL = {
    "Yedoma": log2(14) + add(-256, -11 * LQ, -26 * LP),
    "cores": log2(14) + add(-256, -11 * LQ),
    "Serac": log2(14) + add(-256, log2(3) - 256, -11 * LQ, -6 * LPP),
}
TREE, STEP8 = 1 - 256, add(-11 * LQ, -256)
LINK = add(-9 * LQ, log2(q + 1) + 43 - 256, -20 * LP)
N_, NB, NS, QT, W, NU = 100, 62, 67, 76, 2**20, 2**16
THETA = log2(1.07)


def readings(M, f):
    return (M - f) // (M - 2 * f)


class Setting:
    """One setting: N holders, all online and guards, 2^R names of set-ups for a pair, 2^t tests, 2^ns salts."""

    def __init__(s, N, f, D, Q=128, R=0, priced=False, named=True, summed=False, noted=False, t=QT, ns=NS, n=N_, nb=NB):
        s.N, s.f, s.D, s.Q, s.R, s.named, s.n, s.ns = N, f, D, Q, R, named, n, ns
        s.s = add(Q, n)
        s.u, s.v = (D + Q) / 2 - 128, s.s / 2 - 128
        s.adv = 2 + 2 * s.u if priced else NONE
        s.th, s.col = theta(Q, D, n), col(Q, D, n)
        s.nct = R + log2(N * (N - 1))
        s.gamma = 1 if summed else N - 1
        s.nr = 1 if noted else readings(N, f)
        s.x64 = 1 + (D + Q + n + DEL) / 2
        s.e0 = add(s.col, s.nct - 174.8, 2 * s.nct - 256)
        s.t, s.nb = t, nb

    def circ(s, nr=1):
        return add(s.t + add(-256, -256, -11 * LQ), log2(1.02 * nr) + s.nb + LINK, -256)

    def luck(s, parts, nr=1):
        return luck([log2(nr) + e for e in parts], s.Q, s.D, s.n, s.ns)

    def keys(s, honest, a, prf=NONE):
        """The additive terms of Lemma 1."""
        kem = s.R + log2(honest * (honest - 1)) + s.adv
        ak = 1 if s.named else s.R + log2(s.N - 1)
        return add(kem, s.e0, add(ak, log2(a) if a else NONE) + s.th - 256, 1 + s.n + s.th + DEL, 2 * s.n + DEL, 1 + s.t - 256, prf)

    def static(s, honest, a=4, x=NONE, e=NONE, prf=NONE):
        """All but luck."""
        return add(s.keys(honest, a, prf), root(add(1 + s.u, x), add(s.n - 256, s.circ(), e)))

    def kem_pair(s):
        kem = s.nct + s.adv
        if s.named:
            mu = 1 - 256
            a = 1 + s.Q + mu - log2(1 - 2.0 ** (3 + s.D + s.Q + mu)) + log2(1 + 2.0**kem)
            a1 = 1 + s.n + mu + log2(1 + 2.0**kem + 2.0 ** (2 + s.D + a))
            return add(log2(c_d(s.D)) + kem / 2, 2 + (s.D + a) / 2), add(1 + kem, root(1 + (s.D + a) / 2, a1), 2 * s.nct - 256)
        return add(log2(c_d(s.D)) + kem / 2, 2 + s.u + (1 + s.nct) / 2), add(1 + kem, s.nct + s.th - 255, 2 * s.nct - 256)

    def falls(s, m1=2, ml=1, m3=0):
        m2 = max(ml, s.gamma)
        s.xk, s.ek = s.kem_pair()
        s.xc, s.ec = add(1 + s.u, s.x64), add(s.n - 256, 1 + 2 * s.n + DEL)
        s.x1 = add(1 + s.u + log2(sqrt(m1) + sqrt(m2) + sqrt(m3)), s.x64)
        s.e1 = add(log2(2 * (m1 + m2 + m3 + 1)) + s.n - 256, 1 + 2 * s.n + DEL)

    def wf(s, lk, y, x=NONE):
        return root(s.xc, add(s.ec, lk, s.e0, s.ek, root(add(s.xk, s.x1, x), add(s.e1, y))))


def yedoma(s, keys=0):
    """keys: log2 of the names of key generation."""
    parts = [CALL["Yedoma"], TREE]
    N, f = s.N, s.f
    lk, lkf = s.luck(parts), s.luck(parts, s.nr)
    st = add(lk, s.static(N))
    s.falls()
    outside = root(s.xc, add(s.ec, s.col, lkf))
    cells = [log2(comb(N, j)) + s.static(N - j) for j in range(f + 1)]
    inside = [log2(comb(N, j)) + add(lk, s.static(N - j)) for j in range(f + 1)]
    guess = min(add(outside, log2(comb(N, 2)) + s.static(2), *cells), add(*inside))
    c = s.circ(s.nr)
    pads = s.wf(lkf, c)
    pf = log2(N / (N - f))
    back = root(add(s.xk, s.x1, s.xc), add(s.ek, s.e1, s.ec, s.e0, c))
    carry = s.wf(lkf, add(c, keys + pf + THETA + back))
    # (b): F a PRF, all but the stock term inside the cells; keys: kappa, kappa', pair keys, one seed
    lam = log2(sum(comb(N, j) for j in range(f + 1)))
    prf = add(log2(N), s.R + log2(N), s.nct, s.R) + s.adv
    eu = add(s.keys(N, 0, prf), s.circ(), s.n - 256)
    xl = 1 + s.u + lam / 2
    local = log2(comb(N + 1, 2)) + add(s.keys(N, 0, prf), s.circ(), s.n + s.ns + DEL)
    plain = add(local, lam + add(lk, s.keys(N, 0, prf)), root(xl, add(lam + add(s.circ(), s.n - 256), keys + THETA + root(xl, lam + eu))))
    return st, guess, pads, carry, plain


def plain_pads(N, f, Q, D):
    """The bound with pads set late of the plain form, as engine_quantum_terms.py has it."""
    n, s = N_, add(Q, N_)
    u, v = (D + Q) / 2 - 128, s / 2 - 128
    nct, seeds, th = log2(N * (N - 1)), log2(comb(N, f)), theta(Q, D, n)
    rest = add(col(Q, D, n), QT + add(-256, -256, -11 * LQ), log2(1.02) + NB + LINK, -256)
    x0 = add(1 + (D + Q + n + DEL) / 2, (s + n + DEL) / 2)
    e0 = add(1 + 2 * n + DEL, s + n + DEL, nct - 174.8, 2 * nct - 256)
    xk, ek = 2 + u + (1 + nct) / 2, add(nct + th - 255, 2 * nct - 256)
    x1 = add(1.5 + u, v + nct / 2, 1 + u, v + seeds / 2, x0)
    e1 = add(2 + n - 256, s + add(nct, seeds) - 256, 2 * add(nct, seeds) - 256, e0)
    return add(luck([CALL["Yedoma"], TREE], Q, D, n, NS), root(x0, add(e0, ek, root(add(xk, x1), add(e1, rest)))))


def controls():
    print("controls")
    a, b, c = up(luck([CALL["Yedoma"], TREE], 128, 64, N_, NS)), up(plain_pads(25, 8, 128, 64)), "%.2f" % c_d(64)
    print("  printed in the plain lift: luck -54.9, pads set late at 8 of 25 -49.3, c_D 21.51; here", a, b, c)
    assert (a, b, c) == ("-54.9", "-49.3", "21.51")
    bad = up(luck([CALL["Yedoma"] + 1, TREE], 128, 64, N_, NS))
    print("  control, eps_call doubled: luck", bad, "differs:", bad != a)
    assert bad != a
    print("  readings:", {(M, f): readings(M, f) for M, f in ((3, 1), (5, 2), (17, 8), (25, 12), (21, 8), (25, 8), (4, 1), (13, 4))})


def seal_toy():
    """Three guards with tags of three bits toward one sealer. A program reads the whole oracle, one tag shows,
    it reads again and names an input. It wins if the input lies in the hidden set."""
    rnd, runs, k = random.Random(3), 4000, 8
    pts = list(product(range(k), repeat=3))
    wins = {"shown": 0, "all": 0}
    for _ in range(runs):
        tag = [rnd.randrange(k) for _ in range(3)]
        tab = {}
        val = lambda key: tab.setdefault(key, rnd.getrandbits(40))

        def shown(x, open_):   # replaces only tags that have shown
            return val(("s", tuple("*" if i in open_ and x[i] == tag[i] else x[i] for i in range(3))))

        def all_(x, open_):    # hides only inputs that hold all tags that have not shown
            rest = [i for i in range(3) if i not in open_]
            if all(x[i] == tag[i] for i in rest):
                return val(("h", x))
            return val(("a", tuple("*" if x[i] == tag[i] else x[i] for i in range(3))))

        for name, o in (("shown", shown), ("all", all_)):
            moved = [x for x in pts if o(x, set()) != o(x, {0}) and x[0] != tag[0]]
            x = moved[0] if moved else (tag[0], rnd.randrange(k), rnd.randrange(k))
            hit = (x[1] == tag[1], x[2] == tag[2])
            wins[name] += any(hit) if name == "shown" else all(hit)
    s, a = wins["shown"] / runs, wins["all"] / runs
    print("seals under falls, toy: an oracle that replaces shown tags is named with chance %.2f (bound 2/8); control, one that hides full lists only: %.2f (1/64 is claimed)" % (s, a))
    assert s <= 0.27 and a > 0.99


def table_yedoma():
    rows = ((3, 1), (5, 2), (17, 8), (25, 12), (25, 8))
    for priced in (False, True):
        print("Table: Yedoma sealed, Q = 2^128, one set-up,", "each advantage priced at 4u^2" if priced else "advantages put to zero")
        print("  N f n_r D | static, guess, late pads, carriers (a), (b): each ciphertext named | the same with a joint digest | late pads and carriers (a) with both variants")
        for N, f in rows:
            for D in (40, 64):
                a = yedoma(Setting(N, f, D, priced=priced))
                b = yedoma(Setting(N, f, D, priced=priced, named=False))
                c = yedoma(Setting(N, f, D, priced=priced, summed=True, noted=True))
                print("  %d %d %d %d | %s | %s | %s %s" % (N, f, readings(N, f), D, " ".join(map(up, a)), " ".join(map(up, b)), up(c[2]), up(c[3])))


def table_counts():
    print("Table: names of set-ups 2^R, 8 of 17, Q = 2^128: static and late pads; named, joint digest, named and priced")
    for D in (40, 64):
        for R in (0, 16, 32, 48):
            a, b, c = (yedoma(Setting(17, 8, D, R=R, **k)) for k in ({}, {"named": False}, {"priced": True}))
            print("  D %d R %d | %s %s | %s %s | %s %s" % (D, R, up(a[0]), up(a[2]), up(b[0]), up(b[2]), up(c[0]), up(c[2])))
        first = lambda i, **k: next((R for R in range(90) if yedoma(Setting(17, 8, D, R=R, **k))[i] > D + 128 - 225), "none")
        print("    passes the search among challenges (%d) from R (none: at no R under 90): named %s %s, joint %s %s, priced %s %s" % (
            D + 128 - 225, first(0), first(2), first(0, named=False), first(2, named=False), first(0, priced=True), first(2, priced=True)))
        print("    the same, priced: the guess %s, carriers with an oracle %s, with a PRF %s" % (first(1, priced=True), first(3, priced=True), first(4, priced=True)))
        key = lambda i, **k: next(n for n in range(90) if yedoma(Setting(17, 8, D, **k), n)[i] > D + 128 - 225)
        print("    names of key generation from which carriers pass it: oracle named 2^%d, joint 2^%d, PRF 2^%d" % (key(3), key(3, named=False), key(4)))
    print("  resumptions in batches and runs: tests, salts and names raised to n = 2^100, 8 of 17, static and late pads")
    for D in (40, 64):
        a, b = yedoma(Setting(17, 8, D)), yedoma(Setting(17, 8, D, t=100, ns=100, nb=100))
        print("    D %d: %.2f %.2f -> %.2f %.2f" % (D, a[0], a[2], b[0], b[2]))
        assert abs(a[0] - b[0]) < 0.05 and abs(a[2] - b[2]) < 0.05
    print("  F a PRF, static, priced, 2^k keys formed by resumptions in set-ups, 8 of 17")
    for D in (40, 64):
        out = []
        for k in (log2(17 * 16), 16, 32):
            s = Setting(17, 8, D, priced=True)
            out.append(up(add(s.luck([CALL["Yedoma"], TREE]), s.static(17, a=0, prf=add(k, log2(35)) + s.adv))))
        print("    D %d: %s" % (D, " ".join(out)))


def table_signers():
    print("Table: all oracle terms, static, 25 holders, one set-up, Q = 2^128, advantages put to zero")
    for D in (40, 64):
        s = Setting(25, 12, D)
        tag = 76 + add(-11 * LQ, -256)
        nun = add(s.luck([CALL["cores"], TREE]), s.static(25, e=tag))
        xl = 1 + (D + s.Q - 11 * LQ) / 2
        ser = add(s.luck([CALL["Serac"], TREE, STEP8]), s.static(25, x=xl, e=add(tag, s.n - 11 * LQ)))
        def frazil(g):
            x = add(1 + (D + s.Q + add(-255, s.n + DEL)) / 2, s.n + (1 + s.s + DEL) / 2, g + (s.s - 255) / 2)
            return add(s.luck([CALL["Serac"]]), s.static(25, x=x, e=add(s.n - 255, s.luck([-319]))))
        print("  D %d: Yedoma %s, Nunatak with tags %s, Serac %s, Frazil %s; seals alone %s" % (
            D, up(yedoma(s)[0]), up(nun), up(ser), up(frazil(NONE)), up(2 + 2 * s.u)))
        print("    Frazil in three rounds at 2^16, 2^24, 2^32, 2^40 open bodies off the path:", " ".join(up(frazil(g)) for g in (16, 24, 32, 40)))
        print("    it passes the search among challenges from 2^%d bodies on" % next(g for g in range(90) if frazil(g) > D + 128 - 225))
        print("    own keys whose labels name no kid, 2^5, 2^10, 2^20 kids (Nunatak):", " ".join(
            up(add(s.luck([CALL["cores"], TREE]), s.static(25, a=2 + 2**k, e=tag))) for k in (5, 10, 20)))
        s.falls(m1=2**10, ml=2**10)
        print("    own keys and layer keys with no kid, 2^10 kids (Nunatak): static %s, under falls %s" % (
            up(add(s.luck([CALL["cores"], TREE]), s.static(25, a=1 + 2 * 2**10, e=tag))), up(s.wf(s.luck([CALL["cores"], TREE], s.nr), add(s.circ(s.nr), tag)))))
    print("  classical, 2^128 calls, under falls: hashed coins times n_r", {(N, f): up(add(128 + CALL["Yedoma"] + log2(readings(N, f)), log2(3) - 256)) for N, f in ((5, 2), (17, 8), (25, 12), (25, 8))},
          "; keys and seals", up(128 + log2(3) - 256))


def table_falls():
    print("Table: cores, Serac and Frazil under falls with no guess, one set-up, Q = 2^128, advantages put to zero; named, joint digest")
    for N, f in ((5, 2), (17, 8), (25, 12), (25, 8)):
        for D in (40, 64):
            row = []
            for named in (True, False):
                s = Setting(N, f, D, named=named)
                tag, c = 76 + add(-11 * LQ, -256), s.circ(s.nr)
                s.falls()
                nun = s.wf(s.luck([CALL["cores"], TREE], s.nr), add(c, tag))
                xf = add(1 + (D + s.Q + add(log2(f + 1) - 256, s.n + DEL)) / 2, s.n + (1 + s.s + DEL) / 2)
                known = s.luck([log2(sum(comb(N, j) for j in range(f + 1))) - 319], s.nr)
                fra = s.wf(s.luck([CALL["Serac"]], s.nr), add(c, s.n + log2(f + 1) - 256, known), xf)
                s.falls(m3=N - 1)
                ser = s.wf(s.luck([CALL["Serac"], TREE, STEP8], s.nr), add(c, tag, s.n - 11 * LQ), 1 + (D + s.Q - 11 * LQ) / 2)
                row.append("%s %s %s" % (up(nun), up(ser), up(fra)))
            print("  %d %d %d D %d: Nunatak, Serac (second kind, all sign), Frazil | %s | %s" % (N, f, readings(N, f), D, *row))


controls()
seal_toy()
table_yedoma()
table_counts()
table_signers()
table_falls()
