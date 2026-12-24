#!/usr/bin/env python3
"""Graupel under adaptive corruption, against quantum queries: figures and toys of proofs/adaptive-quantum-graupel.md.

Run: python3 code/calc/security/adaptive-quantum-graupel.py
Part 1 checks the constants. Part 2 evaluates the bounds. Part 3 tests four steps on toys, each with a control that fails.
"""
from decimal import Decimal as Dc, getcontext
from fractions import Fraction as Fr
from hashlib import sha3_512
from itertools import product
from math import comb, cosh, log, log2, pi, sinh, sqrt
import random
getcontext().prec = 60; getcontext().Emin = -10 ** 8; getcontext().Emax = 10 ** 8

two = lambda x: Dc(2) ** Dc(x)
lg = lambda x: float(x.ln() / Dc(2).ln())
Z0 = Dc(0)


def below(name, x, e):
    assert lg(x) < e, name
    print("%s: 2^%.3f < 2^%s" % (name, lg(x), e))


def weak(d):
    ln = d * log(2)
    return 1 + min(j * sinh(ln / (2 * j)) / sqrt(cosh(ln / (2 * j))) for j in range(1, 200))


def part1():
    print("== constants")
    below("with a dealer, inside e_1", two(-250.9) + two(-376.9) + two(92 - 370), -250.8)
    run = 64
    below("failures and early copies, for each slot", two(-174.8) + 255 * two(run - 256), -174.7)
    below("equal slots or keys, over the square of the slots", 2 * two(-257) + two(-1449), -255.9)
    below("equal or early nonces", 260 * two(2 * run - 512), -375)
    below("tags, early commitments, cuts, zero keys", 255 * two(run - 256) + two(run - 247) + two(run + 10 - 512) + two(92 - 370), -182.4)
    below("equal openers and commitments, over the square of the blocks", 64 * two(-385) + 128 * two(-512), -378.9)
    below("three levels of seeds, over the first", 1 + (3 * two(-128)).sqrt() + (5 * two(-128)).sqrt(), 0.001)
    below("ends of the engine", two(-130.74) + two(-161.8) + 2 * two(-383) + two(-265) + 4 * two(-230), -130.7)
    below("checks", two(-130.71) + two(-132.32) + two(-133.62) + two(-219) + 4 * two(-230), -130.16)
    below("ends added on the way back", two(-161.8) + two(-230) + two(-300), -161.7)
    below("mass of the seed of A, over 2^-256", 1 + two(256) / Dc(16476570255361) ** 10, 0.001)
    item = 128 * 15420 * 167 + 2 * 15360 * 167 + 60 * 64 + 55 * 512 * 30 + 2 ** 12
    assert item < 2 ** 30
    print("an item of the third coin with all dealt points has 2^%.1f bits, under 2^30" % log2(item))
    assert 512 * 15420 * 167 > 2 ** 30
    print("control fails as it must: with 512 parties the item passes 2^30 bits")
    honest = two(60) * 128 * (127 * 6 + 200) + 7 * two(64) * (127 + 400) + two(64) * 3100 + two(38) * 64
    below("honest calls in signing and for encapsulations drawn ahead", honest, 90)


class T:
    """All terms for Q queries in D layers and n classical calls (binary logarithms)."""
    def __init__(t, Q, D, n=90, Qs=60, Qb=64, run=64):
        t.d = D
        Q, D, n, Qs, Qb, run = map(two, (Q, D, n, Qs, Qb, run))
        t.Q, t.D, t.n, t.Qb, t.run = Q, D, n, Qb, run
        t.s = s = Q + n
        t.r = r = (D * Q).sqrt()
        t.u = r * two(-128)
        t.N = lambda e: (2 * r + n.sqrt()) ** 2 * e
        t.col = min((2 * (2 * D * Q).sqrt() + n) ** 2, 4 * (2 * (2 * D * Q).sqrt() + n.sqrt()) ** 2) * s * two(-512)
        t.sr = 2 * Dc(pi) * (3 * s).sqrt() * (r + n) * two(-256)
        W = [Qs * two(-6128.8), Qs * two(-380), Qb * two(-512), Qb * two(-512), Qb * two(-384)]
        t.lists = sum((s * w).sqrt() for w in W)
        t.x3 = 2 * t.u + t.lists
        t.e3 = n * two(-255) + (s + n) * sum(W) + two(-256.9)
        t.x4, t.e4 = (s * W[0]).sqrt(), s * W[0]
        t.open = 2 * r * (Qb * two(-384)).sqrt()
        w = Dc("1.01") * two(-256)
        t.x5, t.e5 = (s * w).sqrt(), (s + n) * w
        t.e3s = (s + n) * sum(W) + t.N(two(-256)) + two(-256.9)      # the static proof's group 3

    def core(t, mlwe=Z0, stm=Z0, f5=True):
        return (mlwe + (two(1.21) * ((stm + t.e4).sqrt() + t.x4) ** 2 if f5 else stm)) / Dc("0.9924")

    def W(t, core, table=Z0, lock=Z0, seed=Z0):
        Y = two(-199) + two(0.0001) * core
        Z1 = 5 * lock + 60 * seed + t.e3 + (1 + two(-178)) * (two(0.115) * Y ** (Dc(449) / 450) + two(-136.7))
        Z = table + two(-566) + (Z1.sqrt() + t.x3) ** 2
        return (two(-5.42).exp() * Z) ** (Dc(4095) / 4096)

    def dealer(t, **k):
        x1 = 4 * t.u + t.open + t.sr
        e1 = t.n * two(-254) + t.n * t.Qb * two(-383) + t.N(t.Qb * two(-512)) + two(-250.8)
        c = t.core(k.pop("mlwe", Z0), k.pop("stm", Z0))
        return t.col + two(-130.9) + ((t.W(c, **k) + e1).sqrt() + x1) ** 2

    def static(t):
        Z1 = t.e3s + (1 + two(-178)) * (two(0.115) * (two(-199) + t.core()) ** (Dc(449) / 450) + two(-136.7))
        X = (two(-5.42).exp() * (two(-566) + (Z1.sqrt() + t.sr + t.lists) ** 2)) ** (Dc(4095) / 4096)
        X += t.n * t.Qb * two(-383) + t.N(t.Qb * two(-512)) + two(-376.9)
        return two(-130.9) + t.col + two(-250.9) + (X.sqrt() + t.open) ** 2

    def static_keys(t, ct):
        inner = two(-17.9).exp() * ((640 * two(-12.44) + two(-74)).exp() * (t.static() + two(-183) + two(-135.4))) ** (Dc(639) / 640)
        one = two(-294) + two(-130.7) + t.N(5 * two(-512)) + two(-75.78).exp() * (two(-300) + two(-130.16) + inner)
        return ct * two(-174.8) + two(-146) + ((one + t.n * two(-511) + t.col).sqrt() + 2 * t.r * two(-256) + t.sr) ** 2

    def kem(t, Kem):
        mu = two(-256) / (1 - t.n * two(-256))
        if 8 * t.D * t.Q * mu >= 1:
            return None
        A = 2 * t.Q * mu * (1 + Kem) / (1 - 8 * t.D * t.Q * mu)
        A1 = 2 * t.n * mu * (1 + Kem + 4 * t.D * A)
        return Dc(weak(t.d)) * Kem.sqrt() + 4 * (t.D * A).sqrt(), (2 * (t.D * A).sqrt() + A1.sqrt()) ** 2

    def outer(t, inner, sh, ct, Kem):
        k = t.kem(Kem)
        if k is None:
            return Dc(2)
        fr = t.Qb + t.run
        x0, e0 = Dc("2.01") * t.r * (fr * two(-384)).sqrt(), Kem + k[1] + ct * two(-174.7) + ct ** 2 * two(-255.9) + two(-375) + Dc("2.01") * t.n * fr * two(-384)
        ms = min(2 * sh, ct)                                  # one key generation and sh - 1 resharings, each run once
        x1 = k[0] + 2 * t.u * (ms.sqrt() + sh.sqrt() + 1) + t.open + t.sr
        e1 = (ms + sh + 1) * t.n * two(-255) + t.n * t.Qb * two(-383) + t.N(t.Qb * two(-512)) + t.Qb ** 2 * two(-378.9) + two(-182.4)
        return t.col + ((((inner + e1).sqrt() + x1) ** 2 + e0).sqrt() + x0) ** 2

    def keys(t, Th, part="a", one=Dc(1), ct=two(38), Kem=Z0, chk=Z0, mlwe=Z0, stm=Z0, table=Z0, eng=Z0, f5=True, **k):
        c = t.core(mlwe, stm, f5)
        E = eng + two(-161.7)
        if part == "b":
            bk = ((640 * two(-12.41) + two(-17.8)).exp() * (E + c / Th)) ** (Dc(639) / 640)
            V = two(-158.9) + two(0.0002) / Dc("0.9918") * (table + two(-132.3) + (two(-13) + two(-20)) * c + bk)
            c = ((V + t.e5).sqrt() + t.x5) ** 2
        win = two(-130.9) + two(-183) + t.W(c, table=table, **k)
        U = two(-130.7) + two(-77.1).exp() * (E + two(-130.16) + chk + two(-17.9).exp() * ((640 * two(-12.44) + two(-74)).exp() * (win + two(-135.4))) ** (Dc(639) / 640))
        return t.outer((t.run * two(-76.4)).exp() * Th * U, one, ct, Kem)

    def weights(t, sets):
        w = t.run * two(-512)
        return ((t.N(sets * two(-320)) + (t.s + t.n) * w).sqrt() + (t.s * w).sqrt()) ** 2


def void(D, f):
    q = float(max(D, 64))
    while f(T(q, D)) < 1:
        q += 0.1
    return q


def part2():
    print("== Table 3: log2 of the bounds, all advantages zero, n = 2^90, Q_s = 2^60, Q_b = Q_run = 2^64, Q_ct = 2^38, Q_kg = 1")
    print("   Q    D |    u^2 | static dealer seeded | static keys at T = 2, 17, 67 (a); 17 (b); 17 with 2^22 resharings")
    for Q, D in ((64, 40), (64, 64), (96, 64), (128, 40), (128, 64)):
        t = T(Q, D); d = t.dealer()
        print("%4d %4d | %6.1f | %6.1f %6.1f %6.1f | %6.1f | %6.1f %6.1f %6.1f; %6.1f; %6.1f" % (Q, D, lg(t.u ** 2), lg(t.static()), lg(d), lg(d + t.N(two(-256)) / Dc("0.9924")),
              lg(t.static_keys(two(38))), lg(t.keys(2)), lg(t.keys(17)), lg(t.keys(67)), lg(t.keys(17, "b")), lg(t.keys(17, one=two(22) + 1))))
    for D in (40, 64):
        print("void from, D = 2^%d: static 2^%.1f, dealer 2^%.1f, keys at T = 17 2^%.1f, with 2^22 resharings 2^%.1f" % (D, void(D, T.static), void(D, T.dealer),
              void(D, lambda t: t.keys(17)), void(D, lambda t: t.keys(17, one=two(22) + 1))))
    t = T(128, 64); ch = t.D * t.Q * two(-225)
    print("bits under the search over challenges, DQ 2^-225, at Q = 2^128, D = 2^64: dealer %.1f; keys at T = 17 %.1f, at T = 128 %.1f; 2^22 resharings %.1f, %.1f"
          % tuple(lg(ch / x) for x in (t.dealer(), t.keys(17), t.keys(128), t.keys(17, one=two(22) + 1), t.keys(128, one=two(22) + 1))))
    print("== Table 4: with ML-KEM priced by a search for the message, 4DQ 2^-256 for each ciphertext, Q = 2^128")
    for name, Th, one, ct in (("17 of 25, one key generation", 17, 0, log2(600)), ("67 of 100, one key generation", 67, 0, log2(9900)),
                              ("17 of 25, 2^15 resharings", 17, 15, 25.9), ("17 of 25, 2^22 resharings", 17, 22, 32.9), ("65 of 128, 2^22 resharings", 65, 22, 37.6)):
        row = []
        for D in (32, 40, 64):
            t = T(128, D); K = two(ct) * 4 * t.u ** 2
            a, b, s = t.keys(Th, one=two(one) + (one > 0), ct=two(ct)), t.keys(Th, one=two(one) + (one > 0), ct=two(ct), Kem=K), t.static_keys(two(ct)) + K
            row.append("%.1f, %s, %.1f" % (lg(a), "%.1f" % lg(b) if b < 1 else "void", min(lg(s), 0)))
        print("%s (no ML-KEM term, with it, static with it), D = 2^32; 2^40; 2^64: %s" % (name, "; ".join(row)))
    for d in (32, 40, 64):
        print("log2(c_D^2 + 1) at D = 2^%d: %.1f" % (d, log2(weak(d) ** 2 + 1)))
    print("== bits lost on one advantage of 2^-100 at Q = D = 2^40, n = 2^64, with the small terms kept")
    t = T(40, 40, 64); x = two(-100)
    for k in ("mlwe", "stm", "table", "lock", "seed"):
        print("%s: dealer %.2f; keys at T = 17 (a) %.2f, (b) %.2f" % (k, lg(t.dealer(**{k: x}) / x), lg(t.keys(17, **{k: x}) / x), lg(t.keys(17, "b", **{k: x}) / x)))
    print("ML-KEM, over Q_ct: %.2f" % lg(t.keys(17, Kem=x) / x))
    t = T(128, 64); x = t.dealer()
    print("cross term: an MLWE advantage equal to the small terms, Q = 2^128, D = 2^64: %.2f bits over the advantage" % lg(t.dealer(mlwe=x) / x))
    print("== Table 5: key files; sets, then the term for a resharing times T, at (Q, D) = (96, 64), (128, 40), (128, 64)")
    for Th, N in ((3, 5), (7, 10), (17, 25), (67, 100), (65, 128)):
        g = min(N - Th, Th - 1); k = Dc(comb(N, g))
        print("%d of %d: g %d, sets 2^%.1f, key generation 2^%.1f; resharing %s" % (Th, N, g, lg(k), lg(k * Th) - 277.8,
              ", ".join("%.1f" % lg(Th * T(Q, D).weights(k)) for Q, D in ((96, 64), (128, 40), (128, 64)))))


def gate(late, seed, always=False):
    """Three signers, one view, gate values of one bit. The joint distribution of all that is shown and of the strings kappa_i."""
    law = {}
    for tape in product((0, 1), repeat=9 if late else 6):
        e, sent, fallen, kap, view, it = {}, set(), set(), {}, [], iter(tape[3:] if late else ())
        if not late:
            e = dict(zip([(j, i) for i in range(3) for j in range(3) if j != i], tape))      # e[j, i] is the value of pair {i, j} addressed to i
        def get(j, i):
            if (j, i) not in e:
                rest = [k for k in range(3) if k not in (i, j)]
                last = i in kap and all((k, i) in e for k in rest)
                e[j, i] = (kap[i] + sum(e[k, i] for k in rest)) % 2 if last else next(it)
            return e[j, i]
        for step in range(4):
            moves = [("send", i) for i in range(3) if i not in sent | fallen] + [("fall", i) for i in range(3) if i not in fallen and len(fallen) < 2]
            if not moves:
                break
            act, i = random.Random(repr((seed, view))).choice(moves)
            shown = [get(i, j) for j in range(3) if j != i]
            if act == "send":
                sent.add(i)
                free = any((j, i) not in e for j in range(3) if j != i)
                kap[i] = tape[i] if late and (free or always) else sum(e[j, i] for j in range(3) if j != i) % 2
            else:
                fallen.add(i); shown += [get(j, i) for j in range(3) if j != i]
            view.append((act, i, tuple(shown)))
        key = (tuple(view), tuple(sorted(kap.items())))
        law[key] = law.get(key, 0) + Fr(1, 2 ** len(tape))
    return law


class Keys:
    """Game 0 of the step on keys. Four runs of resharings hold four keys of 8 bits under one name, the numbers of two new parties.
    A cell is a key and the rest of the input. Holders read the table G. The oracle shows a second table on the hidden set and G
    elsewhere. If whole, the set holds all cells of these keys from the start, and else the cells that a holder has read so far."""
    def __init__(g, whole, r):
        g.whole, g.r, g.G, g.second, g.read = whole, r, {}, {}, set()
        g.keys, g.rid, g.own = r.sample(range(256), 4), [r.randbytes(64) for _ in range(4)], [r.randbytes(64) for _ in range(4)]

    def hidden(g, cell):
        return cell[0] in g.keys if g.whole else cell in g.read

    def entry(g, table, cell):
        if cell not in table:
            table[cell] = g.r.randbytes(32)
        return table[cell]

    def call(g, cell):
        return g.entry(g.second if g.hidden(cell) else g.G, cell)

    def tag(g, run, listed):
        """The first party of the pair finds its bytes in the list, forms the view and sends its tag named weights."""
        assert listed[0] == g.own[run]
        cell = (g.keys[run], address(g.rid[run], listed))
        g.read.add(cell)
        return g.entry(g.G, cell)


def address(rid, listed):
    return "echo", rid, 129, 130, "weights", 129, sha3_512(repr(("reshare-view", rid, listed)).encode()).digest()


def program(call, tag, rid, own, r, early):
    """It holds the list of one run before it hands it out, reads all keys at the address that the list gives, before or after
    the tag, and names the cell whose value fits. Returns the cells among which it picks, all of this address if none fits."""
    run = r.randrange(4); listed = (own[run], r.randbytes(64), r.randbytes(64)); at = address(rid[run], listed)
    read = lambda: {call((k, at)): k for k in range(256)}
    seen = read() if early else None
    shown = tag(run, listed)
    seen = seen or read()
    return [(seen[shown], at)] if shown in seen else [(k, at) for k in range(256)]


def addresses(whole, early=True, runs=200):
    """The chance that the named cell lies in the hidden set."""
    r = random.Random(3); total = 0
    for _ in range(runs):
        g = Keys(whole, r)
        cells = program(g.call, g.tag, g.rid, g.own, r, early)
        total += Fr(sum(map(g.hidden, cells)), len(cells))
    return total / runs


def swap(private, seed):
    """Seeds 0 to 2, values of one bit. The table before the write, the seed that the run picks, and the written value."""
    law = {}
    for X in product((0, 1), repeat=3):
        for star, p in product(range(3), (0, 1)):
            if private is None:
                base, val = X, p
            else:
                base, val = (X[:star] + (p,) + X[star + 1:] if private else X), X[star]
            k = (base, random.Random(repr((seed, base))).randrange(3), val)
            law[k] = law.get(k, 0) + Fr(1, 48)
    return law


def part3():
    print("== toys")
    ok = sum(gate(True, s) == gate(False, s) for s in range(60)); bad = sum(gate(True, s, True) == gate(False, s) for s in range(60))
    print("gate: late strings give the real distribution on %d of 60 schedules; control, drawn late also at a closing send: %d" % (ok, bad))
    assert ok == 60 and bad < 60
    small, full, late = addresses(False), addresses(True), addresses(False, False)
    print("late addresses: if only cells that were read are hidden, a program names one with chance %s; controls, all cells of the four keys are hidden: %s; the keys are read after the tag: %s" % (small, full, late))
    assert small == 1 and full == Fr(4, 256) and late == Fr(1, 256)
    ok = all(swap(True, s) == swap(None, s) for s in range(50)); bad = any(swap(False, s) == swap(None, s) for s in range(50))
    print("stock key: private answers at the challenger's seed are exact: %s; control, with no private answers: %s" % (ok, bad))
    assert ok and not bad
    r = random.Random(5)
    root = lambda p, x, e: (sqrt(p + e) + x) ** 2
    phi = lambda p: (1.1 * root(1.02 * root(p, 1e-3, 1e-5) ** 0.998 + 1e-6, 2e-3, 0.0)) ** 0.9998
    good = wrong = 0
    for _ in range(5000):
        xs = [r.random() ** 8 * 1e-2 for _ in range(17)]
        good += sum(map(phi, xs)) <= 17 * phi(sum(xs) / 17) + 1e-15
        wrong += sum(phi(x) ** 2 for x in xs) <= 17 * phi(sum(xs) / 17) ** 2
    print("concave chains: %d of 5000; control with a squared step: %d of 5000" % (good, wrong))
    assert good == 5000 and wrong < 5000


if __name__ == "__main__":
    part1(); part2(); part3()
