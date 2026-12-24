#!/usr/bin/env python3
"""Graupel under copies, against quantum queries and later corruption: figures, toys and plays for proofs/resets-lift-graupel.md.

Run: python3 code/calc/security/resets-lift-graupel.py   (about a minute)
Part 1 checks the constants. Part 2 evaluates the bounds. Part 3 counts, on a toy over bits, how a fall is answered on two branches.
Part 4 searches by classical calls for coin keys that are cut to 16 bits. The keys are drawn uniform, and no key generation writes the records.
Part 5 plays four recorded answers to the last round of signing, and later falls. Each part has a control.

Real in part 5: the messages of one signer in R2 and R3 at their true sizes, with the matrices of the lock, and with noise, pads and unlock strings drawn on the view.
Ideal: the ciphertexts, so that a share is a uniform fraction and the shares have the true sum; the challenge, the scalar v and the cell, which are uniform;
the rounds before R2; the messages of the good signers, which only close R2 and show v.
"""
from copy import copy
from decimal import Decimal as Dc, getcontext
from fractions import Fraction as Fr
from math import log2, pi
import hashlib
import random
import numpy as np
import _mldsa65 as ml
getcontext().prec = 60; getcontext().Emin = -10 ** 8; getcontext().Emax = 10 ** 8

two = lambda x: Dc(2) ** Dc(x)
lg = lambda x: float(x.ln() / Dc(2).ln())
Z0, P = Dc(0), 769


def below(name, x, e):
    assert lg(x) < e, name
    print("%s: 2^%.3f < 2^%s" % (name, lg(x), e))


def part1():
    print("== constants")
    drop = 1 - Dc(2 ** 8 * P ** 4) / 2 ** 47
    below("a cut on one value of the pad on v", drop ** 256, -373)
    below("cuts on pads and early entries of a reply, for each message", 56 * 127 * drop ** 256 + two(13 - 512), -359.9)
    below("terms linear in the queries that the classical bound under falls holds", two(67) * (two(-384) + two(-512)) + two(-359.9), -315)
    below("commitments of sessions: early entries and equal first parts", two(9 + 128 - 512) + 8 * two(128 - 512), -374.9)
    below("tags, zero keys, commitments of sessions and cuts under falls", 255 * two(64 - 256) + two(64 - 247) + two(-374.9) + two(92 - 370), -182.4)
    below("keys of 64 bytes and openers of sessions, for each classical query", (two(38) + 9 * two(64)) * two(-512), -256)
    below("checks of key generation", two(-130.71) + two(-132.32) + two(-133.62) + two(-219) + 4 * two(-230), -130.16)
    below("early and equal ciphertexts and tags at the cap on ciphertexts", 255 * two(64) * (two(38) + 1) * two(-256) + two(-179), -146)
    print("the same with 255 ciphertexts for each of 2^64 histories: 2^%.1f; two of 2^64 keys of 32 bytes are equal: 2^%.1f" % (lg(255 * two(64) * (255 * two(64) + 1) * two(-256)), lg(two(64) * (two(64) - 1) / 2 * two(-256))))
    wrong = two(128) * 56 * 127 * drop ** 256
    assert lg(wrong) > -250.8
    print("control fails as it must: at 2^128 messages the cuts on pads are 2^%.1f, which the constant 2^-250.8 does not hold" % lg(wrong))
    print("values of v': 2^%.1f; cells of key generation under falls, form B, 3 of 5, 17 of 25, 67 of 100: %s bits"
          % (4 * log2(P), ", ".join("%.1f" % log2(t * (n - t + 1)) for t, n in ((3, 5), (17, 25), (67, 100)))))


class T:
    """All terms for Q queries in D layers and n classical calls (binary logarithms)."""
    def __init__(t, Q, D, n=90, Qs=60, Qb=64, run=64, ct=38):
        t.d = D
        Q, D, n, Qs, Qb, run, ct = map(two, (Q, D, n, Qs, Qb, run, ct))
        t.Q, t.D, t.n, t.Qb, t.run, t.ct, t.s = Q, D, n, Qb, run, ct, Q + n
        s, r = t.s, (D * Q).sqrt()
        t.r, t.u = r, r * two(-128)
        t.N = lambda e: (2 * r + n.sqrt()) ** 2 * e
        t.col = min((2 * (2 * D * Q).sqrt() + n) ** 2, 4 * (2 * (2 * D * Q).sqrt() + n.sqrt()) ** 2) * s * two(-512)
        t.sr = 2 * Dc(pi) * (3 * s).sqrt() * (r + n) * two(-256)
        W = [Qs * two(-6128.8), Qs * two(-380), Qb * two(-512), Qb * two(-512), Qb * two(-384)]
        t.lists, t.sw = sum((s * w).sqrt() for w in W), (s + n) * sum(W) + two(-256.9)
        t.core = two(1.21) * ((s * W[0]).sqrt() * 2) ** 2 / Dc("0.9924")
        t.open = 2 * r * (Qb * two(-384)).sqrt()
        t.eopen = n * Qb * two(-383) + t.N(Qb * two(-512))
        t.end = lambda c: (1 + two(-178)) * (two(0.115) * (two(-199) + two(0.0001) * c) ** (Dc(449) / 450) + two(-136.7))
        t.last = t.end(t.core)
        t.new = n * two(-359.9)

    def power(t, z):
        return (two(-5.42).exp() * (two(-566) + z)) ** (Dc(4095) / 4096)

    def hints(t, win):
        return two(-17.9).exp() * ((640 * two(-12.44) + two(-74)).exp() * (win + two(-183) + two(-135.4))) ** (Dc(639) / 640)

    def static(t, copies):
        X = t.power(((t.sw + t.N(two(-256)) + t.last).sqrt() + t.sr + t.lists) ** 2) + t.eopen + two(-376.9)
        x = t.open
        if copies:
            X, x = X + t.n * two(-255) + t.new, x + 2 * t.u
        return two(-130.9) + t.col + two(-250.9) + (X.sqrt() + x) ** 2

    def static_keys(t, g, copies):
        U = two(-294) + two(-130.7) + t.N(5 * two(-512)) + two(-75.78).exp() * (two(-300) + two(-130.16) + t.hints(t.static(copies)))
        m = t.run if copies else Dc(1)
        x, e = 2 * t.r * (m * two(-512)).sqrt() + t.sr, t.n * m * two(-511) + (t.N(m * two(-512)) + two(-374.9) if copies else t.col)
        return t.ct * two(-174.8) + two(-146) + (t.col if copies else 0) + ((g * U + e).sqrt() + x) ** 2

    def W(t, back=0):
        c = t.core
        if back:                                                  # part (b): the way back, over that many cells
            bk = ((640 * two(-12.41) + two(-17.8)).exp() * (two(-161.7) + c / back)) ** (Dc(639) / 640)
            V = two(-158.9) + two(0.0002) / Dc("0.9918") * (two(-132.3) + (two(-13) + two(-20)) * c + bk)
            w = Dc("1.01") * two(-256)
            c = ((V + (t.s + t.n) * w).sqrt() + (t.s * w).sqrt()) ** 2
        return t.power(((t.sw + t.n * two(-255) + t.end(c)).sqrt() + 2 * t.u + t.lists) ** 2)

    def falls(t, copies):
        e = t.n * two(-254) + t.eopen + two(-250.8) + (t.new if copies else 0)
        return t.col + two(-130.9) + ((t.W() + e).sqrt() + 4 * t.u + t.open + t.sr) ** 2

    def falls_keys(t, g, copies, ms=Dc(2), sh=Dc(1), rec=Dc(1), pl=Z0, back=False):
        mu = two(-256) / (1 - t.n * two(-256))
        if 8 * t.D * t.Q * mu >= 1:
            return Dc(2)
        A = 2 * t.Q * mu / (1 - 8 * t.D * t.Q * mu)
        xk, E = 4 * (t.D * A).sqrt(), (2 * (t.D * A).sqrt() + (2 * t.n * mu * (1 + 4 * t.D * A)).sqrt()) ** 2
        U = two(-130.7) + two(-77.1).exp() * (two(-161.7) + two(-130.16) + t.hints(two(-130.9) + t.W(g if back else 0)))
        y = (t.run * two(-76.4)).exp() * g * U
        if copies:
            n64 = t.ct + 8 * t.run
            x0 = 2 * t.u * (pl.sqrt() + rec.sqrt()) + 6 * t.r * (n64 * two(-512)).sqrt()
            e0 = t.n * (pl + rec) * two(-255) + 6 * t.n * n64 * two(-512)
        else:
            fr = t.Qb + t.run
            x0, e0 = Dc("2.01") * t.r * (fr * two(-384)).sqrt(), Dc("2.01") * t.n * fr * two(-384)
        e0 += E + t.ct * two(-174.7) + t.ct ** 2 * two(-255.9) + two(-375)
        x2 = xk + 2 * t.u * (ms.sqrt() + sh.sqrt() + 1) + t.open + t.sr
        e2 = (ms + sh + 1) * t.n * two(-255) + t.eopen + t.Qb ** 2 * two(-378.9) + two(-182.4) + (t.new + t.N(t.run * two(-512)) if copies else 0)
        return t.col + ((((y + e2).sqrt() + x2) ** 2 + e0).sqrt() + x0) ** 2


def part2():
    show = lambda x: "%6.1f" % lg(x) if x < 1 else "  void"
    rows = ((64, 40), (64, 64), (96, 64), (128, 40), (128, 64))
    print("== log2 of the bounds, all advantages zero, n = 2^90, Q_s = 2^60, Q_b = Q_run = 2^64, Q_ct = 2^38, Q_kg = 1")
    print("static:    Q    D | dealer: no copy, copies | no dealer: no copy, copies at T = 3, 17, 67")
    for Q, D in rows:
        t = T(Q, D)
        print("        %4d %4d | %s %s | %s %s %s %s" % (Q, D, show(t.static(False)), show(t.static(True)), show(t.static_keys(1, False)),
              *(show(t.static_keys(g, True)) for g in (3, 17, 67))))
    print("a search over 2^64 keys of the PRF at one input, 4 u^2 each: %s" % ", ".join(show(two(66) * T(Q, D).u ** 2).strip() for Q, D in rows))
    print("keys at one input from which this search passes the bound with no dealer, at T = 3, 17, 67: %s" % "; ".join(", ".join("%.0f" % (T(Q, D).static_keys(g, True) / (4 * T(Q, D).u ** 2)) for g in (3, 17, 67)) for Q, D in rows[1:]))
    print("falls:     Q    D | dealer: no copy, copies | T = 17: no copy, counts as with no copy, 2^20, 2^40, 2^64 keys under a name | 2^22 resharings among 25: no copy, counts as with no copy")
    rs = two(22)
    for Q, D in rows:
        t = T(Q, D)
        print("        %4d %4d | %s %s | %s %s %s %s %s | %s %s" % (Q, D, show(t.falls(False)), show(t.falls(True)), show(t.falls_keys(17, False)), show(t.falls_keys(17, True)),
              *(show(t.falls_keys(17, True, ms=two(k), rec=two(k))) for k in (20, 40, 64)),
              show(t.falls_keys(17, False, ms=2 * rs + 2, sh=rs + 1)), show(t.falls_keys(17, True, ms=2 * rs + 2, sh=rs + 1, rec=rs + 1, pl=25 * rs))))
    print("part (b) less part (a) at T = 17, in bits: %s" % ", ".join("%.2f" % lg(T(Q, D).falls_keys(17, True, back=True) / T(Q, D).falls_keys(17, True)) for Q, D in rows))
    columns = [(False, {}), (False, dict(ms=2 * rs + 2, sh=rs + 1)), (True, dict(ms=2 * rs + 2, sh=rs + 1, rec=rs + 1, pl=25 * rs))] + [(True, dict(ms=two(k), rec=two(k))) for k in (20, 40, 64)]
    print("the same in the other columns with no dealer, at most: %.2f" % max(lg(T(Q, D).falls_keys(17, c, back=True, **k) / T(Q, D).falls_keys(17, c, **k)) for Q, D in rows for c, k in columns))
    print("classical, under falls: (b + 2) Q_h 2^-256 at Q_h = 2^128 and b = 2, 2^20, 2^64: %s" % ", ".join("2^%.1f" % lg((b + 2) * two(128 - 256)) for b in (2, two(20), two(64))))
    t = T(128, 64)
    a, b = lg(t.static(False)), lg(t.falls(False))
    assert abs(a + 62.0) < 0.06 and abs(b + 58.8) < 0.06 and abs(lg(t.falls_keys(17, False)) + 55.1) < 0.06 and abs(lg(t.static_keys(1, False)) + 61.7) < 0.06
    print("with no copy the last row gives the figures of graupel-quantum.md and adaptive-quantum-graupel.md: %.1f, %.1f" % (a, b))
    gate = lg(t.static(True) / t.static(False))
    t.u = Z0
    assert gate > 1.9 and lg(t.static(True) / t.static(False)) < 0.01
    print("the gate keys cost %.2f bits; control: with their root left out the two columns agree" % gate)


class Need(Exception):
    pass


def allowed(sent, fallen, guard):
    up = [i for i in range(3) if i not in fallen]
    moves = [("send", i, c) for i in up for c in (0, 1) if (i, c) not in sent and not (i == 1 and (1, 1 - c) in sent)]
    return moves + [("fall", i, 0) for i in up if len(fallen) < 2 and not (guard and i == 1)]


def run(tape, sim, seed, guard, split, picks, order=None):
    """Signers 0, 1, 2 over bits. Views 0 and 1 put the challenges 0 and 1 on one nonce: a signer sends y + c s + pad. Signer 1 sends on one
    view alone, and with guard it never falls. The schedule reads all that was shown for five moves, or it is a fixed order. Returns the key and the view."""
    it = iter(tape)

    def bit():
        for x in it:
            return x
        raise Need
    edge = lambda i, j, c: (min(i, j), max(i, j), c)
    key, view, sent, fallen, s, y, e = bit(), (), {}, set(), {}, {}, {}
    if not sim:
        s = {0: bit(), 1: bit()}; s[2] = key ^ s[0] ^ s[1]
        y = {i: bit() for i in range(3)}
        e = {edge(i, j, c): bit() for i, j in ((0, 1), (0, 2), (1, 2)) for c in (0, 1)}
    pad = lambda i, c: sum(e[edge(i, j, c)] for j in range(3) if j != i)
    for step in range(len(order) if order else 5):
        up, moves = [i for i in range(3) if i not in fallen], allowed(sent, fallen, guard)
        if not moves:
            break
        if not order and view not in picks:
            picks[view] = random.Random(repr((seed, view))).choice(moves)
        act, i, c = order[step] if order else picks[view]
        if act == "send":                # the simulator sends a uniform bit, also at a closing, where the nonce's total hides c times the key
            sent[i, c] = bit() if sim else (y[i] + c * s[i] + pad(i, c)) % 2
            view += ((act, i, c, sent[i, c]),)
            continue
        rest = [j for j in up if j != i]
        if sim:
            s[i], y[i] = bit(), bit()
            for c in (0, 1):
                own = bit() if split and c and (i, 0) in sent else y[i]
                for j in rest[1:]:
                    e[edge(i, j, c)] = bit()
                e[edge(i, rest[0], c)] = 0
                e[edge(i, rest[0], c)] = (sent[i, c] - own - c * s[i] - pad(i, c)) % 2 if (i, c) in sent else bit()
        fallen.add(i)
        view += ((act, i, s[i], y[i], tuple(e[edge(i, j, c)] for c in (0, 1) for j in range(3) if j != i)),)
    return key, view


def law(sim, seed, guard, split=False):
    out, todo, picks = {}, [()], {}
    while todo:
        tape = todo.pop()
        try:
            k = run(tape, sim, seed, guard, split, picks)
            out[k] = out.get(k, 0) + Fr(1, 2 ** len(tape))
        except Need:
            todo += [tape + (0,), tape + (1,)]
    return out


def orders(guard, done=()):
    """All orders of moves that go on until no move is left."""
    moves = allowed({(i, c) for a, i, c in done if a == "send"}, {i for a, i, _ in done if a == "fall"}, guard)
    return [o for m in moves for o in orders(guard, done + (m,))] if moves else [done]


def space(sim, guard, split, order):
    """In a fixed order, key and view are linear in the tape, so they are uniform on a space. Its reduced basis, with the key as bit 0."""
    def point(tape):
        key, view = run(tape, sim, 0, guard, split, None, order)
        bits = [key] + [b for x in view for b in (x[3:] if x[0] == "send" else x[2:4] + x[4])]
        return sum(b << k for k, b in enumerate(bits))
    units, basis, some = [point([int(k == n) for k in range(20)]) for n in range(20)], [], random.Random(repr(order)).choices((0, 1), k=20)
    total = 0
    for b, u in zip(some, units):
        total ^= b * u
    assert point([0] * 20) == 0 and point(some) == total
    for u in units:
        for b in basis:
            u = min(u, u ^ b)
        if u:
            basis = [min(b, b ^ u) for b in basis] + [u]
    return sorted(basis)


def part3():
    print("== a fall on two branches, exact counts over bits")
    runs = range(12)
    real, late = [law(False, s, True) for s in runs], [law(False, s, False) for s in runs]
    guess = lambda w: sum(max(w.get((0, v), 0), w.get((1, v), 0)) for v in {v for _, v in w})
    ok, split = (sum(law(True, s, True, x) == real[s] for s in runs) for x in (False, True))
    print("a simulator with no key gives the real distribution on %d of 12 schedules; control, with a nonce share for each view: %d" % (ok, split))
    print("best guess of the key from the view: %.3f at most; control, where the good signer may fall: %.3f to %.3f"
          % (max(map(guess, real)), min(map(guess, late)), max(map(guess, late))))
    assert ok == 12 and split < 12 and max(map(guess, real)) == Fr(1, 2) and max(map(guess, late)) > Fr(1, 2)
    kept, free = orders(True), orders(False)                      # a schedule that reads the view gives each view the chance that the fixed order of its moves gives
    real = [space(False, True, False, o) for o in kept]
    ok, split = (sum(space(True, True, x, o) == r for o, r in zip(kept, real)) for x in (False, True))
    print("of all %d full orders of moves, which cover each schedule, the simulator gives the real distribution on %d; control, with a nonce share for each view: %d" % (len(kept), ok, split))
    shown = [o for o in free if 1 not in space(False, False, False, o)]
    short = (("send", 0, 0), ("send", 0, 1), ("fall", 1, 0), ("fall", 2, 0))
    print("the view fixes the key on %d of them; control, where the good signer may fall: on %d of %d, among them two sends of one signer and falls of the others: %s"
          % (sum(1 not in r for r in real), len(shown), len(free), short in shown))
    assert ok == len(kept) and split < ok and all(1 in r for r in real) and short in shown


def raw(label, n):
    return hashlib.shake_256(repr(label).encode()).digest(n)


def search(seed, records, one):
    """Records of one party under one handle have coin keys of their own. Each starts a batch on a supplied string and shows its coin opener.
    Returns the calls of the PRF until a guess is the coin key of some record."""
    rng = random.Random(seed)
    keys, strings = rng.sample(range(2 ** 16), records), [0 if one else r for r in range(records)]
    shown = {raw((k, "draw", x, "coin"), 48) for k, x in zip(keys, strings)}
    for calls, k in enumerate(range(2 ** 16), 1):
        if raw((k, "draw", strings[0], "coin"), 48) in shown:
            assert k in keys
            return calls


def part4():
    print("== a classical search over the coin keys that meet one input, keys cut to 16 bits, mean calls in 40 runs")
    mean = lambda b, one: sum(search(s, b, one) for s in range(40)) / 40
    one, own = [mean(b, True) for b in (1, 16, 256)], mean(256, False)
    print("one string for 1, 16, 256 records: 2^%.1f, 2^%.1f, 2^%.1f; control, a string of its own for each of 256 records: 2^%.1f" % (*map(log2, one), log2(own)))
    assert one[2] < one[0] / 64 and own > one[0] / 2


class Refused(Exception):
    pass


MV, ML, MZ = 2 ** 8 * P ** 4, 2 ** 11, 2 ** 8 * ml.Q             # moduli of the shares of v, of the lock and of z
digit = lambda v, k: v // P ** k % P
accept = lambda v, cell: 5 <= (32 * digit(v, 3) // P - cell) % 32 <= 25
stream = lambda label, n, m: (np.frombuffer(raw(label, 8 * n), dtype="<u8") % np.uint64(m)).astype(np.int64)
part = lambda share, name, n, m: stream((share, name), n, m * 2 ** 10)          # the share of a ciphertext, in units of 2^-10 modulo m
pads = lambda peers, kind, view, j, n, m: sum((stream((k, kind, view, j), n, m) for _, k in peers), np.zeros(n, np.int64))


class Lock:
    """The public side of the lock at this number of signers. Signer 0 owns the first places."""

    def __init__(s, signers):
        s.bits = 4 if signers <= 8 else 3 if signers <= 32 else 2
        s.own = -(-256 // s.bits)
        s.places, s.kept = s.own * signers, {}

    def matrix(s, *name):
        """Lines of four negacyclic blocks, each cut to 240 columns, hashed from attempt, challenge, term and one digit of v'."""
        if name not in s.kept:
            i, j = np.ogrid[:256, :240]
            block = lambda b: np.concatenate([-b, b])[256 + i - j]
            s.kept[name] = np.vstack([np.hstack([block(stream((name, l, t), 256, P) - 384) for t in range(4)]) for l in range(-(-s.places // 256))])[:s.places].astype(np.int16)
        return s.kept[name].astype(np.int64)

    def terms(s, g, at, v, v1):
        """The terms of the lock on v - v' for the secrets in g, as fractions."""
        return sum((P ** n * (s.matrix(at, n, digit(v1, 3 - n)) @ g[n] * (v - v1) % P ** (4 - n)) for n in g), np.zeros(s.places, np.int64)) % P ** 4 / P ** 4

    def encode(s, uk):
        bits = np.append(np.unpackbits(np.frombuffer(uk, np.uint8), bitorder="little"), [0] * s.bits)[:s.own * s.bits].reshape(-1, s.bits)
        return np.append((bits << np.arange(s.bits)).sum(1) * 2 ** (11 - s.bits), np.zeros(s.places - s.own, np.int64))

    def decode(s, y):
        symbols = np.floor((y[:s.own] + 2 ** (10 - s.bits)) % ML / 2 ** (11 - s.bits)).astype(np.int64)
        return np.packbits((symbols[:, None] >> np.arange(s.bits) & 1).astype(np.uint8).reshape(-1)[:256], bitorder="little").tobytes()


class Key(Lock):
    """The secrets: s1, five lock secrets, the coin key of signer 0, and for each other party its share and its pair key with signer 0."""

    def __init__(s, seed, signers):
        super().__init__(signers)
        s.rng = np.random.default_rng(seed)
        s.s1, s.g = s.rng.integers(-4, 5, (5, 256)), s.rng.integers(0, 2, (5, 960)) - s.rng.integers(0, 2, (5, 960))
        s.coin, s.table, s.others = s.rng.bytes(32), s.rng.bytes(32), [s.party() for _ in range(signers - 1)]

    def party(s): return s.rng.bytes(32), s.rng.bytes(32)
    def cell(s, j): return int(stream((s.table, "cell", j), 1, 32)[0])
    def scalar(s, j, ct): return int(stream((s.table, "v", j, ct), 1, P ** 4)[0])
    def nonce(s, j): return stream((s.coin, "y", j), 1280, ml.Q)
    def product(s, ct): return ml.zmul(ml.sample_in_ball(ct), s.s1).reshape(-1)
    def passes(s, j, ct): return accept(s.scalar(j, ct), s.cell(j))


class Process:
    """Signer 0 in a session after R1. An attempt is a pair of batch and number. Each step runs once and in order, so a second answer takes a copy."""

    def __init__(p, k, batch, count, peers):
        p.k, p.J, p.peers, p.at, p.view = k, [(batch, n) for n in range(count)], peers, "R2", batch
        p.ct = {j: raw((k.table, "challenge", j), 48) for j in p.J}

    def step(p, name, then, reply):
        if p.at != name:
            raise Refused
        p.at, p.view = then, raw((p.view, name, reply), 64)

    def sent(p, kind, j, name, value, m, sigma):
        """A share with its noise and pad. value is the sum of all shares, in units of 2^-10 modulo m."""
        n = len(value)
        share = (value - sum(part(x, (kind, name), n, m) for x, _ in p.peers)) % (m * 2 ** 10)
        noise = np.random.default_rng(list(raw((p.k.coin, kind, p.view, j), 16))).normal(0, sigma * 2 ** 10, n)
        return ((share + np.rint(noise).astype(np.int64) + 2 ** 9) // 2 ** 10 + pads(p.peers, kind, p.view, j, n, m)) % m

    def r2(p):
        p.step("R2", "R3", p.J)
        return {j: dict(view=p.view, j=j, ct=ct, v=p.sent("v", j, (j, ct), np.array([p.k.scalar(j, ct) * 2 ** 18]), MV, 2.00172)) for j, ct in p.ct.items()}

    def r3(p, values):
        p.step("R3", "done", [values[j] for j in p.J])
        k, out = p.k, {}
        for j, ct in p.ct.items():
            v1, uk = values[j], raw((k.coin, "unlock", p.view, j), 32)
            lock = k.terms(dict(enumerate(k.g[:4])), (j, ct), k.scalar(j, ct), v1) + (0 if accept(v1, k.cell(j)) else k.matrix((j, ct), 4) @ k.g[4] % P / P)
            out[j] = dict(view=p.view, j=j, ct=ct, v1=v1, lock=(p.sent("lock", j, (j, ct, v1), np.rint(lock * ML * 2 ** 10).astype(np.int64), ML, 4.250945) + k.encode(uk)) % ML,
                          z=(2 ** 8 * k.nonce(j) + p.sent("z", j, ct, k.product(ct) * 2 ** 18, MZ, 2.00172) + stream(("mask-z", j, uk), 1280, MZ)) % MZ)
        return out


# The adversary. It reads messages, public values and the secrets of fallen parties alone.
def strip(fallen, kind, m, name, y, mod):
    """A message less the pads of the fallen parties, plus their shares."""
    return (y - pads(fallen, kind, m["view"], m["j"], len(y), mod) + sum((part(x, (kind, name), len(y), mod) for x, _ in fallen), np.zeros(len(y), np.int64)) % (mod * 2 ** 10) / 2 ** 10) % mod


def lock_sum(fallen, m): return strip(fallen, "lock", m, (m["j"], m["ct"], m["v1"]), m["lock"], ML)
def scalar(fallen, m): return int((strip(fallen, "v", m, (m["j"], m["ct"]), m["v"], MV)[0] + 2 ** 7) // 2 ** 8) % P ** 4


def crossed(a, fallen, gap, four):
    """Lock secret 0 by least squares. four holds, for each attempt, the answers to two values of digit 3, each with two values of digit 2 that lie gap apart."""
    d, B = [], []
    for m in four:
        y = [lock_sum(fallen, x) for x in m]
        d.append(ml.centre(y[0] - y[1] - y[2] + y[3], ML)[a.own:])
        B.append(np.subtract(*(a.matrix((x["j"], x["ct"]), 0, digit(x["v1"], 3)) for x in m[::2]))[a.own:] * (gap * ML / P ** 2))
    return np.clip(np.rint(np.linalg.lstsq(np.vstack(B), np.concatenate(d), rcond=None)[0]), -1, 1).astype(np.int64)


def opened(a, fallen, g, v, m):
    """The nonce share of signer 0 plus c s1, if the known terms leave its unlock string bare."""
    uk = a.decode(lock_sum(fallen, m) - ML * a.terms(g, (m["j"], m["ct"]), v, m["v1"]))
    z = strip(fallen, "z", m, m["ct"], m["z"] - stream(("mask-z", m["j"], uk), 1280, MZ), MZ)
    return ((z + 2 ** 7) // 2 ** 8).astype(np.int64) % ml.Q


def four(seed, signers, count, stands, later=0, shift=P // 2):
    """Nobody is corrupt. Signer 0 is resumed four times before R3, and later the other signers fall, but for those that stand.
    Then come sessions with no copy, beside signers - 1 corrupt parties, on attempts that the test rejects, with the top digit moved by shift. Returns the true values found and the responses opened."""
    k, a, gap = Key(seed, signers), Lock(signers), 6
    p = Process(k, 0, count, k.others)
    p.r2()
    v = {j: k.scalar(j, p.ct[j]) for j in p.J}                    # shown when R2 closes
    y = [copy(p).r3({j: x % P ** 2 + mid * P ** 2 + top * P ** 3 for j, x in v.items()}) for top in (100, 500) for mid in (5, 5 + gap)]
    fallen = k.others[stands:]
    found = crossed(a, fallen, gap, [[x[j] for x in y] for j in p.J])
    peers, batch, hits = fallen + [k.party() for _ in range(stands)], 0, []
    while len(hits) < later:
        batch += 1
        p = Process(k, batch, 1, peers)
        two, (j,) = p.r2(), p.J
        if not k.passes(j, p.ct[j]):
            v = scalar(peers, two[j])
            m = p.r3({j: v % P ** 3 + (digit(v, 3) + shift) % P * P ** 3})[j]
            hits.append((opened(a, peers, {0: found}, v, m) == (k.nonce(j) + k.product(m["ct"])) % ml.Q).all())
    return int((found == k.g[0]).sum()), sum(hits)


def part5():
    seeds, who = (1, 2, 3), ((0, "all good signers fall later"), (1, "control: one good signer never falls"))
    print("== four recorded answers to the last round, 17 signers, the lock at its true sizes")
    for stands, name in who:
        out = [four(seed, 17, 1, stands, 12) for seed in seeds]
        print("%s: values of the lock secret found, of 960: %s; later rejected attempts opened: %d of 36" % (name, ", ".join(str(o[0]) for o in out), sum(o[1] for o in out)))
        assert all((o[0] == 960, o[1]) == (not stands, 0 if stands else 12) for o in out)
    out = [four(seed, 17, 1, 0, 12, 0) for seed in seeds]
    print("control: all good signers fall later, and the top digit stays true: later rejected attempts opened: %d of 36" % sum(o[1] for o in out))
    assert all(o == (960, 0) for o in out)
    sizes = ((2, 28), (3, 14), (8, 4), (12, 2))
    print("== the same with fewer signers, in one session: %s" % ", ".join("%d signers and %d attempts" % x for x in sizes))
    for stands, name in who:
        out = [four(1, n, count, stands)[0] for n, count in sizes]
        print("%s: values found, of 960: %s" % (name, ", ".join(map(str, out))))
        assert all((o == 960) == (not stands) for o in out)
    out = [four(1, n, 1, 0)[0] for n, _ in sizes[:3]]
    print("control: all good signers fall later, least squares on one attempt alone at 2, 3 and 8 signers: values found, of 960: %s" % ", ".join(map(str, out)))
    assert max(out) < 960
    p = Process(Key(1, 2), 0, 1, [])
    p.r2(), p.r3({p.J[0]: 0})
    try:
        p.r3({p.J[0]: 1})
        raise AssertionError
    except Refused:
        print("control: with no copy the signer refuses a second answer")


if __name__ == "__main__":
    part1(); part2(); part3(); part4(); part5()
