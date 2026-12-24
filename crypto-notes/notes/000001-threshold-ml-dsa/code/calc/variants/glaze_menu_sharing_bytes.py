"""Opened sums in bytes on the key on small groups: what a sum that misses (O) shows (proofs/glaze-menu.md, section 3).

Run: python3 glaze_menu_sharing_bytes.py   (about five minutes; needs a C compiler)
Keys at 17 of 25 on ML-DSA-65, on classes of Table O2 with four kinds, with nine honest parties. Numbers, variances, steps, senders and bytes are those of the text.
The reader holds t, the sent bytes and all that Lemma 2 of proofs/glaze-group-keys.md calls known: the offsets of the inner copies, all other copies and the corrupt parts.
A coalition does not hold the offsets. For each coefficient of the hidden part the reader keeps the integers that fit all bytes. It takes the 1,280 surest coefficients and
solves for the others modulo q. If this fails and at most 250 of them are open, it runs LLL. Then it signs a new message for the stock verifier. It reads no kept sum and no
release, and it runs no stronger reduction, so a line with no forgery shows what is left and not that the key is safe.
t shows only if the key check passes, and the check is not run. The script computes the variance of the rests on the sums as they are formed, and from it the mean count of
honest rests that fail, by the estimate of _glaze_joined.py on the rows of menus F and H, which also stand for groups under nine. Corrupt parties send sums as honest ones do.
Rounded normal values stand for the samplers. Copies that are not inner enter a sum as known terms only, so those with the same honest members and size are drawn as
one vector with their summed variance. Only sums on sets of honest parties are formed, since the others hold no inner copy. No party tests (O) on its numbers.
A class whose sums read windows counts them in its steps, in the mean over sets, and takes the weights on bytes that make its rests least. It would take rows of its own,
with B from its variances, so the count on the printed rows is not tested there.
Each move runs with its rule dropped and under all rules. glaze_menu_sharing_toy.py plays the same rules on exact sums, inside the rounds.
"""
import ctypes
import hashlib
import subprocess
import sys
import tempfile
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb, isqrt
from pathlib import Path

import numpy as np
from numba import njit

from _few import rime
from _glaze_joined import key_fails
from _glaze_menu_join import LISTED, made
from _glaze_menu_sharing import Opened, Shape
from _group_keys import windows

ML, ST = rime("_mldsa"), rime("_steer")
PS, Q, N, M, RHO = ML.SETS[65], ML.Q, 25, 9, (5.141, 1.702)
GOOD, KINDS, ONE = tuple(range(0, N, 3)), (1, 2, 2, 3), 12      # the honest parties, the sizes of the kinds, and the party with a faulty build or a fault
NEAR = np.arange(-42, 43)      # the integers that the reader tries, around the centre that the offsets give
H = lambda *a: hashlib.shake_256(repr(a).encode()).digest(32)
rng_of = lambda *a: np.random.default_rng(list(H(*a)))
both = lambda f: np.repeat([f(x) for x in RHO], [PS.n1, PS.n2])
holding = lambda P, z: [tuple(sorted(P + x)) for x in combinations([j for j in GOOD if j not in P], z - len(P))]
table = cache(lambda h, tune: Opened(h, tune, "kept"))
numbers = lambda h, tune: [dict(zip(range(d, h + 1), c)) for d, c in zip(KINDS, table(h, tune).c)]
byte = lambda u, step: np.clip((2 * u + step) // (2 * step), -127, 127)
terms = lambda k, d, z: comb(N - d, z - d) * (1 if z <= k.h else Fraction(k.omega[z] * comb(k.h, d), comb(z, d)))      # copies of size z in a sum for d parties
FOLDER = tempfile.TemporaryDirectory()
subprocess.check_call(["cc", "-O2", "-shared", "-fPIC", "-o", FOLDER.name + "/lll.so", str(Path(__file__).with_name("_glaze_menu_sharing_lll.c")), "-lm"])
LLL = ctypes.CDLL(FOLDER.name + "/lll.so").reduce


class Copies:
    """The class, and one vector for each inner copy: the copy itself for the parties, its offset for the reader. All values are in steps of the grid."""

    def __init__(s, seed, h, tune, inner=None):
        s.seed, s.h, s.tune, s.k = seed, h, tune, table(h, tune)
        s.var = {z: both(lambda rho: s.k.steps(z, rho)) for z in range(1, M + 1)}
        s.inner = inner or {(Z, W): s.normal(1, z, Z, W) for z in range(1, M + 1) for Z in combinations(GOOD, z) for W in windows(Z, h)}
        s.size = cache(s.size)

    def normal(s, count, z, *name): return np.rint(rng_of(s.seed, z, name).standard_normal(PS.n1 + PS.n2) * np.sqrt(count * s.var[z])).astype(np.int64)

    def size(s, P, z):
        """The sum of the copies on all sets of z parties, over their windows that hold P, and the number of inner copies in it."""
        places = [(Z, W) for Z in holding(P, z) for W in windows(Z, s.h) if set(P) <= set(W)]
        if z <= s.h:
            other = sum(s.normal(comb(N - M, z - y), z, I) for y in range(len(P), z) for I in holding(P, y))
        else:
            a, b = P[0], P[-1]
            count = comb(N - 1, z - 1) * s.k.kappa[z] if a == b else sum(comb(a, u) * comb(b - a - 1, v) * comb(N - 1 - b, z - 2 - u - v) * sum(u in W and u + v + 1 in W for W in windows(range(z), s.h))
                                                                         for u in range(z - 1) for v in range(z - 1 - u))
            other = s.normal(count - len(places), z, "windows", P)
        return other + sum(s.inner[x] for x in places), len(places)

    def total(s, P, c, top=M, out=None):
        """U on the numbers c, over the sizes up to top and less the term of the set out, and the factor on the hidden part in it."""
        parts = [(x, *s.size(P, z)) for z, x in c.items() if z <= top] + ([(-c[len(out)], s.inner[out, out], 1)] if out else [])
        return sum(x * u for x, u, _ in parts), sum(x * n for x, _, n in parts)

    def step(s, d, c): return both(lambda rho: isqrt(int(sum(x * x * terms(s.k, d, z) * s.k.steps(z, rho) for z, x in c.items()))) // 16)
    def digest(s, cs): return H("cd", s.h, s.tune, s.k.alpha, [(c, s.step(d, c)[[0, -1]].tolist()) for d, c in zip(KINDS, cs)])


@cache
def world(seed, h, tune):
    """The copies, the hidden part for the judge, and the known values."""
    w = Copies(seed, h, tune)
    own = lambda i: w.inner[(i,), (i,)] if i in GOOD else w.normal(1, 1, i)
    part = {i: (own(i) + np.rint(rng_of(seed, "psi", i).standard_normal(PS.n1 + PS.n2) * 32 * M * 8 ** 0.5).astype(np.int64) + 16 * M) // (32 * M) for i in range(N)}
    hidden, rho, key = sum(part[i] for i in GOOD), H(seed, "rho"), sum(part.values())
    t = (ML.mat_vec(ML.expand_a(PS, rho), key[:PS.n1] % Q, ML.ZETAS) + key[PS.n1:]) % Q
    return w, hidden, dict(copies=Copies(seed, h, tune, {x: n - 32 * hidden for x, n in w.inner.items()}), corrupt=key - hidden, rho=rho, t=t)


def flip(c, bit): return c | {1: (abs(c[1]) ^ 1 << bit) * (1 if c[1] > 0 else -1)}


def party(w, i, description, drop, top=M, build=None, fault=()):
    """The bytes that the honest party i sends, or None if it refuses. A build holds other numbers for good, and a fault acts on the first of the two formings of one sum."""
    own = build or numbers(w.h if drop != "no windows" else M, w.tune)
    if drop != "c in cd" and description["cd"] != w.digest(own):
        return None
    cs, out = description.get("numbers", own) if drop == "own c" else own, {}
    for v, (d, c) in enumerate(zip(KINDS[:3], cs)):      # the fourth kind is kept
        for P in combinations(GOOD, d):
            if P[sum(P) % d] == i:
                form = lambda c=c, out=None: byte(w.total(P, c, top if drop == "all supersets" else M, out)[0], w.step(d, cs[v]))
                out[v, P] = form(flip(c, fault[1])) if d == 1 and "bit" in fault else form(out=fault[1]) if d == 1 and "out" in fault else form()
                if drop != "bytes twice" and (out[v, P] != form()).any():
                    return None
    return out


@cache
def rates(tune):
    """For each listed size, the chance that one rest fails the check, as a function of its variance over the one of the class."""
    rows = [made(*x) for x in LISTED if x[0] // 10 == (45 if tune == "17" else 47)]
    return {r.signers: (lambda more, r=r, f=key_fails(r, 20000): min(1, f(r.big_b / more ** 0.5)[0] / r.rests)) for r in rows}


def check(h, tune, formed, by, alone):
    """Sums stand on the numbers 'formed' and on the steps of the numbers 'by', at all parties or, for the first kind, at one alone.
    Gives the least and the largest variance of a rest over the one of the class, and the mean count of honest rests that fail the check."""
    k, sound, seen, count = table(h, tune), numbers(h, tune), [], 0
    unit = lambda cs, v: 16 / float(sum(x * x * terms(k, KINDS[v], z) * k.alpha[z] for z, x in cs[v].items())) ** 0.5
    for size, rate in rates(tune).items():
        s, g, w, idle = Shape(h, size, "kept"), k.weights(size), np.array(k.data[str(size)][1]) / 2 ** 24, N - size
        mass = s.count * [float(k.alpha[z]) for z in s.z]
        goal = np.array([float(g.get((z, z - a), 0)) for z, a in s.own] + [0.0] * len(s.other))
        along = lambda cs, by, v: unit(by, v) * np.array([cs[v].get(z, 0) * (z <= h) for z in s.z])
        column = lambda moved: np.array([hit * (along(formed, by, v) if moved(mine) else along(sound, sound, v)) for hit, (v, mine, _, _) in zip(s.hits, s.kinds)]).T
        if alone:      # its own rests, and those of the others, where it is absent or signs
            left, change = goal - column(lambda mine: False) @ w, along(formed, by, 0) - along(sound, sound, 0)
            a = np.array([a for _, a in s.own + s.other])
            held = lambda kind, share: (mass * share) @ ((left - w[s.kinds.index(kind)] * change) ** 2 - left ** 2)
            cases = [(comb(24, size - 1), mass @ (goal - column(lambda mine: mine) @ w) ** 2 - mass @ left ** 2), (8 * comb(23, size - 2), held((0, 0, 1, 0), (s.z - a - (np.arange(len(a)) < len(s.own))) / (size - 1)))]
            cases = [(n, 1 + x / k.variance(size)) for n, x in cases + ([(8 * comb(23, size - 1), held((0, 0, 0, 1), a / idle))] if idle else [])]
        else:
            rows, right = [column(lambda mine: True) * np.sqrt(mass)[:, None], np.diag(np.sqrt(s.sets / 12))], [goal * np.sqrt(mass), 0 * w]
            wide = [z for z in range(h + 1, M + 1) if z in formed[0]]
            for z in wide:      # a window holds the signer or not, b other signers and a absent parties; the rest weighs only windows of sets with no other signer
                for mine, a in ((x, y) for x in (0, 1) for y in range(h - x + 1)):
                    weighed = k.kappa[z] * comb(idle, z - 1) * (mine and a == h - 1)
                    n = comb(N, z) * k.omega[z] * comb(size - 1, h - mine - a) * comb(idle, a) / comb(N, h) - weighed
                    line = np.array([unit(by, v) * formed[v][z] * (own <= mine) * comb(h - mine - a, x) * comb(a, y) for v, own, x, y in s.kinds])
                    rows.append(np.outer(np.sqrt([n * float(k.alpha[z]), weighed * float(k.alpha[z])]), line))
                    right.append([0, (weighed * float(k.alpha[z])) ** 0.5 * float(g.get((z, 1), 0))])
            if wide:
                right[0] = right[0] * (s.z <= h)
            rows, right = np.vstack(rows), np.concatenate(right)
            w = np.linalg.lstsq(rows, right, rcond=None)[0] if wide else w
            cases = [(9 * comb(24, size - 1), ((right - rows @ w) ** 2).sum() / k.variance(size))]
        seen += [x for _, x in cases]
        count += sum(n * rate(x) for n, x in cases)
    return min(seen), max(seen), count


@njit(cache=False)
def solve(a, n):
    """Brings the first n columns to the unit matrix modulo q. False if they are singular."""
    for c in range(n):
        p = c
        while p < n and a[p, c] == 0:
            p += 1
        if p == n:
            return False
        for j in range(c, a.shape[1]):
            a[c, j], a[p, j] = a[p, j], a[c, j]
        inv, base, e = 1, a[c, c], 8380415
        while e:
            inv = inv * base % 8380417 if e & 1 else inv
            base, e = base * base % 8380417, e >> 1
        for j in range(c, a.shape[1]):
            a[c, j] = a[c, j] * inv % 8380417
        for r in range(c + 1, n):
            f = 8380417 - a[r, c]
            for j in range(c, a.shape[1]):
                a[r, j] = (a[r, j] + f * a[c, j]) % 8380417
    for c in range(n - 1, -1, -1):
        for r in range(c):
            f = 8380417 - a[r, c]
            for j in range(n, a.shape[1]):
                a[r, j] = (a[r, j] + f * a[c, j]) % 8380417
    return True


@cache
def matrix(rho):
    ahat, one = ML.expand_a(PS, rho), np.eye(PS.n1, dtype=np.int64)
    return ahat, np.array([ML.mat_vec(ahat, x, ML.ZETAS) for x in one]).T


def reader(known, sent, guesses):
    """guesses(kind, P) lists ways in which this sum may have been formed, each as numbers, numbers for the step, top and out. The reader takes the one that makes the bytes likeliest.
    Gives the masses on the integers near the centre, the centre, the deviation beside the offsets, and the number of sums that are known values."""
    w = known["copies"]
    var = 1 / sum(1024 / w.var[len(Z)] for Z, _ in w.inner)
    centre = -var * sum(32 * o / w.var[len(Z)] for (Z, _), o in w.inner.items())
    near = np.rint(centre).astype(np.int64)[:, None] + NEAR
    prior = np.exp(-(near - centre[:, None]) ** 2 / (2 * var[:, None]))
    prior /= prior.sum(1, keepdims=True)
    mass, plain = prior.copy(), 0
    for (v, P), b in sent.items():
        sound = numbers(w.h, w.tune)[v]
        if (byte(w.total(P, sound)[0], w.step(len(P), sound)) == b).all():
            plain += 1
            continue
        fits = []
        for c, by, top, out in guesses(v, P):
            u, r = w.total(P, c, top, out)
            fits.append(byte(u[:, None] + 32 * r * near, w.step(len(P), by)[:, None]) == b[:, None])
        mass *= max(fits, key=lambda f: np.log((prior * f).sum(1) + 1e-300).sum())
    return mass / mass.sum(1, keepdims=True), near, np.sqrt(var), plain


def signs(known, rows, right, seed):
    """The first part of the key from 1,280 equations, and a signature under it. True if the stock verifier accepts."""
    a, ahat = np.hstack([rows, right[:, None] % Q]), matrix(known["rho"])[0]
    solve(a, PS.n1)
    s1, t1, rng = ML.centred(a[:, -1]), ML.power2round(known["t"])[0], rng_of("forge", seed)
    pk = ML.pk_encode(known["rho"], t1)
    mu = ML.message_hash(pk, b"", b"never approved")
    for _ in range(100):
        y = rng.integers(-2 ** 18, 2 ** 18, PS.n1)
        w1 = ML.decompose(PS, ML.mat_vec(ahat, y % Q, ML.ZETAS))[0]
        ct = hashlib.shake_256(mu + ML.w1_encode(PS, w1)).digest(PS.ctilde)
        c = ML.sample_in_ball(PS, ct)
        if sig := ST.combine(PS, ahat, t1, w1, ct, c, (y + ML.times(c, s1)) % Q):
            return ML.stock_verify(PS, pk, b"", b"never approved", sig)
    return False


def forge(known, mass, near, seed, spare=70):
    """Gives 1 for a forgery by linear algebra, 2 for one after LLL, and else 0."""
    mode = near[np.arange(len(near)), mass.argmax(1)]
    best, error = mode + known["corrupt"], (mass * (near - mode[:, None]) ** 2).sum(1)
    order = np.argsort(error, kind="stable")
    rows, right = np.vstack([np.eye(PS.n1, dtype=np.int64), matrix(known["rho"])[1]])[order], np.concatenate([best[:PS.n1], known["t"] - best[PS.n1:]])[order] % Q
    if signs(known, rows[:PS.n1], right[:PS.n1], seed):
        return 1
    n = PS.n1 - int((error == 0).sum())
    if n > 250:
        return 0
    a = np.hstack([rows[:PS.n1].T, rows[PS.n1:PS.n1 + spare].T]).copy()      # the next equations as sums of the first 1,280, whose last n have small errors
    solve(a, PS.n1)
    d, sums = spare + n + 1, a[:, PS.n1:]
    basis = np.diag([Q] * spare + [1] * (n + 1))
    basis[spare:-1, :spare], basis[-1, :spare] = ML.centred(sums[-n:]), ML.centred((sums * right[:PS.n1, None] % Q).sum(0) - right[PS.n1:PS.n1 + spare])
    if (at := LLL(basis.ctypes.data_as(ctypes.c_void_p), d, ctypes.c_int64(d))) < 0:
        return 0
    right[PS.n1 - n:PS.n1] += basis[at, spare:-1] * basis[at, -1]
    return 2 * signs(known, rows[:PS.n1], right[:PS.n1], seed)


def play(seed, h, tune, drop, named=None, top=M, build=None, fault=()):
    """One key. The move is the same with and without the rule: the description names numbers, a build or a fault is in place, and the reader tries the same guesses."""
    w, hidden, known = world(seed, h, tune)
    sound, wide = numbers(h, tune), numbers(M, tune)
    description = dict(cd=w.digest(wide if drop == "no windows" else sound)) | (dict(numbers=named) if named else {})
    sent = [party(w, i, description, drop, top, build if i == ONE else None, fault if i == ONE else ()) for i in GOOD]
    if None in sent:
        return None
    faults = lambda v, P: [(flip(sound[0], b), sound[0], M, None) for b in range(20)] + [(sound[0], sound[0], M, Z) for z in (1, 2) for Z in holding(P, z)]
    guesses = faults if fault else lambda v, P: [(c, c, top, None) for c in [(named or build or wide if named or build or top == M else sound)[v]]]
    mass, near, dev, plain = reader(known, {x: b for y in sent for x, b in y.items()}, guesses)
    assert (mass[near == hidden[:, None]] > 0).all()      # the judge: the true value fits in each place
    fixed, left = (mass > 0).sum(1) == 1, (mass * near ** 2).sum(1) - (mass * near).sum(1) ** 2
    halves = lambda x, f: [f(x[:PS.n1]), f(x[PS.n1:])]
    return plain, *halves(fixed, np.sum), *halves(left / dev ** 2, lambda x: np.sqrt(max(x.mean(), 0))), forge(known, mass, near, seed)


def rests(h, tune, rule, named=None, top=M, build=None, fault=()):
    """The check on the sums of this move. One copy of a pair, among 24 in its sum, is not counted."""
    sound = numbers(h, tune)
    by = named or build or (numbers(M, tune) if rule == "no windows" else sound)
    first = flip(by[0], fault[1]) if "bit" in fault else by[0] | {1: 0} if fault == ("out", (ONE,)) else by[0]
    return check(h, tune, [{z: x for z, x in c.items() if z <= top} for c in [first, *by[1:]]], by, bool(build or fault))


other = lambda c: [c, *numbers(9, "17")[1:]]      # other numbers for the first kind
FIRST = numbers(9, "17")[0]
# The rule, the move, the class, the forgery that follows once the rule is dropped, as forge() names it, and whether the check lets most such runs pass.
MOVES = (("own c", "the description names 1 for the party itself and no other number of the first kind", 9, "17", dict(named=other({1: 1})), 1, True),
         ("c in cd", "bit 24 of the first number is flipped in the build of one party", 9, "17", dict(build=other(flip(FIRST, 24))), 1, True),
         ("c in cd", "this number has the other sign, and the check then stands in the way", 9, "17", dict(build=other(FIRST | {1: -FIRST[1]})), 1, False),
         ("c in cd", "this number is too large by one", 9, "17", dict(build=other(FIRST | {1: FIRST[1] + 1})), 0, True),
         ("all supersets", "sums leave out the sets of nine", 9, "17", dict(top=8), 0, True),
         ("all supersets", "sums leave out the sets of eight and nine", 9, "17", dict(top=7), 0, True),
         ("all supersets", "sums leave out the sets of seven to nine", 9, "17", dict(top=6), 1, True),
         ("all supersets", "sums leave out the sets of five", 5, "17", dict(top=4), 1, True),
         ("no windows", "sums read windows, on the numbers for groups of nine", 7, "17", {}, 0, None),
         ("no windows", "sums read windows, on the numbers for groups of nine", 6, "17", {}, 1, None),
         ("no windows", "sums read windows, on the numbers for groups of nine", 5, "17", {}, 1, None),
         ("bytes twice", "bit 17 of the first number flips once, in the sum for one party", 9, "17", dict(fault=("bit", 17)), 1, True),
         ("bytes twice", "bit 15 flips", 9, "17", dict(fault=("bit", 15)), 0, True),
         ("bytes twice", "the own copy is left out of this sum once", 9, "17", dict(fault=("out", (ONE,))), 0, True),
         ("bytes twice", "the own copy is left out of this sum once", 9, "mix", dict(fault=("out", (ONE,))), 2, True),
         ("bytes twice", "the copy of a pair is left out of this sum once", 9, "17", dict(fault=("out", (ONE, ONE + 3))), 0, True))
SEEDS = range(2)


def words(x):
    if None in x:
        return "a party refuses" if x == [None] * len(x) else "some runs end"
    span = lambda k, f: f % min(y[k] for y in x) + ("" if f % min(y[k] for y in x) == f % max(y[k] for y in x) else " to " + f % max(y[k] for y in x))
    return "%s of 81 sums are known values, fixed %s of 1280 and %s of 1536, deviation left %s and %s, forged %d of %d%s" % (
        span(0, "%d"), span(1, "%d"), span(2, "%d"), span(3, "%.2f"), span(4, "%.2f"), sum(y[5] > 0 for y in x), len(x), " after LLL" * any(y[5] == 2 for y in x))


if __name__ == "__main__":
    bad = 0
    print("rule | groups, tuning | move | with the rule dropped: variance of rests over the computed one, mean count of rests that fail the check; the reader | under all rules")
    print("Deviations are over those that the offsets leave. On sound sums the counts are %.2g and %.2g for the two tunings" % tuple(check(9, x, numbers(9, x), numbers(9, x), False)[2] for x in ("17", "mix")))
    for rule, text, h, tune, more, key, stands in MOVES:
        gone, kept = [play(seed, h, tune, rule, **more) for seed in SEEDS], [play(seed, h, tune, None, **more) for seed in SEEDS]
        low, high, count = rests(h, tune, rule, **more)
        holds = all(x is None or x[:3] == (81, 0, 0) and not x[5] for x in kept) and None not in gone and all(x[5] == key for x in gone) and stands in (None, count < 0.5)
        bad += not holds
        print("%s %s | %d, %s | %s | %.2f to %.2f, %.2g; %s | %s" % ("ok  " if holds else "FAIL", rule, h, tune, text, low, high, count, words(gone), words(kept)), flush=True)
    sys.exit(1 if bad else 0)
