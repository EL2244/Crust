#!/usr/bin/env python3
"""Figures and small plays for proofs/glaze-lasting-marks.md: lost marks, crashes, counts of the attacks, false marks and honest runs.

Run: python3 glaze_lasting_marks.py   (from code/calc/variants; seconds)
Part 1 prints the factors of Lemma 1. Part 2 finds the best strategy on small digits by exact recursion and holds it against them. Part 3 searches all orders of
loads, acts, writes, crashes, set-ups and drops, and plays bets on a model of a disk, with duties kept and dropped. Parts 4 to 6 are counts and rates.
"""
import random
from collections import deque
from fractions import Fraction as Fr
from functools import lru_cache
from itertools import product
from math import comb, factorial, log2, prod

import mpmath as mp
import numpy as np

from _lasting_pool import P, ROWS, bt
from lasting_pool_rows import width

B, NC, D, Q = 11, 31, 8, ROWS["late 256"]["Q"]
good = True


def check(what, ok):
    global good
    good &= bool(ok)
    print("ok  " if ok else "FAIL", what)


def phi(F, f, v, b=B, n=NC): return (1 + (F + 1) / (2**b - F)) ** (n * f) * v ** (1 / log2(2**b / (2 * F + 1)))
def col(F, f, v): return log2(v * f * comb(F + D + 1, D + 1)) - B * (D + 1)
def up(x, k=1): return np.ceil(x * 10**k - 1e-9) / 10**k


print("1. 17 of 25: F | log2 eps_col after one set-up; at the cap | phi and its log2 after one set-up; at the cap | log2 of a run, of 2^64 runs, of a hash call on Check, at the cap")
for F in (0, 1, 2, 4, 8, 16, 32, 64, 128):
    a, z = phi(F, 16, 9), phi(F, 16, 9 << 10)
    print("   %d | %.1f; %.1f | %.4g, %.1f; %.4g, %.1f | %.1f, %.1f, %.1f" % (F, up(col(F, 16, 9)), up(col(F, 16, 9 << 10)), up(a, 2), up(log2(a)), up(z, 2), up(log2(z)),
          up(log2(z) - 131.2), up(log2(z) - 67.2), up(log2(9 * z) - 219.4)))
worst = lambda F: max(phi(F, t - 1, (n - t + 1) << 10) for n in range(4, 33) for t in range(2, n + 1))
print("   worst phi for N <= 32 at the cap, F = 0, 2, 8: %.2f, %.2f, %.1f; one verifier and 24 provers at the cap: %.2f" % (up(worst(0), 2), up(worst(2), 2), up(worst(8)), up(phi(0, 24, 1 << 10), 2)))
line = lambda F: all((2 if s <= 2 * F + 1 else (s + 1) / (s - F)) <= (1 + (F + 1) / (2**B - F)) * (2**B / s) ** (1 / log2(2**B / (2 * F + 1))) * (1 + 1e-12) for s in range(1, 2**B + 1))
check("the bound on one column holds at all sizes, for F = 0 to 511", all(line(F) for F in range(512)))
check("control: with the exponent halved it fails", any(1.5 > (1 + 2**-B) * (2**B / s) ** (1 / 22) for s in (2,)))

print("2. Best strategies on one pair: columns, bits, F | chance of g known columns, its bound | mean count of families, its bound")


def best(n, b, F, gain, early):
    """The state is the sizes of the sets, with 0 for a known column. An early test names sets of any sizes and must pass. A late test names one digit in one column."""
    @lru_cache(None)
    def late(s, left):
        out = gain(s)
        for c, x in enumerate(s):
            if x:
                hit = late(tuple(sorted(s[:c] + (0,) + s[c + 1:])), left)
                miss = late(tuple(sorted(s[:c] + (x - 1,) + s[c + 1:])), left - 1) if left and x > 1 else 0
                out = max(out, hit / x + miss * Fr(x - 1, x))
        return out
    return late, max(Fr(prod(s), 2 ** (b * n)) * early(late, tuple(sorted(x if x > 1 else 0 for x in s))) for s in product(range(1, 2**b + 1), repeat=n))


def families(late_for, s, F):
    """The sum over sets I of unknown columns of the best chance that all of I become known."""
    free = [x for x in s if x]
    return sum(late_for(tuple(sorted(x for x, k in zip(free, pick) if k)), F) for pick in product((0, 1), repeat=len(free)))


for n, b, F in ((3, 3, 0), (3, 3, 1), (2, 4, 2), (3, 4, 3)):
    g = 2
    reach = best(n, b, F, lambda s: Fr(s.count(0) >= g), lambda late, s: late(s, F))[1]
    whole = best(n, b, F, lambda s: Fr(not any(s)), lambda late, s: 0)[0]
    tries, sizes = 8, list(product(range(1, 2**b + 1), repeat=n))
    value = 0
    for _ in range(tries):
        value = max(float(Fr(prod(s), 2 ** (b * n))) * max(float(families(whole, tuple(x if x > 1 else 0 for x in s), F)), value) + (1 - prod(s) / 2 ** (b * n)) * value for s in sizes)
    bound, top = comb(F + g, g) / 2 ** (b * g), phi(F, 1, tries, b, n)
    print("   %d, %d, %d | %.4f, %.4f | over %d set-ups %.3f, %.3f" % (n, b, F, reach, bound, tries, value, top))
    check("both lie under their bounds, and the first meets it", abs(reach - bound) < 1e-12 and value <= top)

print("3a. All orders at one party, with two set-ups: the clause that is dropped | states | what some order reaches")
FIELDS = "L LU S SU lives su drop shown nxt named ended erased".split()


def moves(st, gone):
    """L is the last reported list (store, marked) and LU the unsettled ones. S is the lasting store, and SU holds what an open write or erasure may show (0 for none).
    A life is (store, marked, owed list, kind). named holds the set-ups whose last write the reduction has named, and ended those that a later start ended before this."""
    L, LU, S, SU, lives, su, drop, shown, nxt, named, ended, erased = st
    put = lambda **k: tuple(k.get(f, x) for f, x in zip(FIELDS, st))
    free, found, none = "one holder" in gone or not (lives or su or drop), {S or 0} | SU, frozenset()
    if (free and not lives) or (gone == "one life" and len(lives) == 1):
        for s in found - {0}:
            for l in {L} | LU:
                l = (s, False) if l is None and gone == "order of a drop" else l
                if l and l[0] == s:
                    if gone == "write at a load":
                        yield put(lives=lives + ((s, l[1], None, None),), S=s, SU=none, named=named | {s}, shown=shown | ({s} if l[1] else none))
                    else:
                        yield put(lives=lives + ((s, l[1], l, "load"),), LU=LU | {l})
    for i, (s, m, owed, kind) in enumerate(lives):
        rest = lambda x: lives[:i] + x + lives[i + 1:]
        if owed:
            k = dict(S=s, SU=none, named=named | {s}) if kind == "load" else {}
            yield put(L=owed, LU=frozenset(x[2] for x in rest(()) if x[2]), lives=rest(((s, owed[1], None, None),)), shown=shown | ({s} if owed[1] else none), **k)
        elif not m:
            for fail in (True, False):
                yield put(lives=rest(((s, m, (s, fail), "act"),)), LU=LU | {(s, fail)})
        yield put(lives=rest(()))
    if nxt <= 2 and not drop and free and 0 in found:
        k = {} if gone == "a start settles" else dict(S=None, SU=none)
        yield put(su=tuple(x for x in su if x[1] != "run") + ((nxt, "run"),), nxt=nxt + 1, ended=ended | (frozenset(range(1, nxt)) - named), **k)
    for i, (n, p) in enumerate(su):
        rest = lambda q: su[:i] + (((n, q),) if q else ()) + su[i + 1:]
        if p == "run" and 0 in found and n == nxt - 1:
            yield put(su=rest("list"), LU=LU | {(n, False)})
        if p == "list":
            yield put(su=rest("store"), L=(n, False), LU=none, SU=SU | {n, S or 0})
        if p == "store":
            yield put(su=rest(None), S=n, SU=none, named=named | {n})
            if "second try" in gone:
                yield put(su=rest("run"))
        yield put(su=rest(None))
    first, second = ("list", "store") if gone == "order of a drop" else ("store", "list")
    opened = lambda what: dict(SU=SU | {0, S or 0}) if what == "store" else dict(LU=LU | {None})
    closed = lambda what: dict(S=None, SU=none, erased=erased | {drop[1]}) if what == "store" else dict(L=None, LU=none)
    if not drop and any(found) and ("one holder" in gone or not su):
        yield put(lives=(), drop=(first, max(found)), **opened(first))
    if drop:
        if drop[0] == first:
            k = closed(first)
            k.update({f: (x - {S or 0} if f == "SU" and first == "store" else (x & {None} if f == "LU" else x)) for f, x in opened(second).items()})
            yield put(drop=(second, drop[1]), **k)
        else:
            yield put(drop=None, **closed(second))
        yield put(drop=None)


def search(gone):
    start = (None, frozenset(), None, frozenset(), (), (), None, frozenset(), 1, frozenset(), frozenset(), frozenset())
    seen, queue, bad = {start}, deque([start]), set()
    while queue:
        st = queue.popleft()
        for s, m, owed, _ in st[4]:
            if owed is None:
                bad |= {"a shown failure has no mark"} if s in st[7] and not m else set()
                bad |= {"steps on a store whose run had ended"} if s in st[10] else set()
                bad |= {"steps on an erased store"} if s in st[11] else set()
        for t in moves(st, gone):
            if t not in seen:
                seen.add(t)
                queue.append(t)
    return len(seen), sorted(bad)


for gone in ("", "one life", "one holder", "one holder, and a second try of the last write", "write at a load", "order of a drop", "a start settles"):
    n, bad = search(gone)
    print("   %s | %d | %s" % (gone or "none", n, "; ".join(bad) or "nothing"))
    check("some order breaks the reduction" if gone else "no order does", bool(bad) == bool(gone))

print("3b. Bets on a model of a disk: what is dropped or changed | digits of 5 bits read with no mark left, in 200 plays")


class Host:
    """One digit. The disk keeps the lasting list and a cache. A write takes one tick on a block that the disk holds, and two on a new one."""

    def __init__(h, rng, drop, salt, stuck, keeps):
        h.rng, h.drop, h.kind, h.stuck, h.keeps, h.digit, h.disk, h.cache, h.seen, h.at = rng, drop, salt, stuck, keeps, rng.randrange(32), frozenset(), None, set(), [0, 0]

    def write(h, marks, cut=9, fail=False):
        """It gives True at the report, and None after a crash at the tick cut or a failure."""
        h.at[1] += 1
        block = (tuple(h.at) if h.kind != "bytes" else 0, 0 if h.stuck or h.kind == "numbers" else h.rng.getrandbits(128), marks)
        ticks = 0 if h.drop == "write at a pass" and marks == h.disk else 1 if block in h.seen else 2
        if fail:
            h.cache = marks
        elif cut < ticks:
            if h.keeps:
                h.seen.add(block)
            if h.drop == "what a cut leaves" and len(marks) == 1:
                h.disk = marks
        else:
            h.seen.add(block)
            h.disk, h.cache = marks, None
            return True

    def load(h, power_cut=True):
        h.at = [h.at[0] + 1, 0]
        marks = h.disk if power_cut or h.cache is None else h.cache
        if h.drop != "write at a load":
            h.write(marks)
        return marks

    def test(h, guess, cut=9, fail=False, garbage=False):
        """What the adversary sees: the verdict or nothing. Prover 1 bets, or opens truly at the guess None, and prover 2 may fail on purpose."""
        ok = guess is None or guess == h.digit
        marks = h.disk | (set() if ok else {1}) | ({2} if garbage else set())
        if h.drop == "owed write":
            return ok
        if h.drop == "a report names no list":
            return marks == h.disk  # the host's report of the old list passes just then, and a crash follows
        if h.write(marks, cut, fail) is None:
            return ok if fail and h.drop == "stop at a failure" else None
        return ok


def play(seed, move, drop=None, salt="both", stuck=False, keeps=False, restore=False):
    """Bets on each digit in turn. The move is a crash at a tick, a write that fails, or a crash beside a prover that fails on purpose."""
    h = Host(random.Random(seed), drop, salt, stuck, keeps)
    h.load()
    if restore:
        old = h.disk, list(h.at)
        for _ in range(70):
            h.load()
            h.test(None)
        h.disk, h.at = old
    for guess in range(32):
        if 1 in h.load():
            return False
        seen = h.test(guess, *move)
        if seen is None and move[1]:
            seen = 1 not in h.load(False)
        if seen is None and move[2]:
            seen = h.load() == {2}
        if seen:
            return guess == h.digit and 1 not in h.load()
    return False


MOVES = ((1, False, False), (9, True, False), (9, False, False), (0, False, True))
cases = [("none", {}, 0)] + [(d, dict(drop=d), 1) for d in ("owed write", "write at a pass", "a report names no list", "stop at a failure", "write at a load", "what a cut leaves")]
cases += [("salt of %s, %s source, %s%s" % (k, "stuck" if s else "sound", "one restore" if r else "no restore", ", cut blocks are kept" if c else ""), dict(salt=k, stuck=s, restore=r, keeps=c), w)
          for k, s, r, c, w in (("bytes", 1, 0, 0, 1), ("bytes", 1, 0, 1, 0), ("bytes", 0, 1, 1, 0), ("numbers", 1, 0, 0, 0), ("numbers", 0, 1, 1, 1), ("both", 1, 0, 0, 0), ("both", 0, 1, 1, 0), ("both", 1, 1, 1, 1))]
for name, how, wins in cases:
    won = max(sum(play(s, move, **how) for s in range(200)) for move in MOVES)
    print("   %s | %d" % (name, won))
    check("one move wins all plays" if wins else "only the first two guesses win", won == 200 if wins else won <= 25)

print("4. Sixteen uniform bytes: log2 of the writes | log2 of the chance of one repeat, and of three, at one of nine parties")
for w in (40, 48):
    lam = 2.0 ** (2 * w - 129)
    print("   %d | %.1f, %.1f" % (w, up(log2(9 * lam)), up(log2(9 * lam**3 / factorial(3)))))
check("a million writes a second for eight years stay under 2^48", 10**6 * 8 * 365.25 * 86400 < 2**48)

one = np.ones(2048) / 2048
nine = one
for _ in range(8):
    nine = np.convolve(nine, one)
tail = 1 - np.cumsum(nine)
print("5. Failed bets for nine digits of one pair: mean %.1f, largest %d; the first of 16 pairs, mean %.0f" % ((np.arange(len(nine)) * nine).sum(), len(nine) - 1, (np.clip(tail, 0, 1) ** 16).sum()))
total = sum(prod(p - 13 - a for a in range(22)) for p in range(1, 13))
check("for each choice of 22 columns the sum over the points lies in (0, Q): at most 2^%.1f" % up(log2(12 * prod(range(21, 43)))), 0 < total and 12 * prod(range(21, 43)) < Q)

lg = lambda *x: log2(sum(2.0**e for e in x))
pair = lg(256 - 513, 128 - 254, log2(3) + 256 - 512, 128 - 256, 192 - 508, 128 - 246, log2(36) - 128, 128 - 255, 64 - 249, -200, log2(10) - 128, 192 - 511, 256 - 512)
print("6. A false mark at 2^128 queries, 2^64 runs and R = 1, with the advantages and key generation at zero: log2 %.1f for a pair, %.1f for all pairs among 25" % (up(pair), up(pair + log2(300))))
mp.mp.dps, r, nodes = 60, ROWS["late 256"], np.polynomial.legendre.leggauss(10)


def decode(s, more):
    """16,384 slots. The error is a sum of s uniform roundings and a normal value, and it must stay under 1/2."""
    step = P * mp.mpf(2) ** -(bt(s) + more)
    dev = mp.sqrt(s * (width(r["pm"]) / Q) ** 2 + 2 * r["deg"] * s * (s - 1) * ((width(r["nz"]) ** 2 + mp.mpf(4) ** r["t"] / 12) / Q) ** 2)
    mass = lambda x: mp.fsum((-1) ** k * comb(s, k) * (x - k) ** (s - 1) for k in range(int(x) + 1)) / factorial(s - 1)
    spots = [(mp.mpf(i) / 4 + (1 + mp.mpf(x)) / 8, w / 8) for i in range(4 * s) for x, w in zip(*nodes)]
    return float(16384 * mp.fsum(w * mass(x) * mp.erfc((mp.mpf(1) / 2 - step * (x - mp.mpf(s) / 2)) / (dev * mp.sqrt(2))) for x, w in spots))


dec = {s: decode(s, s in (2, 4)) for s in range(2, 33)}
print("   Decode errs in a session with at most %.2g, at %d signers; at 7, 17 and 32: %.1g, %.1g, %.1g" % (max(dec.values()), max(dec, key=dec.get), dec[7], dec[17], dec[32]))
check("under 10^-5 for 2 to 32 signers; control, no further bit at two signers gives over 1%", max(dec.values()) < 1e-5 and decode(2, 0) > 0.01)
for s in (7, 17, 32):
    print("   an honest session of %d signers ends or decodes falsely with chance under %.2f%%" % (s, up(100 * (s * 6.3e-5 + 1e-6 + s * 48 * 8.3e-11 + 16384 / P + dec[s]), 2)))
room = r["bW"] / mp.sqrt(width(r["Y"]) ** 2 + 16384 * mp.mpf(P) ** 2 / 12 * (width(r["nz"]) ** 2 + mp.mpf(4) ** r["t"] / 12))
check("a sum of Check lies %.1f sqrt(s - 1) deviations inside its bound" % room, room > 11)
print("all checks pass" if good else "FAIL")
