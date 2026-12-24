#!/usr/bin/env python3
"""Chances of plain searches, under which no bound on an advantage or on a stream can lie, for security/ladder-rime.md,
proofs/rime-earned.md, lean/GUIDE.md, lean/BOUNDS.md and the claims in lean/MoulinHelped and lean/MoulinMajority.

    python3 search_floors.py

The search for a challenge is played against Verify with challenges of one coefficient, where it wins often enough to count.
"""
import hashlib
import importlib.util
import sys
from dataclasses import replace
from math import comb, log2, sqrt
from pathlib import Path

import numpy as np

spec = importlib.util.spec_from_file_location("_mldsa", Path(__file__).resolve().parent.parent / "rime/_mldsa.py")
m = sys.modules["_mldsa"] = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)
bad = []


def check(name, ok):
    print(f"  {name}: {'ok' if ok else 'FAIL'}")
    bad.extend([name] * (not ok))


def commitment(ps, ahat, t1, mu, z, c):
    w = (m.mat_vec(ahat, z % m.Q, m.ZETAS) - m.times(c, t1 << m.D)) % m.Q
    return hashlib.shake_256(mu + m.w1_encode(ps, m.use_hint(ps, np.zeros(ps.n2, bool), w))).digest(ps.ctilde)


def verify(ps, ahat, t1, mu, ctilde, z):
    """Verify_internal at an empty hint."""
    return np.abs(z).max() < ps.gamma1 - ps.beta and ctilde == commitment(ps, ahat, t1, mu, z, m.sample_in_ball(ps, ctilde))


print("The search for a challenge: fix c, vary z, hash, and keep z if c comes out; ML-DSA-65 with 1 in place of 49")
ps, tries = replace(m.SETS[65], tau=1), 51200
ahat = m.expand_a(ps, bytes(32))
t1 = np.frombuffer(hashlib.shake_256(b"t1").digest(2 * ps.n2), "<u2").astype(np.int64) % 1024
mu, c, hits, wins = bytes(64), m.sample_in_ball(ps, b"c"), 0, 0
for n in range(tries):
    z = np.zeros(ps.n1, np.int64)
    z[0] = n
    ctilde = commitment(ps, ahat, t1, mu, z, c)
    hits += bool((m.sample_in_ball(ps, ctilde) == c).all())
    wins += verify(ps, ahat, t1, mu, ctilde, z)
print(f"  {tries} tries, 512 challenges: {hits} give c, {wins} verify")
check("each try that gives c verifies, at the rate 1/512 to within three deviations", wins == hits and abs(wins - 100) < 3 * sqrt(100))

ball = log2(comb(256, 49)) + 49
search = 127 - ball
print(f"ML-DSA-65: 2^{ball:.2f} challenges, so 2^128 calls, two a try, win with chance 2^{search:.2f}")
check("the chance lies between 2^-99 and 2^-98", -99 < search < -98)

print("Rime with earned responses at any pass rate, rows 1 and 2: log2 of the bound for the released win")
power = (1 - 1 / (16384 * (1 - 1 / 64))) * (1 - 2**-14)
rows = ((0.747, 2.66), (0.739, 1.71))
bound = lambda y: max(3 + log2(2**-124 + 2**factor * (1 + 2**flip) * y**power) / 2 for factor, flip in rows)
for name, y, page in (("0", 0.0, -59), ("2^-97", 2.0**-97, -43), ("2^-10", 2.0**-10, 0)):
    print(f"  both advantages at {name}: {bound(y):.2f}")
    check(f"at most {page}, by less than a bit", page - 1 < bound(y) <= page)
check("the reading 2^-97 lies above the search", search <= -97)

print("Moulin: log2 of the terms of the keys, 1.07 Y^(511/512) + 2^-133 for each key")
term = lambda y, keys: keys + log2(1.07 * 2 ** (y * 511 / 512) + 2.0**-133)
ends = lambda keys: (-keys - log2(1.07)) * 512 / 511
near = lambda name, value, page, digits=1: check(f"{name}: {value:.2f}, printed {page}", abs(value - page) <= 0.51 / 10**digits)
near("calls from which the search passes 2^-128", ball + 1 - 128, 98.3)
near("one key at the search with 2^128 calls", term(search, 0), -98.1)
near("2^23 keys there", term(search, 23), -75.1)
near("classical calls at which one key reaches 1", ball + 1 + ends(0), 226, 0)
near("the same for 2^23 keys", ball + 1 + ends(23), 203, 0)
near("calls times layers at which one key reaches 1, at d n over the challenges", ball + ends(0), 225, 0)
near("the same for 2^23 keys", ball + ends(23), 202, 0)
near("one key at 2^128 calls in 2^32 layers", term(160 - ball, 0), -65, 0)
near("2^23 keys there", term(160 - ball, 23), -42, 0)
check("one key lies above the size 2^-70.2 on bytes, and 2^23 keys above 2^-45.2", term(160 - ball, 0) > -70.2 and term(160 - ball, 23) > -45.2)
check("the keys end the bounds before 2^255 and 2^232 classical calls, and before 2^170 calls in full depth",
      ball + 1 + ends(0) < 255 and ball + 1 + ends(23) < 232 and (ball + ends(0)) / 2 < 170)
check("control: at 2^128 calls the search lies above the terms at Y = 2^-128 and above the first row on bytes, so none is a total",
      search > max(term(-128, 0), term(-128, 23), -104.0, -101.3))
lean = Path(__file__).resolve().parents[3] / "lean"
at128 = ("2^-98.3", "2^-98.1 for one key", "2^-75.1")
pages = {f"{d}/{f}Statement.lean": figures for d in ("MoulinHelped", "MoulinMajority") for f, figures in (
    ("", ("n / 2^226", "d n / 2^225", "2^226 classical calls", "2^203 or 2^202")), ("Threshold/", ("from 2^98.3 calls",)),
    ("Adaptive/OnBytes/", at128), ("Adaptive/OnBytes/Quantum/", ("x at 2^-65", "at 2^-42", "2^225 and 2^202")))}
pages["MoulinHelped/LateNames/Statement.lean"] = at128 + ("from 2^98.3 calls",)
check(f"{len(pages)} files of claims name the search with these figures",
      all(x in (lean / page).read_text() for page, figures in pages.items() for x in figures + ("search among challenges",)))

print("Streams that repeat one block of 136 bytes, from a state that the permutation fixes")
room = lambda modulus: 2**32 // modulus * modulus
worst = 2**32 // 3 + 1
check("no modulus from 256 to 2^31 keeps fewer strings of four bytes than 2^32 / 3 + 1",
      all(room(2**32 // (k + 1) + 1) >= room(worst) for k in range(2, 2**16)))
rich = log2(4) + 34 * log2(1 - room(worst) / 2**32)
large = 60392640 * m.Q + 1
dense = log2(8) + 17 * log2(1 - (2**64 - 1) // large * large / 2**64)
print(f"  all 34 strings at one of 4 offsets miss for some modulus: 2^{rich:.1f}; all 17 at one of 8 miss modulo 60392640 q + 1: 2^{dense:.1f}")
check("about 2^-52 and 2^-263", -52 < rich < -51.5 and -264 < dense < -263)
print("failed: " + ", ".join(bad) if bad else "all checks hold")
sys.exit(bool(bad))
