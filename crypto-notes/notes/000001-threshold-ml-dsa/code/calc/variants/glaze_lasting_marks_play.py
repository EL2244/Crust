#!/usr/bin/env python3
"""From lost marks to the engine key, at the constants of the late form at degree 256 (proofs/glaze-lasting-marks.md, section 4).

Run: python3 glaze_lasting_marks_play.py   (from code/calc/variants; about two minutes on four cores)
Party 0 is honest, and the coordinator and 16 further signers of a key for 17 are corrupt. All tests are on. The steps are those of engine_carries_lasting_full.py,
whose constants are set to degree 256 here. Digits have 3 bits in place of 11, the store is dealt and the hashes are ideal.
1. Party 1 moves one difference of its cover and guesses the digit of this column. The list of marks is set back after each failure, or it is kept.
2. With nine digits party 1 opens a false sum, so a long shift passes K4 with no mark. The shift is the cofactor of a factor X^4 - eta of X^256 + 1.
   A session of 64 samples serves two of the 64 factors, and two sessions are played.
"""
from math import prod
from multiprocessing import Pool

import numpy as np

import engine_carries_lasting_full as big
from _inputs_kit import Net
from _lasting_full import DIGIT, Disk, Form, obj

F = big.F = Form("late 256")
Q, T, SESSIONS = F.Q, big.T, 2
big.DEG, big.RANK, big.CUT, big.R, big.ring, big.PSI = F.deg, F.rank, F.t, 4, F.ring, pow(big.PSI, 4, Q)
big.DISK = DISK = Disk(F, Net(1), T, T)
big.SUM = sum(F.weight(list(range(T)), j) * F.ring.back(DISK.share(j)[0], Q) for j in range(1, T)) % Q
big.JOINT, big.OTHERS = F.ring.to(big.SUM), big.SUM[:F.rank].reshape(-1)
DISK.share(0)
FIRST = 2 * F.k - 2
BUMP = obj(prod(c - a for a in range(FIRST)) for c in range(F.nc))  # degree 22, zero on the first 22 columns
TOTAL = sum(prod(p - F.k - 1 - a for a in range(FIRST)) for p in range(1, F.k + 1))  # its sum over the twelve points


class Liar(big.Signer):
    bet = digits = shift = None

    def open(s, h, *a):
        R, t = super().open(h, *a)
        if s.i == 1 and Liar.bet:
            t[Liar.bet[0]] = (t[Liar.bet[0]] - Liar.bet[1]) % Q
        if s.i == 1 and Liar.digits is not None:
            e = BUMP * (-s.g.dot(Liar.shift) * pow(TOTAL, -1, Q) % Q) % Q
            R, t = (R + e) % Q, (t + e * Liar.digits) % Q
        return R, t


big.Signer, plain_run = Liar, big.Session.run


def run(x, shift, *a, **k):
    Liar.shift = shift
    return plain_run(x, shift, *a, **k)


big.Session.run = run


def bet(column, guess, seed):
    """One session of one sample. It gives the verdict and whether party 0 marked party 1."""
    x = big.Session(DISK, 1, False, seed)
    one, (diff, more, _) = x.p[1], x.up[1]["hand"][0]
    more = more.copy()
    more[0][column - FIRST] = (more[0][column - FIRST] + 1) % Q
    x.up[1]["hand"][0], Liar.bet = (diff, more, one.tag(1, 0, 1, one.sid, diff, more)), (column, guess)
    sent = x.run(obj([0] * F.deg), "true")
    Liar.bet = None
    return sent is not None, 1 in x.p[0].marks


def search(column):
    for guess in range(1 << DIGIT):
        if bet(column, guess, 1000 + 16 * column + guess)[0]:
            return guess


def shifted(job):
    number, digits = job
    Liar.digits = None if digits is None else obj(digits)
    return big.long_shift(number, False, ())


def main():
    bad = []

    def check(text, ok):
        print("%-4s %s" % ("ok" if ok else "FAIL", text), flush=True)
        bad.extend([text] * (not ok))
    check("the sum of the polynomial over the points is not zero modulo Q", 0 < TOTAL < Q)
    true = [int(v) for v in DISK.digits(1, 0)]
    with Pool(4) as pool:
        found = pool.map(search, range(FIRST, F.nc))
        check("lost marks: %d failed bets give the nine digits of the last columns" % sum(found), found == true[FIRST:])
        check("control, marks kept: the first false guess marks the prover", bet(FIRST, (true[FIRST] + 1) % 8, 5) == (False, True))
        known, wrong = [0] * FIRST + found, [0] * FIRST + found[:-1] + [(found[-1] + 1) % 8]
        out = pool.map(shifted, [(0, None), (0, wrong)] + [(n, known) for n in range(SESSIONS)], 1)
    check("control, no digits: the long shift ends at %s" % out[0], out[0] == "K4, with no mark")
    check("control, eight digits and one false guess: it ends at %s" % out[1], out[1] == "column test, with a mark")
    want = {e + 2 * big.M * k: list(v) for e in range(1, 4 * SESSIONS, 2) for k, v in enumerate(big.fold((DISK.sk - big.OTHERS) % Q, e).T)}
    got = {k: v for g in out[2:] if isinstance(g, dict) for k, v in g.items()}
    check("nine digits: %d sessions of 64 samples pass all tests with no mark, and each gives 256 exact equations, which fix the key at 8 of 256 roots" % SESSIONS, got == want)
    print("all checks pass" if not bad else "FAIL")


if __name__ == "__main__":
    main()
