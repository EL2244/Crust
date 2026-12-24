"""Cells of Table 2 in security/ladder.md for designs that ask the stock signer or pass a forgery on, for seeds and aggregates, and for the caption.

Run: python3 ladder-rows-stock.py
Each line is headed by the row's name. Residual terms are read at 2^128 classical hash queries and 2^64 attempts or
signatures, with all advantages at zero. Formulas and constants are those of the theorem that a comment names, and some
figures are read from the stored output of another script. All figures are base-2 logarithms, rounded to nearest.
Honest calls and tested tags are small beside 2^128 queries and are left out. ladder-rows.py has the cells of Helped Gyre.
"""
import re
import sys
from math import ceil, comb, log2
from pathlib import Path

CALC = Path(__file__).resolve().parents[1]
q, Q, S = 8380417, 2.0**128, 2.0**64
two = lambda x: 2.0**x
show = lambda row, *cells: print(row + " | " + "; ".join(f"{name} {x:.2f}" for name, x in cells))
stored = lambda path, pattern: [float(x) for x in re.search(pattern, (CALC / path).read_text(), re.S).groups()]
DELTA = two(-174.8)  # the failure rate of ML-KEM-1024

# proofs/ladder-lemmas.md, Lemmas 11, 12 and 10
calls = Q + 2002 * S + 4
seeds = S * S * two(-256) + 2 * (Q + S) * two(-256)
show("one stock signer", ("on drawn keys and nonces", log2(two(-395) + calls * calls * two(-512))), ("the standard's seeds", log2(seeds)))
published = lambda n: 2 * n - 384 + log2(1 + two(-n - 16))
show("caption", ("seeds", log2(seeds)), ("the step to the published SelfTargetMSIS", published(128)), ("at 2^180 queries", published(180)),
     ("challenges", log2(comb(256, 49)) + 49), ("the search among them, two calls a try", 127 - log2(comb(256, 49)) - 49))


def links(t, n, f):
    """proofs/gyre-links.md, Theorem 4, with the soundness rate of proofs/gyre.md, Theorem 3, at 2^20 rows as in gyre/links.py."""
    m = min(n, t + f)
    return log2((f + 1) * Q * (comb(m, f + 2) * 2**20 + 16**6) / float(q)**16 + n * (n - 1) * DELTA + Q * two(-256) + (2 * m * m + 3) * (Q * two(-256))**2)


lean = [stored("gyre/links.out", size + r":.*?typed party[^:]*: 2\^(-\d+)")[0] for size in ("17 of 25", "86 of 128")]
worst, mean = stored("methods/counted_factors.out", r"steps 2\^([\d.]+) at worst and 2\^([\d.]+) in the mean")
gyre = (("pairs among 25", log2(25 * 24)), ("twice these", log2(2 * 25 * 24)), ("links at 17 of 25", links(17, 25, 8)), ("at 86 of 128", links(86, 128, 42)),
        ("Lean, from gyre/links.out", lean[0]), ("at 86 of 128", lean[1]))
show("Majority Gyre, short masks", *gyre, ("steps at worst, from methods/counted_factors.out", worst), ("in the mean", mean))
show("Majority Gyre, band opening", *gyre, ("per key, at 2^-199 an attempt", log2(S * two(-199))))  # proofs/band-opening.md, Theorem 4
honest = lambda n: n - (n - 1) // 3  # N - f at N = 3f + 1
show("stateless signer", ("PRF at 4 parties", log2(1 + comb(honest(4) + 1, 2))), ("at 13", log2(1 + comb(honest(13) + 1, 2))), ("identity keys at 4", log2(honest(4))), ("at 13", log2(honest(13))),
     ("residual", log2(S * (two(-298) + two(-394)) + two(-256) + Q * two(-351) + (Q * two(-256))**2)))  # proofs/stateless-engine.md, Theorem Y1 (a)
show("stateless signer, four parties", ("PRF", log2(8)), ("residual", log2(S * (two(-298) + q**-9.0) + (S * 2**12 + 66 * Q) * two(-256) + (Q * two(-256))**2)))  # proofs/stateless-four.md, Theorem 1


def batches(count, degree=58):
    """proofs/nunatak.md, Theorems 1 and 2, on GF(2^256) with five levels: all but the guessed salt, Q 2^-256."""
    return S * (two(-299) + 2 * q**-9.0 + 48 * two(-256)) + count**2 * two(-256) + 7.5 * (Q * two(-256))**2 + count * 241 * two(-256) + (Q + 6 * count) * (degree + 1) * two(-256)


B = two(55)
signing = (("residual", log2(batches(B) + Q * two(-256))), ("with key generation, once", log2(batches(B) + Q * two(-240))), ("for each run", log2((32 + 8 * Q) * two(-256))))
show("Nunatak", ("MAC keys, 2 + 3 + 1 a batch", log2(6 * B)), ("with two fresh strings and a generator", log2(9 * B)), *signing)

fit = Q * 3329.0**-21
varve = lambda n: n * Q * Q * two(-383) + n * n * two(-256) + 4 * Q * two(-256) + Q * two(-306) + fit  # proofs/varve.md, Theorems 1 and 2, beside the terms for each ciphertext
show("Varve", ("per ciphertext", log2(Q * two(-256) + DELTA)), ("beside these, 25 parties", log2(varve(25))), ("128 parties", log2(varve(128))))
show("timelock on own keys", ("secrecy at 25 parties", log2(25 * DELTA + 77 * Q * two(-256) + fit + 3329.0**21 * two(-512))),
     ("collisions of 32 bytes", log2(Q * Q * two(-257))))  # proofs/own-key-timelock.md, Theorems 5 (3N Q 2^-256, and two more from one view to the protocol) and 1

extract = log2(Q * two(-142) + Q * Q * two(-257))  # proofs/aggregate.md, section 2
show("flat Moraine", ("residual", extract))
show("two-layer Moraine", ("own MLWE, over the keys", log2(2)), ("residual", extract))  # Theorem 3, two terms for each key

classical = [stored("gyre/links.out", size + r":.*?classical, 2\^128 queries: 2\^(-\d+)")[0] for size in ("17 of 25", "86 of 128")]
met = [ceil(links(*x) + 1e-9) for x in ((17, 25, 8), (86, 128, 42))] == classical and round(log2(batches(B, 58))) == -122
control = ceil(links(86, 128, 41) + 1e-9) != classical[1] and round(log2(batches(B, 260))) != -122
print("ok  " if met else "FAIL", "the formulas return the figures of gyre/links.out, and the 2^-122 of proofs/nunatak.md, section 2")
print("ok  " if control else "FAIL", "control: another count of corrupt members, or the sum of the degrees in place of the largest, does not return them")
sys.exit(0 if met and control else 1)
