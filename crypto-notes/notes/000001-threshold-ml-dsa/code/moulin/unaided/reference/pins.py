#!/usr/bin/env python3
"""The values that unit tests of moulin-core, moulin-unaided and moulin-block hold as literals, formed again.

Run: python3 pins.py FILE   for a file of the table at the end. Each printed line lists words that stand in a row in FILE,
and tools/reference.py looks for them there. It needs what check.py needs.
Slots, weights, draws, cells, picks and layouts come from the modules of the second program in moulin/, and
tables and streams from core/vectors/make.py. Both are independent of the crates as their heads say. Products in extension
fields, symbols, the mixer and the shares and widths of dithers are written here from the specifications, with the tests in view.
The rates and the hash of a block's pairs come from calc/moulin, which shares no code with the crates. The inputs are those
of the tests, written here again.
"""
import hashlib
import re
import sys
from dataclasses import replace
from decimal import Decimal
from math import isqrt
from pathlib import Path

import numpy as np

from moulin import params, signing
from moulin.field import NTT_P, P, lagrange, q

CODE = Path(__file__).resolve().parents[3]
sys.path += [str(CODE / "moulin/core/vectors"), str(CODE / "calc/moulin")]
TABLES = (("13.2", 155), ("4.2", 48))


def product(a, b, c, m):
    """The product modulo Z^n - c and m."""
    n, out = len(a), [0] * len(a)
    for i in range(n):
        for j in range(n):
            out[(i + j) % n] += a[i] * b[j] * (c if i + j >= n else 1)
    return [x % m for x in out]


def field():
    near = lambda v: [f"P - {P - x}" if x > P - 9 else x for x in v]
    for a, b in (([1, 2, 3, 4], [5, 6, 7, 8]), ([0, 1, 0, 0], [0, 0, 0, 1]), ([P - 1, 0, 1, 2], [2, P - 2, 5, 3])):
        print("f4", *near(a), "f4", *near(b), "f4", *near(product(a, b, 7, P)))
    print("f4 P - 1 4 f4 P - 1 4 f4", *product([P - 1] * 4, [P - 1] * 4, 7, P))
    print("product f8", *product(range(1, 9), range(9, 17), 5, q))
    print("f8 Q - 1 8 f8 Q - 1 8 f8", *product([q - 1] * 8, [q - 1] * 8, 5, q))


def tables():
    import make
    return [make.table(2 * Decimal(s) ** 2, top) for s, top in TABLES]


def table_file():
    for name, c in zip(("WIDE", "SMALL"), tables()):
        print(name, "u128", len(c), *c)


def share(m, a, f):
    """The dither of a rounding party (section 7.2 of moulin-majority.md)."""
    sq = -(-sum(w * w for w in signing.chain_weights(m, a)) // (f + 1))
    n = max(n for n in range(1, 21) if sum(w * w for w in signing.chain_weights(n)) <= sq)
    rest = sq - sum(w * w for w in signing.chain_weights(n))
    step = 2 ** ((rest.bit_length() + 1) // 2 - 10)
    return n, -(-(isqrt(rest - 1) + 1) // step) * step


def gauss():
    import make
    wide, small = tables()
    assert wide == signing.TAIL
    for c, name in ((wide, "WIDE"), (small, "bytes")):
        print(name, "starts_with", hashlib.sha3_256(b"".join(x.to_bytes(16, "little") for x in c)).hexdigest()[:16])
    third = (2**128 - 1) // 3
    print("fixed", *(signing.Gauss(x.to_bytes(16, "little")) for x in (third, 2 * third, 1)))
    inputs = [b"\x55" * 16, b"\xaa" * 16, b"\1" + bytes(15), bytes(16), b"\xff" * 16, bytes(15) + b"\x7f"]
    print("inputs", *map(signing.Gauss, inputs))
    stream = make.g(b"moulin-core/draw", [bytes(64), b"x", bytes(2)])
    print(make.first_below(stream, 6, 44, P), make.first_below(stream, 3, 23, q))
    masses = [a - b for a, b in zip(wide, wide[1:] + [0])]
    print("WIDE BigInt from", sum(k * k * m for k, m in enumerate(masses, 1)) * 10**6 // 2**127)
    chain = signing.chain_weights(20)
    print(*chain[:5], chain[13])
    print(*chain[:6], chain[19])
    width = Decimal("13.2") * Decimal(sum(w * w for w in chain[:13])).sqrt()
    print("WIDE_MASK 0", round(width.ln() / Decimal(2).ln(), 3))
    for name, (m, a) in zip(("WIDE_MASK", "WHOLE_DITHER 0", "WHOLE_DITHER 1"), ((13, None), *params.SMALL.dither)):
        w = signing.chain_weights(m, a)
        print(name, len(w), a or 0, hashlib.sha3_256(",".join(map(str, w)).encode()).hexdigest()[:8], 155 * sum(w))
    for f in (1, 8, 63):
        print(f, *(x for dither in params.SMALL.dither for x in share(*dither, f)))


def streams():
    import make
    print("first", *(make.g(b"moulin-core/seed", [b"\1" * 64, b"\2" * 64, n.to_bytes(8, "little")])[:4].hex() for n in (0, 258)))


def shamir():
    for x in (7, 0, 5):
        print("weights", x, *lagrange([i - x for i in (2, 5, 11)], P))
    print("apart", *(sum(((3 * g + r) ** 2 + 7) * j**r for r in range(3)) % P for j in (2, 3, 128) for g in range(4)))


def statistic():
    def runs(ps, v):
        cells = np.flatnonzero(signing.Admitted(ps, v))
        return " ".join(f"range {x[0]} {x[-1]}" for x in np.split(cells, np.flatnonzero(np.diff(cells) > 1) + 1))
    ps, other = params.LOP_SMALL, replace(params.LOP_SMALL, W_lo=1_516_013_002_905, W_hi=10_380_283_139_127)
    print("cells 0", runs(ps, 0))
    print("MODULUS - 1", runs(ps, P - 1))
    print("wrapped", runs(ps, ps.W_lo + 5 * 2**37 + 7))
    print("whole WIDE_SMALL", (ps.W_hi - ps.W_lo) >> 37)
    print("whole other", (other.W_hi - other.W_lo) >> 37)


def hadamard():
    k = np.arange(11264)
    odd = np.array([bin(i).count("1") % 2 for i in range(256)])
    row = lambda g: signing.H44[g // 256, k // 256] * (1 - 2 * odd[g % 256 & k % 256])
    print("v 11263", *(int(row(g) @ (k * k + 1)) for g in (0, 1, 256, 11263)))


def slots():
    a = np.arange(256) ** 2 + 1
    print("value", *NTT_P(a)[[0, 1, 128, 255]])
    print("c 0 value", NTT_P(np.concatenate([a[:1], -a[:0:-1]]))[0])
    print("x 255 value", *NTT_P(np.eye(256, dtype=np.int64)[1])[[0, 255]])


def pick():
    A, w = signing.Matrix(bytes(32)), np.arange(1536) * 2_654_435_761 % 2**14
    print(A.coef[0, 0, 0], A.coef[0, 1, 0], A.coef[5, 4, 255])
    scores = signing.scores(A, w)
    top = np.argsort(scores, kind="stable")[:16]
    print("top", *top)
    print(scores[top[0]], scores[top[-1]])
    k, _, ct, c = signing.Pick(bytes(64), w, A)
    print(k, ct[:4].hex())
    print("first", *(f"{c[i]} {i}" for i in np.flatnonzero(c)[:4]))
    print("i64", (signing.autocorr(c)[1:] ** 2).sum())
    t0, t1 = A.shifts
    balls = (signing.fips.SampleInBall(signing.fips.H(bytes(64) + signing.fips.w1Encode((w + t0[k % 512] + t1[k // 512] + 512) % 2**14 // 1024), 48)) for k in top)
    print("passed", sum((signing.autocorr(c)[1:] ** 2).sum() <= params.CAPC for c in balls))


def layouts():
    from moulin.layout import N, build
    short = lambda values: hashlib.sha3_256(np.array(values, dtype="<u8").tobytes()).hexdigest()[:16]
    blinds = []
    for B in (build("key", lopsided=True), build("reshare"), *(build("batch", n) for n in range(4, 33, 4))):
        opened = np.flatnonzero(np.concatenate(B.opened))
        free = np.concatenate([at @ [N, 1] for at in B.run_at.values()] + [np.zeros(0, dtype=np.int64)])
        print(B.nc, len(B.pairs), len(opened), len(free), short(B.pairs), short(opened), short(free))
        empty = np.flatnonzero(np.concatenate([B.grid[j] for j in range(B.nc)]) == 0)
        blinds += divmod(int(np.setdiff1d(empty, free)[0]), N) * (B.kind != "key")
    print("BLINDS usize usize 9", *blinds)


def printed(script, pattern):
    return re.search(pattern, (CODE / "calc/moulin" / script).read_text(), re.M).groups()


def narrow_widths():
    from _moulin import VAR
    for name, ps in (("FIPS_SMALL", params.NARROW_SMALL), ("FIPS_LARGE", params.NARROW_LARGE)):
        squares = [Decimal("174.24") * sum(w * w for w in signing.chain_weights(*dither)) / P**2 for dither in ps.dither]
        print(name, *(round(x.sqrt()) for e, g in zip(squares, ps.g) for x in (e, e - Decimal(VAR) / (640 * g * g))))


def block_rates():
    from _moulin import ATTEMPTS  # rates.py tests each entry by simulation
    for t in (2, 17):
        print(t, "BLOCKS", ATTEMPTS["small", t])


def block_pairs():
    print(*printed("block.out", r"SHA3-256 of the pairs, as two bytes for each number: (\w+)"))


FILES = {"core/src/field/tests.rs": field, "core/src/gauss/tables.rs": table_file, "core/src/gauss/tests.rs": gauss,
         "core/src/hash/tests.rs": streams, "core/src/shamir/tests.rs": shamir, "core/src/statistic/tests.rs": statistic,
         "core/src/hadamard/tests.rs": hadamard, "core/src/ntt/tests.rs": slots, "core/src/pick/tests.rs": pick,
         "core/src/params/tests.rs": narrow_widths,
         "unaided/src/placement/tests.rs": layouts,
         "block/tests/sign.rs": block_rates, "block/vectors/block.txt": block_pairs}
next(run for name, run in FILES.items() if sys.argv[1].endswith(name))()
