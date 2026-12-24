"""Terms of the theorem in proofs/nunatak-ot-engine.md, and the test of a sound layout.

    python3 code/calc/variants/transfer_engine_terms.py
"""
from fractions import Fraction as Fr
from math import log2

Q = 8380417


def lg(x): return log2(x.numerator) - log2(x.denominator)


def sound(s, e, M, K, P1, D):
    P = P1 + 128
    return {"points": M + K <= 2**s, "K": K >= P - 1, "D product": D <= M - 2 * (K + P) + 2, "D rows": 2 * D <= M - K - P,
            "coin": Fr(M - D, M) ** P1 <= Fr(1, 2**128), "field": Fr(M, 2 ** (s * e)) <= Fr(1, 2**135)}


def batch(T, field, k0=2**13, m=45):
    """field bounds M/|E|. The five events of part (a)."""
    n0 = 8 * k0
    return {"flags": Fr(1, 2**128) + T * field * Fr(129, 128), "tested": Fr(1, 2**129) + field,
            "matrices": Fr(5, 8) ** 200 + T * Fr(3 * n0 + 4, Q**7), "copies": Fr(1, 2**128), "tags": Fr(2 * T * T * m, 4 * Q**7)}


ok = True


def check(text, good):
    global ok
    ok &= bool(good)
    print(("pass  " if good else "FAIL  ") + text)


rows = {"example": (17, 9, 25000, 10311, 980, 2164), "crate": (17, 9, 24576, 7845, 219, 8192), "crate over GF(2^15), degree 10": (15, 10, 24576, 7845, 219, 8192)}
for name, r in rows.items():
    check("%s is sound; M/|E| = 2^%.1f" % (name, lg(Fr(r[2], 2 ** (r[0] * r[1])))), all(sound(*r).values()))
for name, r, why in (("crate with D = 8,194", (17, 9, 24576, 7845, 219, 8194), "D rows"), ("GF(2^15) at degree 9", (15, 9, 24576, 7845, 219, 8192), "field"),
                     ("example over GF(2^15)", (15, 10, 25000, 10311, 980, 2164), "points"), ("example with 978 columns", (17, 9, 25000, 10311, 978, 2164), "coin")):
    check("control: %s is refused by '%s'" % (name, why), not sound(*r)[why])
check("control: the proof modulo q at 8,192 columns gives 2^%.2f, under the printed 2^-135.5" % lg(Fr(5, 8) ** 200 + Fr(3 * 8192 + 4, Q**7)), lg(Fr(5, 8) ** 200 + Fr(3 * 8192 + 4, Q**7)) < -135.5)
check("control: GF(2^15) at degree 9 gives the printed 2^-120.4", round(lg(Fr(24576, 2**135)), 1) == -120.4)
for T in (2, 3, 17, 33, 40):
    worst, ex = batch(T, Fr(1, 2**135)), batch(T, Fr(25000, 2**153))
    print("T = %2d: any sound layout 2^%.2f, the example 2^%.2f; " % (T, lg(sum(worst.values())), lg(sum(ex.values()))) + ", ".join("%s 2^%.1f" % (k, lg(v)) for k, v in worst.items()))
check("the sum is under 2^-126.4 at T = 40", lg(sum(batch(40, Fr(1, 2**135)).values())) < -126.4)
check("salts, sums of coins and late preimages stay under 2^-255 for each call", Fr(1, 2**256) + Fr(40, 2**384) < Fr(1, 2**255))
k0 = 2**13
check("two sets of 5/8 of the columns share %d, and %d fix a product" % (2 * k0, 2 * k0 - 1), 8 * k0 - 2 * 3 * k0 >= 2 * k0 - 1)
check("the group modulo q has nine cosets of the subgroup of order 2^13", (Q - 1) % k0 == 0 and (Q - 1) // k0 >= 9)
maj = all(((x ^ o ^ 1) & (y ^ o ^ 1)) ^ o ^ 1 == (x + y + (x ^ y ^ o)) >> 1 for x in (0, 1) for y in (0, 1) for o in (0, 1))
check("a carry above an output follows from the two bits and the output by one gate", maj)
print("all pass" if ok else "FAILED")
