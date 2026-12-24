#!/usr/bin/env python3
"""A second count of the bytes that a signer of Nunatak on oblivious transfer sends for one signature, as a mean over the signers.

Run: python3 ot_bytes_recount.py   (standard library, a few seconds)

It counts the steps of proofs/nunatak-ot.md, section 2, by formulas, and searches the precisions B and B', the field and the length of the code.
It imports nothing from ot_bytes.py or ot_rounds.py. It is not independent of the reading of the
steps. ot_bytes.py picks its codes by a search of the same form, takes the precisions of the proof, which this search returns, and adds the same 1.2 MB
for a silent set-up (Yang et al., 2020, eprint 2020/924, Table 4, print 1.13 MB for keys of 128 bits; twice as much moves no row by 0.3%).
This is the coarser count. It takes the hint test at a fixed rate and round figures for a release and for the set-up of a session.
Rounds are the layers of the two adders, with levels skewed by one place, and an allowance of 16 for all other steps of a batch.
"""
import os
import re
from functools import lru_cache
from math import ceil, exp, log2

Q, BETA, N1, N2 = 8380417, 196, 1280, 1536
OT = 256 / 8                      # bits for one transfer of the extension: keys of 256 bits, digits of 8 bits
RHO, HINT, HASH = 128, 0.995, 384
PACK = {15: 6, 17: 7}             # bits that the embedding puts in GF(2^m)
BASE, REST = 3.9e6 / 2, 130e3     # bytes for each partner and session: half of what a pair sends for base transfers; trees, the MACs on the share and step 7
SIZES = (2, 3, 5, 7, 17)
check = lambda text, good: print("%s: %s" % (text, "pass" if good else "FAIL"))


def passes(T, B, B2, stock=False):
    """The chances to pass the test on the nonce and the test on w, before hints."""
    strip, strip2 = (ceil((T - 1) * (Q / 2**b + 4)) + 2 for b in (B, B2))
    if stock:      # the low part must stay under gamma2 - beta for all masks
        strip2 = max(strip2, 2 * (16 * T * (9 if T <= 5 else 4) + 8 * T + 16))
    return exp(-N1 * (16 * BETA + strip) / Q), exp(-N2 * (32 * BETA + strip2) / Q)


def terms(g, low, top, root=True):
    """Ordered cross terms of the tree of adders over g signers, on low bits of a cell and top bits of output."""
    if g == 1:
        return 0
    left, right = g // 2, g - g // 2
    full = low - 1 if root else low + top - 2      # ANDs among all g signers
    half = top if root else 1                      # products of a value from the left and one from the right
    return full * g * (g - 1) + half * left * right + terms(left, low, top, False) + terms(right, low, top, False)


def wired(group, low, top, root=True):
    """The same count gate by gate. A wire is the set of signers whose rows mask it. Gives the wires of the sum and the ordered pairs that multiply."""
    if len(group) == 1:
        return [group] * (low + top), 0
    order = sorted(group)
    (x, a), (y, b) = (wired(set(part), low, top, False) for part in (order[:len(order) // 2], order[len(order) // 2:]))
    carry, out, pairs = set(), [], a + b
    for i in range(low + top):
        out.append(x[i] | y[i] | carry)
        if i < low + top - 1:
            known = set() if root and i >= low else carry      # an output bit that has opened turns the carry into a sum of x and y
            pairs += sum(j != k for j in x[i] | known for k in y[i] | known)
            carry = group
    return out, pairs


depth = lambda g: 0 if g == 1 else 1 + depth(g - g // 2)
places = lambda g: 0 if g == 1 else g + places(g // 2) + places(g - g // 2)      # adders that a signer joins, summed over the signers
merkle = lambda n, t: t * max(1, log2(n / t) + 1) * HASH


@lru_cache(None)
def code(M, size):
    """The most secret points K at M positions, with the opened columns P' and the distance D."""
    best = None
    for opened in range(150, 6000, 5):
        D = ceil(M * (1 - 2 ** (-RHO / opened)))
        K = (M - D + 2) // 2 - opened - RHO
        if K >= opened + RHO - 1 and M + K <= size and 2 * D <= M - K - opened - RHO and (best is None or K > best[0]):
            best = K, opened, D
    return best


def price(T, B, B2, m, M, carry, sigs, stock=False, silent=False, batches=1):
    """One batch for sigs signatures in the mean, over GF(2^m). carry: nonces that did not open go to the next batch."""
    c = code(M, 2**m)
    if c is None or silent and m != 15:
        return None
    K, opened, _ = c
    P, pack, d = opened + RHO, PACK[m], places(T) / T
    reps = ceil((RHO + log2(M)) / m)
    p_y, p_w = passes(T, B, B2, stock)
    p_w *= HINT
    c_y, c_w = N1 / p_y if carry else N1 / (p_w * p_y), N2 / (p_w * p_y)      # coefficients for one signature
    g_y, g_w = ceil(sigs * c_y / (pack * K)), ceil(sigs * c_w / (pack * K))      # groups of slots
    each, number = (1.5 + 3, 27) if silent else (OT + m, m)                     # bits for a transfer with its correction, and transfers for a position
    cross = (g_y * terms(T, B, 3) + g_w * terms(T, B2, 4)) / T * M * number * each
    ands, inputs = d * (g_y * (B + 2) + g_w * (B2 + 3)), pack * (g_y * (B + 3) + g_w * (B2 + 4))
    local = ands * M * m                                                                                            # layers
    local += (ands * (m + 2) + inputs + RHO + (4 + 3 * d) * reps) * opened * m + opened * HASH + merkle(M, opened)  # opened columns
    local += RHO * (K + P) * m + reps * (K + P + M + d * M) * m + g_w * pack * K * (B2 + 4)                         # parities, tests, masked inputs
    t_y = B + 3 + 24 - B + 3 + 8                              # tied bits of a slot: the index, the low part, the dither and a quotient of a sum under 2^11
    t_w = B2 + 4 + 24 - B2 + 4 + 7 + 9 + 16 * stock           # and zeta, the top of I' and the wrap; the stock form adds bits of the masks and the carried Y
    row = 7992 if carry else 3896
    rows = ceil(K * (pack * (g_y * t_y + g_w * t_w) + RHO) / row) + ceil(K * RHO * ceil(log2(inputs / 2 + 1)) / row) + 24
    tie = rows * 200 * 23 + 2 * merkle(8 * (row + 200), 200) + 35 * (row + 200) * 23
    macs = (T - 1) * sigs * 23 * (c_y * (5 + 17) / 5 * (1 + stock) + 2 * c_w * (6 + 17) / 6 + 9 * 45)      # blocks of xi, of xi' and of zeta, and nine tags
    online = sigs * (N1 / p_y * 23 + c_w * 27 + N1 * 12 + (c_y * 3 + c_w * 4) * M / K * m / pack)
    fixed = (T - 1) * 8 * (BASE + 1.2e6 * silent + REST) / batches
    whole = cross + local + tie + macs + online + fixed
    return dict(T=T, B=B, B2=B2, m=m, M=M, K=K, product=M * number * each / (pack * K), MB=whole / 8e6 / sigs, cross=cross / 8e6 / sigs, fixed=fixed / 8e6,
                batch=whole / 8e6, transfers=cross / each / sigs, attempts=1 / (p_w * p_y), rounds=B + 2 + B2 + 3 + 2 * (depth(T) - 1) + 16)


LENGTHS = [(15, M) for M in range(3000, 26000, 500)] + [(17, M) for M in range(6000, 96000, 1000)]


def later(T, **form):
    """The cheapest batch of 32 signatures on carried nonces, in a session of eight batches."""
    lo = 12 + int(log2(T - 1))
    found = (price(T, B, B2, m, M, True, 32, batches=8, **form) for m, M in LENGTHS for B in range(lo + 2, lo + 7) for B2 in range(lo, lo + 6))
    return min((r for r in found if r), key=lambda r: r["MB"])


def first(T):
    """Small batches of n attempts over GF(2^15), repeated in one session until one signs: MB in the mean, n, M, B, B'."""
    lo, found = 12 + int(log2(T - 1)), []
    for n in (4, 5, 6, 8, 10, 12):
        for M in range(3000, 14000, 500):
            for B in range(lo + 2, lo + 7):
                for B2 in range(lo, lo + 6):
                    p = HINT * passes(T, B, B2)[0] * passes(T, B, B2)[1]
                    if x := price(T, B, B2, 15, M, False, n * p):
                        found.append((x["fixed"] + (x["batch"] - x["fixed"]) / (1 - (1 - p) ** n), n, M, B, B2))
    return min(found)


FORMS = {"H programmed": {}, "H left alone": {"stock": True}, "silent": {"silent": True}}
means = lambda: {**{name: [later(T, **form)["MB"] for T in SIZES] for name, form in FORMS.items()}, "first": [first(T)[0] for T in SIZES]}

if __name__ == "__main__":
    gates = tuple(wired(set(range(T)), 16, 3)[1] for T in SIZES)
    check("cross terms at B = 16 with three top bits: %d, %d, %d, %d and %d, as counted gate by gate" % gates, tuple(terms(T, 16, 3) for T in SIZES) == gates)
    print("control, top bits that do not open at the root: %s" % ("FAIL" if any(terms(T, 16, 3, False) == x for T, x in zip(SIZES, gates)) else "differs"))
    check("the example of the proof: K, P' and D at M = 25,000 are %d, %d and %d" % code(25000, 2**17), code(25000, 2**17) == (10311, 980, 2164))
    rows = {name: [later(T, **form) for T in SIZES] for name, form in FORMS.items()}
    proof = {"H programmed": [(15, 14), (16, 15), (18, 16), (20, 17), (20, 19)], "H left alone": [(17, 14), (17, 14), (18, 15), (19, 16), (20, 16)]}
    check("the search returns the precisions of the proof in both forms", all([(r["B"], r["B2"]) for r in rows[name]] == x for name, x in proof.items()))
    for name, got in rows.items():
        print(name)
        for r in got:
            print("   T = %(T)d: %(MB).1f MB, of it %(cross).1f for products; B = %(B)d, B' = %(B2)d, GF(2^%(m)d), M = %(M)d, K = %(K)d; %(product).0f bits a product;"
                  " %(attempts).1f attempts; %(transfers).3g transfers received; %(rounds)d rounds a batch" % r)
    print("first signature")
    for T in SIZES:
        print("   T = %d: %.0f MB; %d attempts a batch, M = %d, B = %d, B' = %d" % (T, *first(T)))
    text = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "ot_rounds.out")).read()
    there = [float(x) for x in re.findall(r"an attempt with (0\.\d+)", text)]
    near = lambda a, b: len(a) == len(b) and all(abs(1 / r["attempts"] / x - 1) < 0.01 for r, x in zip(a, b))
    check("pass rates of an attempt meet those of ot_rounds.out within 1%", near(rows["H left alone"] + rows["H programmed"], there))
    print("control, the rates of the other form: %s" % ("FAIL" if near(rows["H programmed"] + rows["H left alone"], there) else "differs"))
    print("work at 0.51 microseconds a transfer, at T = 2 and 17: %.2f and %.1f s with H programmed, %.2f and %.1f s with H left alone"
          % tuple(0.51e-6 * rows[name][i]["transfers"] for name in ("H programmed", "H left alone") for i in (0, 4)))
