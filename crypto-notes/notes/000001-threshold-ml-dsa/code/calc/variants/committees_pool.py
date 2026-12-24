"""The pool of proofs/glaze-committees.md: the circuit that makes the secret number E among three parties.

Run: python3 committees_pool.py
It builds the alias table, bounds the masses of E in exact arithmetic, runs the circuit on replicated bits for many attempts,
tests each sent bit against its relation from the views of the two other parties alone, and counts bytes.
"""
from fractions import Fraction
from itertools import combinations
from math import ceil

import numpy as np
from mpmath import mp, mpf
from scipy.stats import chisquare

mp.prec, BITS, CHAIN, RUNS = 300, 80, 13, 1 << 18
ideal = [mpf(2) ** (-mpf(i) / 32) * (1 - mpf(2) ** (-mpf(1) / 32)) * 2 for i in range(32)]


def alias(bits):
    """Thresholds of 'bits' bits and aliases, from masses rounded to integers that sum to 32 * 2^bits."""
    one = 1 << bits
    n = [int(p * 32 * one) for p in ideal]
    n[0] += 32 * one - sum(n)
    thr, other, small, large = [0] * 32, list(range(32)), [i for i in range(32) if n[i] < one], [i for i in range(32) if n[i] >= one]
    while small:
        s, g = small.pop(), large.pop()
        thr[s], other[s], n[g] = n[s], g, n[g] - (one - n[s])
        (small if n[g] < one else large).append(g)
    return thr, other


def excess(bits):
    thr, other = alias(bits)
    mass = [Fraction(thr[i] + sum((1 << bits) - thr[j] for j in range(32) if other[j] == i), 32 << bits) for i in range(32)]
    return float(mp.log(max(mpf(m.numerator) / m.denominator / p - 1 for m, p in zip(mass, ideal)), 2))


class Engine:
    """A bit is three pieces (ab, bc, ca), one word of RUNS bits each. Party i holds piece i and piece i - 1."""

    def __init__(e, seed, lie=None):
        e.rng, e.sent, e.slots, e.bad, e.lie = np.random.default_rng(seed), 0, 0, 0, lie

    def fresh(e): return e.rng.integers(0, 2, (3, RUNS), dtype=np.uint8)
    def one(e): return np.stack([np.ones(RUNS, np.uint8), np.zeros(RUNS, np.uint8), np.zeros(RUNS, np.uint8)])

    def dot(e, xs, ys):
        """A sum of products: party i sends one bit to party i + 1, and the two keep it as piece i."""
        eta, z = e.fresh(), np.zeros((3, RUNS), np.uint8)
        for i in range(3):
            z[i] = eta[i] ^ eta[i - 1]
            for x, y in zip(xs, ys):
                z[i] ^= x[i] & y[i] ^ x[i] & y[i - 1] ^ x[i - 1] & y[i]
        if e.sent == e.lie:
            z[0] ^= 1
        for i in range(3):   # the first verifier holds piece i - 1, and the second holds piece i and the sent bit
            first, second, cross = eta[i - 1].copy(), eta[i] ^ z[i], 0
            for x, y in zip(xs, ys):
                second = second ^ x[i] & y[i]
                cross = cross ^ x[i - 1] & y[i] ^ y[i - 1] & x[i]
            e.bad += int((first ^ second ^ cross).any())
        e.sent, e.slots = e.sent + 1, e.slots + 2 * len(xs)
        return z

    def add(e, x, y):
        out, carry = [x[0] ^ y[0]], e.dot([x[0]], [y[0]])
        for j in range(1, 9):
            out.append(x[j] ^ y[j] ^ carry)
            if j < 8:
                carry = e.dot([x[j] ^ carry], [y[j] ^ carry]) ^ carry
        return out

    def run(e):
        thr, other = alias(BITS)
        idx, mono = [e.fresh() for _ in range(5)], {(): e.one()}
        for size in range(1, 6):
            for s in combinations(range(5), size):
                mono[s] = idx[s[0]] if size == 1 else e.dot([mono[s[:size // 2]]], [mono[s[size // 2:]]])

        def table(values):   # the algebraic normal form of a bit that the index selects
            a = list(values)
            for b in range(5):
                a = [a[i] ^ (a[i ^ 1 << b] if i >> b & 1 else 0) for i in range(32)]
            return np.bitwise_xor.reduce([mono[tuple(b for b in range(5) if i >> b & 1)] for i in range(32) if a[i]] + [0 * e.one()])
        values, zero = [], []
        for m in range(BITS // 8):
            prefix = [e.one(), e.fresh()]
            for _ in range(7):
                prefix.append(e.dot([prefix[-1]], [e.fresh()]))
            t = [table(x >> (BITS - 1 - 8 * m - j) & 1 for x in thr) for j in range(8)]
            values.append(e.dot([prefix[j] ^ prefix[j + 1] for j in range(8)], t))
            zero.append(prefix[-1])
        before = [e.one(), zero[0]]
        for m in range(1, BITS // 8 - 1):
            before.append(e.dot([before[-1]], [zero[m]]))
        keep = values[0] ^ e.dot(before[1:], values[1:])
        al = [table(x >> b & 1 for x in other) for b in range(5)]
        low = [al[b] ^ e.dot([keep], [idx[b] ^ al[b]]) for b in range(5)]
        e.chain_at, run = e.sent, [e.one(), e.fresh()]
        for _ in range(CHAIN - 1):
            run.append(e.dot([run[-1]], [e.fresh()]))
        hot = [run[j] ^ run[j + 1] for j in range(CHAIN)] + [run[CHAIN]]
        high = [np.bitwise_xor.reduce([hot[j] for j in range(CHAIN + 1) if j >> b & 1]) for b in range(4)]
        bits = [e.fresh() for _ in range(9)]            # piece g of bit j is bit j of the mask of group g
        only = lambda j, g: bits[j] * (np.arange(3) == g)[:, None].astype(np.uint8)
        carry = [0 * e.one()] + [e.dot([only(j, 0) ^ only(j, 2)], [only(j, 1) ^ only(j, 2)]) ^ only(j, 2) for j in range(8)]
        masks = [bits[0]] + e.add9(bits, carry)
        number = lambda w: sum((x[0] ^ x[1] ^ x[2]).astype(int) << j for j, x in enumerate(w))
        rho = sum(bits[j].astype(int) << j for j in range(9))
        return number(low + high), number(e.add(low + high, masks)), rho

    def add9(e, x, y):   # places 1 to 8 of x + y, where place 0 of y is zero
        out, carry = [x[1] ^ y[1]], e.dot([x[1]], [y[1]])
        for j in range(2, 9):
            out.append(x[j] ^ y[j] ^ carry)
            if j < 8:
                carry = e.dot([x[j] ^ carry], [y[j] ^ carry]) ^ carry
        return out


def proof_values(slots):
    m, count = slots, 15
    for i in range(2, 6):
        size = next(x for x in range(1, 999) if x ** (6 - i) >= m)
        m, count = ceil(m / size), count + 2 * size - 2 * (i < 5)
    return count


def pool_bytes(size, sent, slots):
    """Bytes that a party sends: two tosses, the layers, its proof and digests, two pairs, the opening, and six MACs."""
    return 2 * (64 + 48) + ceil(size * sent / 8) + 32 * proof_values(ceil(size * slots / 16)) + 6 * 64 + 2 * 96 + ceil(size * 9 / 8) + 64 + 6 * 32


if __name__ == "__main__":
    print(f"masses of the low part exceed the ideal ones by at most 2^{ceil(10 * excess(BITS)) / 10:.1f} at {BITS} bits, and 2^{ceil(10 * excess(40)) / 10:.1f} at 40")
    e = Engine(1)
    K, opened, rho = e.run()
    law = np.array([float(ideal[k % 32]) * 2.0 ** -(k // 32 + 1) for k in range(256)])
    seen = np.bincount(K, minlength=512)
    p = chisquare(np.append(seen[:256], seen[256:].sum()), RUNS * np.append(law, 1 - law.sum())).pvalue
    print(f"bits sent by a party for an attempt: {e.sent}, and 9 to open; products in the relations: {e.slots}")
    print(f"the opened value is E plus the three masks: {bool(((opened - rho.sum(axis=0) - K) % 512 == 0).all())}; false relations: {e.bad}")
    print(f"E fits its law on {RUNS} runs: {p > 0.001}; the opened value is uniform: {chisquare(np.bincount(opened, minlength=512)).pvalue > 0.001}")
    assert [proof_values(x) for x in (704, 2112, 120000)] == [51, 65, 159]
    print("the count of proof values returns 51, 65 and 159 of Nunatak's Table C2")
    for size in (16, 64, 256, 1024, 4096):
        b = pool_bytes(size, e.sent, e.slots)
        print(f"pool of {size}: {b} bytes, {b / size:.1f} an attempt")
    c = Engine(1, lie=e.chain_at)
    K2 = c.run()[0]
    assert c.bad > 0 and (K2 >= 64).mean() > 1.5 * (K >= 64).mean()
    print(f"control seen: one flipped bit in the chain raises Pr[E >= 64] from {(K >= 64).mean():.2f} to {(K2 >= 64).mean():.2f}, and its relation fails")
