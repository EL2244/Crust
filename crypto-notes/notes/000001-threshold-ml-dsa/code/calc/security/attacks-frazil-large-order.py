"""Frazil for large groups: a signer set S in any order (proofs/frazil-large.md, section 7), on a toy of List, Number and Release.

Run:  python3 attacks-frazil-large-order.py   (half a minute)

The blind for the key of a signer goes by its rank in S. Here a request lists S in an order of its own, and d_1 hashes the set alone. The coordinator
gives one honest signer another order, in which f honest signers and the f cheaters change ranks, and tells the true coin and the true number of an
attempt that the test refuses. Controls: one order for all, and a digest that reads the order. Points, pads, own keys and locks are played with
hashes of 64 bits, a field of 64 bits for keys and one bundle of the response. Batches are ideal. Wraps and keepers are left out: the keys of the
wraps follow from the same sums, and the number is true.
"""
import hashlib
import random
import sys
from functools import reduce
from math import prod

Q, rnd = 8380417, random.Random(1)
xor = lambda xs: reduce(int.__xor__, xs, 0)
H = lambda *a: int.from_bytes(hashlib.shake_256(repr(a).encode()).digest(8), "little")


def mul(a, b):
    """The product in GF(2^64). Below: the quotient, a Lagrange weight, and a sharing of degree f."""
    r = 0
    while b:
        r, b, a = r ^ a * (b & 1), b >> 1, a << 1
        a ^= (2 ** 64 | 0x1b) * (a >> 64)
    return r


def over(a, b): return reduce(lambda r, i: mul(mul(r, r), b if i else 1), [1] * 63 + [0], 1) if a == 1 else mul(a, over(1, b))
def weight(S, j, x=0): return over(reduce(mul, [x ^ k for k in S if k != j], 1), reduce(mul, [j ^ k for k in S if k != j], 1))
def share(v, f, M): return (lambda c: {j: reduce(lambda r, a: mul(r, j) ^ a, c + [v], 0) for j in range(1, M + 1)})([rnd.getrandbits(64) for _ in range(f)])


def play(M, T, f, slots, split, bound):
    """Whether the coordinator reads the bundle of a refused response."""
    C, honest = list(range(1, f + 1)), list(range(f + 1, T + 1))
    S, (g, *rest) = C + honest, honest
    pair, own = {(a, b): rnd.getrandbits(64) for a in S for b in S if a < b}, {j: rnd.getrandbits(64) for j in honest}
    pad = lambda j, among, *label: xor(H(pair[min(j, l), max(j, l)], label) for l in among if l != j)
    bare = lambda j, *label: pad(j, S, *label) ^ pad(j, C, *label)      # the cheaters take off their pads, under the digest of j
    coin, verdict, blinds, L = share(rnd.getrandbits(64), f, M), share(0, f, M), [share(rnd.getrandbits(64), f, M) for _ in S], {j: weight(S, j) for j in S}
    z = (lambda c: lambda x: sum(a * pow(x, i, Q) for i, a in enumerate(c)) % Q)([rnd.randrange(Q) for _ in range(f + slots)])
    order = {j: [g] + rest[:f] + C + rest[f:] if split and j == g else [g] + C + rest for j in S}
    d = {j: H("list", order[j] if bound else S) for j in S}
    told = xor(mul(L[j], coin[j]) for j in S) ^ xor(bare(j, "list", d[j]) for j in honest)

    def step(use, gap):
        """The keys of the honest signers, and for each l the sum of their terms, less the pads with cheaters."""
        key = {j: H(own[j], use, d[j]) for j in honest}
        term = lambda j, l: mul(L[j], mul(blinds[order[j].index(l)][j], gap[j])) ^ bare(j, use, d[j], l) ^ key[j] * (j == l)
        return key, {l: xor(term(j, l) for j in honest) for l in S}

    def form(l, value, wire, shift):
        """The sum for l as factors on the values of the blinds and a known term, from the points of the cheaters and the value of the gap."""
        known, by, const = lambda w, j: xor(mul(weight([0] + C, c, j), w[c]) for c in C), {}, 0
        for j in honest:
            phi, r = weight([0] + C, 0, j), order[j].index(l)
            t = mul(L[j], mul(value ^ shift, phi) ^ known(wire, j) ^ shift)
            by[r], const = by.get(r, 0) ^ mul(t, phi), const ^ mul(t, known(blinds[r], j))
        return by, const

    d = {j: H(x, told) for j, x in d.items()}
    second = step("number", {j: coin[j] ^ told for j in S})[1]
    d = {j: H(x, "the true number") for j, x in d.items()}
    keys, third = step("lock", {j: 1 ^ verdict[j] for j in S})
    locked, points = {j: (z(j) + H("lock", d[j], keys[j])) % Q for j in honest}, {c: z(c) for c in C}
    for c, h in zip(C, rest):
        r, s = order[c].index(c), order[c].index(h)
        by, const = form(c, 0, coin, told)
        if by.get(s):      # at Number the sum for c shows the sum of two blinds, and at Release one of them
            both, (by, const) = over(second[c] ^ const, by[s]), form(c, 1, verdict, 1)
            one = over(third[c] ^ const ^ mul(by[s], both), by[r] ^ by[s])
            by, const = form(h, 1, verdict, 1)
            points[h] = (locked[h] - H("lock", d[h], third[h] ^ const ^ mul(by[r], one) ^ mul(by[s], one ^ both))) % Q
    U = list(points)[:f + slots]
    at = lambda x: sum(prod((x - k) * pow(u - k, -1, Q) for k in U if k != u) * points[u] for u in U) % Q
    return all(at(-s) == z(-s) for s in range(slots))


bad = False
for M, T, f, slots in ((7, 5, 2, 2), (13, 9, 4, 3), (25, 17, 8, 5)):
    x = [sum(play(M, T, f, slots, *how) for _ in range(3)) for how in ((True, False), (False, False), (True, True))]
    print(("ok   " if x == [3, 0, 0] else "FAIL ") + f"{T} of {M}: refused responses that open, of 3: {x[0]}; controls: one order {x[1]}, the order in the digest {x[2]}", flush=True)
    bad |= x != [3, 0, 0]
sys.exit(1 if bad else 0)
