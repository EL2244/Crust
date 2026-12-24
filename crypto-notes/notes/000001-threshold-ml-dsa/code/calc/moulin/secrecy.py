#!/usr/bin/env python3
"""Constants and small checks for proofs/moulin-unaided-secrecy.md.

Run: python3 secrecy.py
Part 1 gives the widest norms of Table 1. Part 2 signs with the nonce 0 on ML-DSA-65's ring, with a uniform matrix in
place of ExpandA. Part 3 counts, exactly, what a view says on a stored share, over a field of five elements.
Each part ends with controls, which change one bound or drop one rule and must not pass. Integers and decimals only.
"""
import hashlib
import random
from collections import Counter, defaultdict
from decimal import Decimal as D, getcontext
from itertools import product

getcontext().prec = 60
q = 8380417
P = 240 * q * 2**13 + 1
TAU, Z_BOUND, GAMMA2, T0 = 49, 2**19 - 196, (q - 1) // 32, 2**12
N1, N2 = 1280, 1536
bad = 0


def line(ok, text):
    global bad
    bad += not ok
    print(("pass " if ok else "FAIL ") + text)


def largest(test, top):
    """The largest b in [0, top] with test(b), for a test that holds up to some point."""
    lo, hi = 0, top
    while lo < hi:
        mid = (lo + hi + 1) // 2
        lo, hi = (mid, hi) if test(mid) else (lo, mid - 1)
    return lo


def log2(x):
    return D(x).ln() / D(2).ln()


# Part 1: norms
def rare(b1, b2, bits=256):
    """A uniform t has a preimage in the box with chance at most 2^-bits."""
    return min(2 * b1 + 1, q) ** N1 * (2 * b2 + 1) ** N2 * 2**bits <= q**N2


def tail(count, bound, x):
    """Hoeffding's bound on one of count sums of TAU signed terms within bound reaching x."""
    return 2 * count * (-D(x) ** 2 / (2 * TAU * D(bound) ** 2)).exp()


print("Part 1: the widest boxes")
even = largest(lambda b: rare(b, b), q)
wide2 = largest(lambda b: rare(4, b), q)
free2 = largest(lambda b: rare(q // 2, b), q)
count_ends = largest(lambda b: rare(b, b, 0), q)
sure1 = largest(lambda b: TAU * b < Z_BOUND, q)
sure2 = largest(lambda b: TAU * (T0 + b) <= GAMMA2, q)
try1 = largest(lambda b: tail(N1, max(b, 1), Z_BOUND) <= D(1) / 4, q)
try2 = largest(lambda b: tail(N2, T0 + b, GAMMA2 + 1) <= D(1) / 4, q)
line((even, wide2, free2) == (2804, 598220, 5), f"MLWE alone, 2^-256: ({even}, {even}), (4, {wide2}), (any, {free2})")
line(count_ends == 2986, f"the count passes 1 above ({count_ends}, {count_ends})")
line(rare(4, 4, 26000) and rare(15, 3, 24000), "the key's own range: 2^-26000, and 2^-24000 for the lopsided key")
line((sure1, sure2) == (10695, 1248), f"nonce 0, each message: ({sure1}, {sure2})")
line((try1, try2) == (17422, 4525), f"nonce 0, half of all challenges: ({try1}, {try2})")
M = 2**96
met = D(M) * (D(2) ** -512 + D(2) ** -384)
boxes = 512 + N1 * log2(2 * try1 + 1) + N2 * log2(2 * (T0 + try2) + 1)
spread = 2 * D(M) * (D(1) / 100 - met) ** 2
line(met < D(2) ** -287 and boxes < 2**16 and spread - boxes > 2**83, f"tables: a value is met with 2^{log2(met):.1f}, union over 2^{boxes:.0f}, exponent 2^{log2(spread - boxes):.1f}")
miss = 1 - (D(49) / 100 - D(2) ** 72 / M)
line(miss**300 < D(2) ** -257 and 31 + 3 * 300 <= 2**10, f"300 tries miss with 2^{log2(miss**300):.1f}, on {31 + 3 * 300} inputs")
line(log2(q) * N1 > 29000 and log2(P) * 3 > D("131.7"), f"q^-1280 = 2^-{log2(q) * N1:.0f}, P^-3 = 2^-{log2(P) * 3:.2f}")
line(not rare(even + 1, even + 1) and not rare(4, wide2 + 1) and not rare(q // 2, free2 + 1), "control: one more in each box breaks the count")


# Part 2: signing with the nonce 0
def mul(a, b):
    """Negacyclic product modulo q, through one product of integers."""
    pack = lambda v: int.from_bytes(b"".join((x % q).to_bytes(8, "little") for x in v), "little")
    raw = (pack(a) * pack(b)).to_bytes(4096, "little")
    c = [int.from_bytes(raw[8 * i:8 * i + 8], "little") for i in range(512)]
    return [(c[i] - c[i + 256]) % q for i in range(256)]


def ball(seed):
    stream = hashlib.shake_256(seed).digest(4096)
    signs, at, c = int.from_bytes(stream[:8], "little"), 8, [0] * 256
    for i in range(256 - TAU, 256):
        while stream[at] > i:
            at += 1
        j, at = stream[at], at + 1
        c[i], c[j] = c[j], 1 - 2 * (signs >> (i + TAU - 256) & 1)
    return c


def centred(x, m):
    x %= m
    return x - m if x > m // 2 else x


def high(r):
    r0 = centred(r % q, 2 * GAMMA2)
    return 0 if r % q - r0 == q - 1 else (r % q - r0) // (2 * GAMMA2)


def image(A, v):
    return [[sum(col) % q for col in zip(*(mul(a, x) for a, x in zip(row, v)))] for row in A]


def accepts(A, t, tr, s1, message):
    """Signs with the nonce 0 and an empty hint, then runs the verifier's two tests."""
    mu = hashlib.shake_256(tr + message).digest(64)
    mark = hashlib.shake_256(mu + bytes(768)).digest(48)
    c = ball(mark)
    z = [[centred(x, q) for x in mul(c, s)] for s in s1]
    if max(abs(x) for p in z for x in p) >= Z_BOUND:
        return False
    t1 = [[x - centred(x, 2**13) for x in p] for p in t]
    w = [[high(x - y) for x, y in zip(p, mul(c, u))] for p, u in zip(image(A, z), t1)]
    packed = bytes(p[i] | p[i + 1] << 4 for p in w for i in range(0, 256, 2))
    return hashlib.shake_256(mu + packed).digest(48) == mark


def signed(b1, b2, tries, rng):
    """Takes a vector at the corners of the box, with the sign of s2 set against that of t0 where it can be."""
    A = [[[rng.randrange(q) for _ in range(256)] for _ in range(5)] for _ in range(6)]
    s1 = [[rng.choice((-b1, b1)) for _ in range(256)] for _ in range(5)]
    As = image(A, s1)
    s2 = [[-b2 if centred(x - b2, 2**13) >= 0 else b2 for x in p] for p in As]
    t = [[(x + y) % q for x, y in zip(p, r)] for p, r in zip(As, s2)]
    tr = rng.randbytes(64)
    return sum(accepts(A, t, tr, s1, bytes(2) + rng.randbytes(12)) for _ in range(tries))


print("Part 2: signatures from a preimage")
rng = random.Random(1)
n = signed(sure1, sure2, 12, rng)
line(n == 12, f"({sure1}, {sure2}): {n} of 12 verify")
n = signed(try1, try2, 40, rng)
line(n >= 20, f"({try1}, {try2}): {n} of 40 verify")
edge = [TAU * (T0 + sure2), -TAU * (T0 + sure2), GAMMA2, -GAMMA2]
line(all(high(x) == 0 for x in edge) and high(GAMMA2 + 1) != 0 and high(-GAMMA2 - 1) != 0, "high bits are 0 exactly on [-gamma2, gamma2]")
line(TAU * (sure1 + 1) >= Z_BOUND and high(TAU * (T0 + sure2 + 1)) != 0, "control: one more in either norm has a challenge that is refused")
n1, n2 = signed(2 * try1, try2, 12, rng), signed(try1, 3 * try2, 12, rng)
line(n1 == 0 and n2 == 0, f"control: twice the first norm, three times the second: {n1} and {n2} of 12 verify")


# Part 3: shares over F_5. One value, an honest dealer among the receivers 1, 2, 3, and all masks shown.
p = 5


def weight(i, points):
    num = den = 1
    for j in points:
        if j != i:
            num, den = num * j % p, den * (j - i) % p
    return num * pow(den, -1, p) % p


def posterior(T, corrupt, drop=None):
    """For each view, the counts of the share of party 3. The key K is in the view."""
    S, honest, seen = (1, 2, 3), [j for j in (1, 2, 3) if j not in corrupt], defaultdict(Counter)
    pairs = len(honest) - 1
    for K, bl in product(range(p), repeat=2):
        for co in product(range(p), repeat=2 * (T - 1)):
            f = lambda x: (K + sum(a * x ** (k + 1) for k, a in enumerate(co[:T - 1]))) % p
            fb = lambda x: (bl + sum(a * x ** (k + 1) for k, a in enumerate(co[T - 1:]))) % p
            dealt = tuple((f(j), fb(j)) for j in corrupt)
            tosses = (2, 3) if drop == "one toss" else (2,)
            lists = tuple((fb(j) + cv * f(j)) % p for cv in tosses for j in (0, *honest))
            for e1, e2 in product(range(p), repeat=2) if pairs else ((0, 0),):
                if drop == "load pad" and e1 or drop == "share pad" and e2:
                    continue
                pad = lambda j, e: e if j == honest[0] else -e
                loads = tuple(tuple((weight(j, S) * f(j) + (pad(j, e) if pairs else 0)) % p for j in honest) for e in (e1, e2))
                seen[K, dealt, lists, loads][f(3)] += 1
    return seen


def flat(seen):
    return all(len(c) == p and len(set(c.values())) == 1 for c in seen.values())


print("Part 3: a stored share given the view")
line(flat(posterior(3, (1,))), "T = 3, one corrupt receiver: the share is uniform on each view")
tight = posterior(2, (1,))
L = {j: weight(j, (1, 3)) for j in (1, 3)}
line(all(list(c) == [(v[0] - L[1] * v[1][0][0]) * pow(L[3], -1, p) % p] for v, c in tight.items()), "T = 2, one corrupt receiver: the share is an affine map of the key")
for rule in ("load pad", "share pad", "one toss"):
    line(not flat(posterior(3, (1,), rule)), f"control: with no rule '{rule}' the share shows")
print("all checks pass" if not bad else f"{bad} checks FAILED")
