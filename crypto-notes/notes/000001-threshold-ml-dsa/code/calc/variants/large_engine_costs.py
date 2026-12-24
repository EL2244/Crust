"""Lanes, dealings and prices of the engine for large groups (proofs/seed-engine-large.md).

Run:  python3 large_engine_costs.py        (about a minute)
"""
import random
import sys
from itertools import combinations
from math import log2, sqrt

from _large import Large
from _large_engine import *

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def field(w, poly):
    def mul(a, b):
        r = 0
        for i in range(w):
            r ^= a * (b >> i & 1)
            a = a << 1 ^ (poly if a >> w - 1 & 1 else 0)
        return r
    return [[mul(a, b) for b in range(1 << w)] for a in range(1 << w)]


def embeddings(w, poly, k):
    """All sets 1 = v_1 < .. < v_k whose squares are independent modulo the products of distinct members."""
    T, rank, found = field(w, poly), lambda vs: solve2(vs, 0)[1], []
    def grow(vs):
        cross = [T[a][b] for a, b in combinations(vs, 2)]
        if rank(cross) <= w - k and rank(cross + [T[a][a] for a in vs]) == rank(cross) + len(vs):
            found.append(vs) if len(vs) == k else [grow(vs + [v]) for v in range(vs[-1] + 1, 1 << w)]
    grow([1])
    return found


print("1. Lanes")
FIELDS = {5: 0b100101, 6: 0b1000011, 7: 0b10000011, 8: 0x11b}
count = {(k, w): len(embeddings(w, FIELDS[w], k)) for k, w in ((3, 5), (4, 6), (4, 7), (4, 8))}
check("sets of lanes with v_1 = 1: %s" % count, count[4, 6] == count[4, 7] == 0 < count[4, 8])
T, rank = field(8, FIELDS[8]), lambda vs: solve2(vs, 0)[1]
def fit(vs):
    cross = [T[a][b] for a, b in combinations(vs, 2)]
    return rank(cross + [T[a][a] for a in vs]) == rank(cross) + 4
def orbit(x, y):
    out = {(x, y)}
    while (T[x][x], T[y][y]) not in out:
        x, y = T[x][x], T[y][y]
        out.add((x, y))
    return frozenset(out)
places = {p for p in (orbit(x, y) for x in range(256) for y in range(256) if T[y][y] ^ y == T[T[x][x]][x] ^ x) if len(p) == 8}
# on y^2 + y = x^3 + x the functions x^2 + x, 1 + x + y, y and x of L(4 O) do not vanish at O, (0, 0), (0, 1) and (1, 0) in turn, and each vanishes at the other three
good = sum(fit([T[x][x] ^ x, 1 ^ x ^ y, y, x]) for x, y in map(min, places))
check("on the curve y^2 + y = x^3 + x, %d of the %d places of degree eight give four lanes" % (good, len(places)), (good, len(places)) == (20, 25))
v, o, r = lanes(64)
mod, rng, good = 1 << 64, random.Random(1), True
inn = lambda x: [sum(x[b] * v[b][t] for b in range(4)) % mod for t in range(8)]
for _ in range(500):
    x, y = ([rng.randrange(mod) for _ in range(4)] for _ in range(2))
    good &= [sum(p * q for p, q in zip(o[b], mul8(inn(x), inn(y), mod))) % mod for b in range(4)] == [p * q % mod for p, q in zip(x, y)]
check("the system has rank %d of 40 modulo 2, the lift to 64 bits multiplies lane by lane, and in(1, 1, 1, 1) = 1; images of the unit vectors modulo 2: %s"
      % (r, [hex(sum((c & 1) << i for i, c in enumerate(x))) for x in v]), r == 40 and good and inn([1] * 4) == [1] + [0] * 7)
v2, o2, _ = lanes(1)
check("control: the maps modulo 2, read modulo 4, do not multiply", any(sum(p * q for p, q in zip(o2[b], mul8(v2[i], v2[j], 4))) % 4 != (i == j == b) for i in range(4) for j in range(4) for b in range(4)))


def own_point(M, k, w):
    """Parties whose point of a cover is fixed by the others: x -> out(L x) over the slots is one to one."""
    T = field(w, FIELDS[w])
    inv = lambda a: next(b for b in range(1 << w) if T[a][b] == 1)
    if w == 8:
        out = lambda z: sum((bin(z & sum(c << t for t, c in enumerate(row))).count("1") & 1) << b for b, row in enumerate(o2))
    else:      # values at 0 and 1 and the coefficient of degree four, after the unit 1 + X + X^2
        out = lambda z: (lambda y: y & 1 | (bin(y & 31).count("1") & 1) << 1 | (y >> 4 & 1) << 2)(T[T[7][7]][z])
    good = 0
    for p in range(k, k + M):
        L = []
        for a in range(k):
            top = low = 1
            for j in range(k, k + M):
                if j != p:
                    top, low = T[top][a ^ j], T[low][p ^ j]
            L.append(T[top][inv(low)])
        good += solve2([sum(out(T[l][1 << t]) << 4 * s for s, l in enumerate(L)) for t in range(w)], 0)[1] == w
    return good


check("dealers whose own point of a cover follows from the others: %s" % {M: own_point(M, k, w) for M, k, w in ((7, 2, 8), (25, 5, 5), (34, 6, 6), (50, 9, 6), (50, 9, 8), (64, 11, 8), (100, 17, 8), (128, 22, 8), (200, 34, 8))},
      all(own_point(M, k, w) == M for M, k, w in ((25, 5, 5), (34, 6, 6), (50, 9, 6), (50, 9, 8), (64, 11, 8), (100, 17, 8), (128, 22, 8), (200, 34, 8))))

print("2. The dealing of a gate among nine parties, f = 2, three slots, dealer 8: ranks over GF(2)")
g = geo("E", 9, 2, 3)
G = g.code("gate", [(mm(g.out, g.inn, 2), False)])
S, piv, who = g.systematic("gate", G, 8)
cols = [c for c in range(G.shape[1]) if who[c] != 8]
U = [c for c in cols if c not in piv]
h = {c: S[piv.index(c), U] if c in piv else np.eye(len(U), dtype=np.int64)[U.index(c)] for c in cols}      # columns of the parity check
pack = lambda x: int.from_bytes(np.packbits(np.asarray(x, np.uint8)).tobytes(), "big")
rank, s = lambda rows: solve2([pack(x) for x in rows], 0)[1], len(U)


def wedge(B, a):
    """The list and the receivers' coordinates of all words for one stream value 1 at the columns B."""
    if a == 1:
        D, u = h[B[0]], {B[0]: np.ones(1, np.int64)}
        fix = D[:, None]
    else:
        fix = np.outer(h[B[0]], h[B[1]]) ^ np.outer(h[B[1]], h[B[0]])
        D, u = fix[np.triu_indices(s, 1)], {B[0]: h[B[1]], B[1]: h[B[0]]}
    x = np.zeros((len(cols), len(fix[0])), np.int64)
    for c, y in u.items():
        x[cols.index(c)] ^= y
    x[[cols.index(c) for c in U]] ^= fix
    return D, x


for a in (1, 2):
    for C in ((0, 1), (3, 6), (0, 1, 2)):
        made = [wedge(B, a) for B in combinations([c for c in cols if who[c] not in C], a)]
        fit = all(not (np.array([h[c] for c in cols]).T @ x & 1).any() for _, x in made[::37])
        words, size, dim = made[0][1].shape[1], len(made[0][0]), len(G) - 16 * len(C)
        on = [cols.index(c) for c in cols if who[c] in C]
        r1, r2, r3 = rank(D for D, _ in made), rank(np.r_[D, x.ravel()] for D, x in made), rank(np.r_[D, x[on].ravel()] for D, x in made)
        holds = fit and r1 == r3 == size and r2 == size + words * dim
        line = "keys of %d, cheaters %s: %d bits listed for %d words (%.2f elements a word), rank of the list %d, of list and words %d = %d + %d x %d" % (a + 1, C, size, words, size / words / 8, r1, r2, size, words, dim)
        check(line if len(C) == 2 else "control, three cheaters: the list has rank %d of %d" % (r1, size), holds if len(C) == 2 else r1 < size)
e = Large(9, 2, 2, 3)
check("the list on pair keys is the M - f - 2 elements of the formulas", s == 8 * e.listed(9 - e.d - 2, 2))

print("3. Controls of the prices")
old = [round(1 / 3 + Large(25, 8, gk, 5, 5, 3, False).drawn()[0], 2) for gk in (2, 3, 5)]
check("with covers from further keys a gate among 25 takes %s bits, as printed on packed wires" % old, old == [0.59, 0.47, 0.41])
x = Large(25, 8, 2, 5, 5, 3).gate(1, "residue")[0]
check("a product of residues takes %.2f element, the price of a sign of packed Moulin; with four slots %.2f" % (x, Large(25, 8, 2, 4, 5, 3).gate(1, "residue")[0]), round(x, 2) == 0.38)
b = Batch(11, 3, 3, 0)
d, c = b.draw("E", "gate", 64, "gate", [(mm(b.G("E").out, b.G("E").inn, 2), False)])
b.hand("E", d[:, 0], c[:, 0], None, "x")
got, want = ((b.sent + 64 * 8) / 768, b.got / 768), Large(11, 3, 2, 3).gate()
check("the toy lists and hands out %.3f and %.3f bit a gate among 11, the formulas %.3f and %.3f" % (got + want), all(abs(p / q - 1) < 0.002 for p, q in zip(got, want)))

SET = ((25, 8, 5, 3), (34, 11, 6, 3), (50, 16, 8, 4), (64, 21, 8, 4), (100, 33, 8, 4))
print("4. Bits sent; received by one party for a value, on pair keys | keys of three | keys of four")
for name, fn in (("a gate", lambda e: e.gate()), ("a drawn bit", lambda e: e.drawn()), ("a chosen bit of one dealer", lambda e: e.owned(chosen=True)), ("a bit lifted to 17 bits, in points", lambda e: e.lift(17)),
                 ("the same with public replies", lambda e: e.lift(17, points=False)), ("a gate by values", lambda e: e.by_values()), ("a bit unpacked", lambda e: e.unpack()),
                 ("a product of residues", lambda e: e.gate(23, "residue")), ("a row of residues from four columns", lambda e: e.mixed(4))):
    print("  ", name, "||", " || ".join("%d: " % M + " | ".join("%.2f; %.2f" % fn(Large(M, f, gk, None, w, l)) if fn(Large(M, f, 2, None, w, l))[0] > 1 else "%.3f; %.3f" % fn(Large(M, f, gk, None, w, l)) for gk in (2, 3, 4)) for M, f, w, l in SET))
print("   slots and keys at a party:", [(M, Large(M, f, 2, None, w, l).k, [Large(M, f, gk, None, w, l).keys for gk in (2, 3, 4)]) for M, f, w, l in SET])
print("   three lanes in seven bits among 100: %.3f; %.3f" % Large(100, 33, 2, None, 7, 3).gate())
print("   keys of three with the wedge on points only:", [(M, "%.3f" % Large(M, f, 3, None, w, l, False).gate()[0]) for M, f, w, l in SET], "; a chosen bit", ["%.3f" % Large(M, f, 3, None, w, l, False).owned(chosen=True)[0] for M, f, w, l in SET])

print("5. A batch beside its places, kB sent; received (of it the end of the check, the link); rounds after the program. Pair keys | keys of three | the end by lists | by lists to f + 1")
CASES = (("100 cores, 200 gates and four numbers a place, the ring modulo 16", lambda e, n, **o: e.batch(153600 * 200 / n, ((4, 153600 * 12 / n),), 153600 * 92, **o)),
         ("128 attempts, bits, the ring modulo 16 and residues", lambda e, n, **o: e.batch(196608 * 2 / n, ((4, 196608 * 4 / n),), primes=((32, 20000),), **o)),
         ("128 nonces, the ring modulo 2^17", lambda e, n, **o: e.batch(163840 * 80 / n, ((17, 163840 * 26 / n),), **o)),
         ("512 kits, the ring modulo 2^62", lambda e, n, **o: e.batch(512 * 600 / n, ((62, 512 * 190 / n),), **o)))
for name, fn in CASES:
    print("  ", name)
    for M, f, w, l in SET:
        row = [fn(e, e.k * l, end=end) for e, end in ((Large(M, f, 2, None, w, l), "blind"), (Large(M, f, 3, None, w, l), "blind"), (Large(M, f, 2, None, w, l), "lists"), (Large(M, f, 2, None, w, l), "checkers"))]
        print("     ", M, " | ".join("%.0f; %.0f (%.0f, %.0f); %d" % (x["sent"] / 1e3, x["down"] / 1e3, x["parts"]["end"] / 1e3, x["parts"].get("link", 0) / 1e3, x["rounds"]) for x in row))

print("6. Work for a gate at one party: stream elements, products; at the coordinator")
for M, f, w, l in SET:
    print("  ", M, " | ".join("%.2f, %.1f; %.0f" % tuple(x / (e.k * l) for x in e.work().values()) for e in (Large(M, f, gk, None, w, l) for gk in (2, 3, 4))))
print("7. Errors: a call, with bits, residues and one ring: 2^%.1f at 256 bits; a batch 2^%.1f" % (log2(14 * (2 * 2.0 ** -256 + Q ** -11.0)), log2(4 * (2 * 2.0 ** -256 + Q ** -11.0))))
X = geo("E", 67, 33, 1).mix()
print("   a drawn dither from 67 signers beside 33 cheaters: a row reads %.0f numbers in the mean and %d at most; deviation %.0f, or %.1f after the factor 1/16" % (X.sum(1).mean(), X.sum(1).max(), sqrt(X.sum(1).mean() * 255 / 12), sqrt(X.sum(1).mean() * 255 / 12) / 16))
rng = random.Random(2)
check("the mix has full rank modulo 2 on 200 random sets of 34 of these 67", all(rank(X[:, [8 * j + t for j in rng.sample(range(67), 34) for t in range(8)]]) == 272 for _ in range(200)))
sys.exit(1 if bad else 0)
