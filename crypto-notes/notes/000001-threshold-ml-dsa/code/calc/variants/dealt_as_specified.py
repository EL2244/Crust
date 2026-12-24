"""The constants and identities of proofs/pingo-dealt-as-specified.md: dealt Pingo from its proof to its specification.

Run: python3 dealt_as_specified.py   (about a minute)
"""
from fractions import Fraction as Fr
from itertools import combinations
from math import comb, gcd, isqrt
from random import Random

failed, rng = [], Random(1)
P, T, F, S, Q = 2**80 - 93, 25, 12, 11, 8380417


def check(text, ok):
    print("ok  " if ok else "FAILED", text, flush=True)
    failed.extend([] if ok else [text])


def atanh2(x, terms=80):
    """Bounds on ln((1 + x) / (1 - x)) for 0 <= x < 1/2."""
    low = 2 * sum(x ** (2 * k + 1) / (2 * k + 1) for k in range(terms))
    return low, low + 3 * x ** (2 * terms + 1)


LN2 = atanh2(Fr(1, 3))


def ln(x):
    """Bounds on ln x for a fraction x >= 1."""
    e = 0
    while x >= 2 ** (e + 1):
        e += 1
    m = x / 2**e
    low, high = atanh2((m - 1) / (m + 1))
    return low + e * LN2[0], high + e * LN2[1]


def both(f):
    """The value of a step function at both bounds on ln 2, if they agree."""
    a, b = f(LN2[0]), f(LN2[1])
    return a if a == b else None


floor = lambda x: x.numerator // x.denominator
ceil = lambda x: -floor(-x)
bits = lambda x: float(ln(1 / x)[0] / LN2[1])

print("1. Fields")


def gf2_mulmod(a, b, m):
    out, top = 0, m.bit_length() - 1
    while b:
        if b & 1:
            out ^= a
        a, b = a << 1, b >> 1
        if a >> top:
            a ^= m
    return out


def gf2_gcd(a, b):
    while b:
        while a.bit_length() >= b.bit_length():
            a ^= b << (a.bit_length() - b.bit_length())
        a, b = b, a
    return a


def irreducible(m):
    """Rabin's test over GF(2)."""
    n, powers, x = m.bit_length() - 1, [2], 2
    for _ in range(n):
        x = gf2_mulmod(x, x, m)
        powers.append(x)
    primes = [r for r in range(2, n + 1) if n % r == 0 and all(r % d for d in range(2, r))]
    return powers[n] == 2 and all(gf2_gcd(m, powers[n // r] ^ 2) == 1 for r in primes)


SMALL, LARGE = 0b100101, 1 << 51 | 1 << 6 | 1 << 3 | 3
mul = lambda a, b: gf2_mulmod(a, b, SMALL)
MUL = [[mul(a, b) for b in range(32)] for a in range(32)]


def trace(a):
    out, x = 0, a
    for _ in range(5):
        out, x = out ^ x, MUL[x][x]
    return out


THETA = [23, 25, 9, 22, 11]
check("p = 1 mod 3 and 3 is no cube modulo p, so X^3 - 3 has no root; control, 8 is a cube",
      P % 3 == 1 and pow(3, (P - 1) // 3, P) != 1 and pow(8, (P - 1) // 3, P) == 1)
check("both binary moduli are irreducible over GF(2), and 5 and 51 are coprime; control, Z^51 + Z^6 + Z^3 + Z^2 + 1 is not",
      irreducible(SMALL) and irreducible(LARGE) and gcd(5, 51) == 1 and not irreducible(1 << 51 | 1 << 6 | 1 << 3 | 5))
check("Tr(theta_c x) is bit c of x", all(trace(MUL[THETA[c]][x]) == x >> c & 1 for c in range(5) for x in range(32)))

print("2. The numbers of Table 1, at bounds on ln 2 that are 2^-250 apart")
TAILS = [2**32, 3 << 30, 2**31, 3 << 29, 2**30, 5 << 27, 3 << 27, 3 << 26, 3 << 25, 5 << 23, 2**24, 2**22, 2**19, 2**15, 2**9, 1]
ENDS = [63636, 65579, 66504, 67542, 68525, 69432, 70491, 71416, 72454, 73427, 74743, 76474, 78477, 81068, 84377, 98377]
M1 = [t >> 15 for t in TAILS[:13]] + [2, 2, 2]
M2 = [2**17] * 13 + [2**16, 2**10, 2]
ROWS = {10: (22250, Fr(463, 10**4), Fr(222, 100), (280166, 820, 3036, 5888, 13283006, 47014839, 14210094)),
        11: (21250, Fr(430, 10**4), Fr(206, 100), (260197, 761, 2977, 5888, 11456978, 46066040, 16664398))}
for c, (dev2, b, level, want) in ROWS.items():
    bt = both(lambda l: floor(2**22 * b / l))
    v0, v1 = both(lambda l: ceil(256 * level / l)), both(lambda l: ceil(256 * (level + 6) / l))
    half = both(lambda l: floor(bt * bt * l / 4096 + Fr(1, 2)))
    theta = both(lambda l: floor(2**25 * (1 + Fr(232, 10**4) * bt / 2**14 + Fr(12, 10**6) * 256 / l)))
    got = (bt, v0, v1, 256 * ((v0 + v1 + 8192) // 512), half, theta, dev2**2 // T - ceil(Fr(4 ** (23 - c), 12)))
    width = (Q - 1) >> c
    inverse = 2**40 // width + 1
    check(f"cells of {c} bits: {got}, where far is the one nearest multiple of 256",
          got == want and (Q - 1) % 2 ** (c + 1) == 0 and abs(2 * got[3] - 2 * (4096 - 128) - v0 - v1) < 256)
    check(f"    2 Theta < 2^28, 8 Theta + 1 < 2^30, 2 Bt < 2^22; a cell by a product is the quotient by {width} below 2^23",
          2 * theta < 2**28 and 8 * theta + 1 < 2**30 and 2 * bt < 2**22 and 2**23 * (inverse * width - 2**40) < 2**40)
pieces = [ceil(Fr(r) ** 2 * 2**20 / 13) for r in ("7.2", "1.475")]
check(f"the variances of a piece, 1/13 of 7.2^2 2^20 and of 1.475^2 2^20 rounded up, are {pieces}; V_1 lies below 2^32 at both values of dev1",
      pieces == [4181399, 175486] and all(dev1**2 // T < 2**32 for dev1 in (115000, 120000)))
check("the test of Steer on all coefficients, at 44.76^2, is the bound 1,001 on the coefficients 1 to 127",
      10**4 * 2 * 1001 <= 4476**2 < 10**4 * 2 * 1002)
check("limits: exact, nested, at least 2, with products 4 M p_l; tails fall; products of (R3), (R4) and (R7) lie below 2^32",
      all(M1[l] * M2[l] == 4 * TAILS[l] for l in range(16)) and min(M1 + M2) == 2
      and all(M1[l] <= M1[l - 1] and M2[l] <= M2[l - 1] and TAILS[l] < TAILS[l - 1] for l in range(1, 16))
      and (2**17 - 1) ** 2 < 2**34 and ENDS[-1] ** 2 < 2**34)
check("masks and sums of rows fit their bits: 48 b0 < 2^e; an entry by a product is the residue modulo 5",
      48 * 2**24 < 2**30 and 48 * 1100000 < 2**26 and all(x - 5 * (x * 205 >> 10) == x % 5 for x in range(256)))

print("3. Runs of a deal")


def runs(count, a):
    """Pairs of a size and a count of runs."""
    if count <= 0:
        return []
    if a == 1:
        return [(1, count)]
    w = comb(S, a - 1)
    cost = lambda r: sum(n * comb(S, k) for k, n in r)
    down = [(a, count // w)] + runs(count % w, a - 1)
    up = [(a, -(-count // w))]
    return [x for x in (up if cost(up) <= cost(down) else down) if x[1]]


listed = lambda count, a: sum(n * comb(S, k) for k, n in runs(count, a))
check(f"listed values at a = 1, 2, 4, 6: {[(listed(462, a), listed(465, a), listed(51, a)) for a in (1, 2, 4, 6)]}",
      [(listed(462, a), listed(465, a), listed(51, a)) for a in (1, 2, 4, 6)]
      == [(5082, 5115, 561), (2310, 2343, 275), (990, 990, 165), (462, 495, 165)])
check("counts 1 to 4,000 at a = 1 to 6: sizes fall, lie in 1 to a, and the sharings reach the count; 51 values take at most 51 runs of a size",
      all([k for k, _ in r] == sorted({k for k, _ in r}, reverse=True) and r[0][0] <= a and sum(n * comb(S, k - 1) for k, n in r) >= count
          for a in range(1, 7) for count in range(1, 4001) for r in [runs(count, a)])
      and max(n for a in range(1, 7) for _, n in runs(51, a)) == 51)
widths = {m: (m + 1).bit_length() - 1 for m in range(13, 13 * 2**16, 13)}
check("links of 1 to 2^16 - 1 blocks: a half fits n_h bits, at most 20 levels, under 2^20 twins",
      all(2 ** (h + 1) >= m + 2 > 2**h and (m + 1) // 2 < 2**h and m + 160 + 160 * h + 1 <= 2**20 for m, h in widths.items()))

print("4. The supply and the check of the engine")


def plan(n):
    levels = 1
    while 8**levels < n:
        levels += 1
    return [-(-n // 8 ** (levels - 1))] + [8] * (levels - 1)


carries = [0]
for _ in range(12):
    carries.append((T + carries[-1]) // 2)
check(f"{sum(carries)} carries, 402 kept outputs, 498 products and 511 drawn bits an attempt",
      (121 + 15 + sum(carries), 217 + 15 + sum(carries), 94 + 15 + 121 + 15 + sum(carries)) == (402, 498, 511))
plans = [plan(498 * n + 3) for n in range(1, 2**16 + 1)]
check("1 to 2^16 attempts: 3 to 9 levels, and block counts from 2 to 8",
      {len(p) for p in plans} == set(range(3, 10)) and all(2 <= p[0] <= 8 for p in plans))


def calls(n, blocks, a):
    """The calls of a dealer: part, first place of the turn, units, units of the part before it; and the counts."""
    w, elements = comb(S, a - 1), sum(2 * b - 2 for b in plan(498 * n + 3)) + 11
    counts = [13 * n + 13 * blocks + 160, -(-511 * n // (5 * (T - F))), -(-51 * elements // (T - F))]
    out, shift = [], 0
    for part, most in enumerate((64, 12, 64)):
        units, turns, done = -(-counts[part] // w), T if part else 1, 0
        for r in range(turns):
            left = units // turns + (r < units % turns)
            while left:
                here = min(left, most)
                out.append((part, (r + shift) % T, here, done))
                done, left = done + here, left - here
        shift = units % turns
    return out, counts


def readers(part, turn, dealer):
    first = turn if part else dealer + 1
    return [(first + S) % T if (first + i) % T == dealer else (first + i) % T for i in range(S)]


fine, wrong = True, 0
for a in range(1, 7):
    coordinates = sorted(sum(1 << i for i in j) for j in combinations(range(S), a - 1))
    for n, blocks in ((1, 1), (45, 5), (1000, 100)):
        plan_, counts = calls(n, blocks, a)
        for part in range(3):
            numbers = [done * len(coordinates) + j * units + l for p, _, units, done in plan_ if p == part
                       for j in range(len(coordinates)) for l in range(units)]
            fine &= sorted(numbers) == list(range(len(numbers))) and len(numbers) >= counts[part]
        fine &= all((5 if p == 1 else 1) * units <= 64 for p, _, units, _ in plan_)
    for turn in range(T):
        places, after = [(turn + i) % T for i in range(S)], (turn + S) % T
        fine &= all(len(set(u) - {d}) == S for d in range(T) for part in (0, 1) for u in [readers(part, turn, d)])
        for j in range(T):
            read = {c for d in range(T) if d != j for i, u in enumerate(readers(1, turn, d)) if u == j for c in coordinates if not c >> i & 1}
            plain = {c for c in coordinates if j in places and not c >> places.index(j) & 1}
            fine &= read == (set(coordinates) if j == after else plain)
            wrong += read != plain
check(f"a = 1 to 6: numbers are a count from 0, lists U have 11 receivers, and the open numbers are those that a place reads of "
      f"some other dealer; control, with no rule for the next place {wrong} lists are wrong", fine and wrong == 6 * T)


def mix(dealers):
    """The map from the five members of each dealer to the drawn bits 5 o + c, as rows of bits."""
    rows = []
    for o in range(T - F):
        powers = []
        for d in dealers:
            x = 1
            for _ in range(o):
                x = MUL[x][d + 1]
            powers.append(x)
        rows += [sum((MUL[x][1 << e] >> c & 1) << (5 * k + e) for k, x in enumerate(powers) for e in range(5)) for c in range(5)]
    return rows


def rank(rows):
    basis = []
    for r in rows:
        for b in basis:
            r = min(r, r ^ b)
        if r:
            basis.append(r)
    return len(basis)


check("the map on 13 dealers has rank 65 over GF(2) on 200 sets; control, a repeated point gives 60",
      all(rank(mix(rng.sample(range(T), 13))) == 65 for _ in range(200)) and rank(mix(list(range(12)) + [0])) == 60)


def big_mul(a, b):
    """The product in L, on five words: bit z of word c is the coefficient of y^c Z^z."""
    out = [0] * 5
    for i in range(5):
        for j in range(5):
            x = gf2_mulmod(a[i], b[j], LARGE)
            for c in range(5):
                if MUL[1 << i][1 << j] >> c & 1:
                    out[c] ^= x
    return out


small = lambda x: [x >> c & 1 for c in range(5)]
plus = lambda a, b: [x ^ y for x, y in zip(a, b)]
flip = lambda u: [[u[c][t] for c in range(5)] for t in range(5)]
big = lambda: [rng.getrandbits(51) for _ in range(5)]


def twin_mul(u, v):
    """The product in L (x) B, on five elements u_t for the sum of u_t (x) y^t."""
    out = [[0] * 5 for _ in range(5)]
    for s in range(5):
        for t in range(5):
            x = big_mul(u[s], v[t])
            for c in range(5):
                if MUL[1 << s][1 << t] >> c & 1:
                    out[c] = plus(out[c], x)
    return out


def tensor(w, x):
    return [w if x >> t & 1 else [0] * 5 for t in range(5)]


def big_trace(u):
    out = [0] * 5
    for t in range(5):
        if trace(1 << t):
            out = plus(out, u[t])
    return out


fine, left = True, 0
for _ in range(6):
    e, w, (b, x, y) = [big() for _ in range(5)], big(), [rng.randrange(2, 32) for _ in range(3)]
    scaled = flip([big_mul(small(b), v) for v in e])
    fine &= flip(flip(e)) == e and scaled == twin_mul(tensor(small(1), b), flip(e))
    left += scaled == twin_mul(tensor(small(b), 1), flip(e))
    term = big_trace(twin_mul(tensor(small(1), b), twin_mul(tensor(w, MUL[THETA[0]][x]), tensor(small(1), y))))
    fine &= term == (w if MUL[b][MUL[x][y]] & 1 else [0] * 5)
check("Flip is its own inverse and turns a factor of B into one on the right, and T gives bit 0 of a product; control, the left factor fails",
      fine and left == 0)

print("5. The claims, on uniform residues that meet no equation")
res = lambda n: [rng.randrange(P) for _ in range(n)]
dot = lambda u, v: sum(a * b for a, b in zip(u, v))


def ring(u, c):
    out = [0] * 256
    for e, s in enumerate(c):
        for i in range(256 if s else 0):
            out[(i + e) % 256] += s * u[i] * (1 if i + e < 256 else -1)
    return out


def block_claim(turned):
    """<X, Y> - Z of section 7 of specs/glaze-helped-dealt.md less the weighted equations, for one coordinate of the weights. turned names a weight whose sign is wrong."""
    bt, half, theta = 260197, 11456978, 46066040
    x, kappa, twins, g = res(405), res(128), res(13), res(125)
    c = [0] * 256
    for i in rng.sample(range(256), 49):
        c[i] = rng.choice((-1, 1))
    o, chi, shifts = rng.getrandbits(13), rng.getrandbits(13), [rng.getrandbits(17) for _ in range(2)]
    matrix = [[rng.randrange(-2**22, 2**22) for _ in range(257)] for _ in range(257)]
    rows, z = [[rng.randrange(-2, 3) for _ in range(291)] for _ in range(96)], res(96)
    a, u, (radius, pad, psi, psi1, psi2), roots = x[:257], x[257:259], x[259:264], x[264:291]
    wraps, carry, y = x[291:293], x[308], x[309:]
    e = [1 - sum(x[293:308])] + x[293:308]
    kc = ring([kappa[0]] + kappa[1:] + [0] + [-v for v in kappa[:0:-1]], c)
    f, k = ring(kc, [c[0]] + [-v for v in c[:0:-1]]), kc + [pad]
    r = [u[t] + shifts[t] - 2**17 * wraps[t] for t in range(2)]
    most = [dot(e, [m - 1 for m in M1]), dot(e, [m - 1 for m in M2]), dot(e, ENDS)]
    beta = [1 - b if chi >> l & 1 else b for l, b in enumerate(twins)]
    eta0 = 2**25 * (o + sum(b << l for l, b in enumerate(beta)) - 2**13 * carry - 2**12) + half
    centre = [0] * 257 + [2**16, 2**16, 2**16, 0, 0, 2**16, 2**18] + [0] * 27
    gaps = [y[t] + dot(rows[t], [v - m for v, m in zip(x, centre)]) - z[t] for t in range(96)]
    g1, g31, g32, g4, g5, g6, g7, g7r, g8, g9 = g[:10]
    flags = e + wraps + [carry]
    ok = [dot(k, [row[j] for row in matrix]) for j in range(257)]
    signed = [g1, -g31, -g32, -g4, g5, -g6, -g7r, -g8, -g9]
    xy = dot(a, [4 * g1 * v + g7 * w for v, w in zip(a, ok)]) + 4 * (g5 + g6) * (kappa[0] * f[0] + 2 * dot(kappa[1:], f[1:128]) + pad * pad)
    xy += sum(signed[i // 3] * v * v * (-1 if i // 3 == turned else 1) for i, v in enumerate(roots)) + sum(w * v * v for w, v in zip(g[10:], flags))
    xy += 4 * g31 * r[0] * (most[0] - r[0]) + 4 * g32 * r[1] * (most[1] - r[1])
    xy += radius * (4 * g4 * (most[2] - radius) + 4 * (g9 - g8) * psi) + 4 * g7r * psi1 * (2**17 - 1 - psi1)
    zz = g1 * (4 * 8200**2 + 1) - g31 - g32 - g4 - g7r + g5 * (4 * bt * bt + 1) + g6 * (4 * bt * bt - 8 * pad - 1)
    zz += g7 * (2**36 * psi + 2**19 * psi1 + psi2 - 2**35) + g8 * (4 * eta0 - 4 * theta - 1) - g9 * (4 * eta0 + 4 * theta + 1)
    zz += dot(g[10:29], flags) - dot(g[29:], gaps)
    eta, kk = eta0 + radius * psi, dot(k, k)
    ranges = [8200**2 - dot(a, a), r[0] * (most[0] - r[0]), r[1] * (most[1] - r[1]), radius * (most[2] - radius), bt * bt - kk,
              2 * pad - bt * bt + kk, psi1 * (2**17 - 1 - psi1), theta - eta, theta + eta]
    want = -sum(w * (4 * v + 1 - dot(roots[3 * i:3 * i + 3], roots[3 * i:3 * i + 3])) for i, (w, v) in enumerate(zip(signed, ranges)))
    want += g7 * (dot(k, [dot(row, a) for row in matrix]) + 2**35 - 2**36 * psi - 2**19 * psi1 - psi2)
    want += sum(w * (v * v - v) for w, v in zip(g[10:], flags)) + dot(g[29:], gaps)
    return (xy - zz - want) % P


check("section 7: <X, Y> - Z is the weighted sum of the 125 equations, on 437 positions; control, each of nine signs turned",
      all(block_claim(None) == 0 for _ in range(3)) and all(block_claim(i) for i in range(9)) and 257 + 129 + 27 + 19 + 2 + 3 == 437)


def link_claim(m, turned):
    h = (m + 1).bit_length() - 1
    b, nu, halves, kappa, y, z = res(m), res(160), res(160 * h), res(128), res(96), res(96)
    tests, pi = [[rng.getrandbits(1) for _ in range(m)] for _ in range(160)], [rng.getrandbits(1) for _ in range(160)]
    rows = [[rng.randrange(-2, 3) for _ in range(128)] for _ in range(96)]
    e = b + nu + halves
    g, g1, g2 = res(len(e)), res(160), res(96)
    parity = [nu[t] + dot(tests[t], b) - pi[t] - 2 * sum(v << u for u, v in enumerate(halves[t * h:(t + 1) * h])) for t in range(160)]
    gaps = [y[t] + dot(rows[t], kappa) - z[t] for t in range(96)]
    zz = dot(g, e) - turned * dot(g1, parity) - dot(g2, gaps)
    return (dot(e, [w * v for w, v in zip(g, e)]) - zz - sum(w * (v * v - v) for w, v in zip(g, e)) - dot(g1, parity) - dot(g2, gaps)) % P


check("section 8: the same for the link; control, one sign turned", link_claim(65, 1) == 0 and link_claim(65, -1) != 0)

print("6. Two programs for Matrix")
wrap = lambda x, n: (x + (1 << n - 1)) % (1 << n) - (1 << n - 1)


quot = lambda a, b: abs(a) // b * (1 if a >= 0 else -1)
narrow = lambda a, b: wrap(a, 32) * wrap(b, 32)


def short(x):
    """The vector w and the sign s of a kept x at 28 bits, by Expand and line 1 of Rounded."""
    r, s = (isqrt(4 * dot(x, x)) + 1) // 2, 1 if x[0] >= 0 else -1
    return [(x[0] + s * r + 4) >> 3] + [(v + 4) >> 3 for v in x[1:]], s


def printed(kept, j, cut=quot):
    """Column j by line 2 of Rounded, in integers."""
    y = [0] * 257
    y[j] = -kept[j][1] * 2**40
    for t in range(j, -1, -1):
        w = kept[t][0]
        a = cut(2 * dot(w, y[t:]) << 20, dot(w, w))
        y[t:] = [v - ((a * u + 2**19) >> 20) for u, v in zip(w, y[t:])]
    return y


def coded(kept, j, parts):
    """Column j by column, reflect and reflect_in_parts of attempt.rs, in words that wrap."""
    w = [[0] * t + x for t, (x, _) in enumerate(kept)]
    y = [0] * 257
    y[j] = -2**40 if w[j][j] >= 0 else 2**40
    inner = w[j][j] * y[j]
    for t in range(j, -1, -1):
        a, own, after = wrap(quot(wrap(inner << 21, 128), dot(w[t], w[t])), 64), w[t], w[max(t - 1, 0)]
        high, low, above, below, inner = a >> 20, a & (2**20 - 1), 0, 0, 0
        for i in range(t, 257):
            if parts:
                part = (narrow(low, own[i]) + 2**60 + 2**19) % 2**64 >> 20
                y[i] = wrap(y[i] - narrow(high, own[i]) - part + 2**40, 64)
                above = wrap(above + narrow(y[i] % 2**64 >> 20, after[i]), 64)
                below = wrap(below + narrow(y[i] & (2**20 - 1), after[i]), 64)
            else:
                y[i] = wrap(y[i] - (wrap(a * own[i] + 2**19, 64) >> 20), 64)
                inner = wrap(inner + after[i] * y[i], 128)
        if parts:
            inner = (above << 20) + below
    return y


def vectors(size, first=None):
    """Kept vectors of lengths 257 down to 1 at 28 bits, with entries of a size or normal ones, and their squared norms.
    first = (t, goal) gives vector t entries of about one size, such that the first entry of w_t is goal."""
    out = []
    for t in range(257):
        m = 257 - t
        x = [rng.choice((-1, 1)) * size for _ in range(m)]
        while 4 * dot(x, x) < m << 56:
            x = [round(max(-7.06, min(7.06, rng.gauss(0, 1))) * 2**28) for _ in range(m)]
        if first and t == first[0]:
            signs = [1 if first[1] > 0 else -1] + [rng.choice((-1, 1)) for _ in range(m - 1)]
            near = 8 * abs(first[1]) * 2**40 // (2**40 + isqrt(m << 80))
            x = next(z for d in range(-99, 100) for z in [[signs[0] * (near + d)] + [v * near for v in signs[1:]]] if short(z)[0][0] == first[1])
        out.append(x)
    return [short(x) for x in out], sum(dot(x, x) for x in out) >> 56


shifted = lambda y: [(v + 2**17) >> 18 for v in y]
same = lambda kept, parts, columns: all(coded(kept, j, parts) == printed(kept, j) for j in columns)
sets = [vectors(size)[0] for size in (0, 2**27, 7064 * 2**28 // 1000)]
check("the wide program gives the printed columns on normal, least and largest vectors, and the narrow one on the first two kinds; "
      "control, a quotient that is cut downward gives other columns",
      all(same(kept, False, (0, 3, 128, 256)) for kept in sets) and all(same(kept, True, (0, 3, 128, 256)) for kept in sets[:2])
      and printed(sets[0], 256) != printed(sets[0], 256, lambda a, b: a // b))
edge = {(t, goal): vectors(0, (t, goal)) for t in (0, 100, 160) for goal in (2**31 - 1, -2**31, 2**31, -2**31 - 1)}
check("one first entry at 2^31 - 1 or -2^31, for t = 0, 100 and 160: both programs give the printed columns",
      all(same(kept, parts, (t, 256)) for (t, goal), (kept, _) in edge.items() if -2**31 <= goal < 2**31 for parts in (False, True)))
check(f"control: at 2^31 or -2^31 - 1 the narrow program departs, also after the shift by 18, the wide one does not, "
      f"and at squared norms of at most {max(n for _, n in edge.values()):,} the rotation is not void",
      all(same(kept, False, (t, 256)) and shifted(coded(kept, 256, True)) != shifted(printed(kept, 256)) and norms < 37600
          for (t, goal), (kept, norms) in edge.items() if not -2**31 <= goal < 2**31))
top, eps = Fr(7065, 1000), Fr(1, 2**48)
step = top * Fr(122, 10) * eps + eps + Fr(3, 2) * (Fr(1, 2**49) + Fr(1, 2**29))
least = (64 - top - Fr(9, 2**29)) ** 2
check(f"a first entry past 32 bits needs a squared norm over {float(least):.2f}, so 65 entries or more; a pair departs from -2 ln U by under 2^-24",
      least > 3241 + 129 * Fr(1, 2**24) and 64 * top**2 < 3241 and 100 * eps + 2 * top * step + step**2 < Fr(1, 2**24))
tail = (129 * ln(Fr(3241, 258))[1] - Fr(3241 - 258, 2) + Fr(130, 2**36)) / LN2[1]
miss = (Fr(65, 8) + Fr(1, 2**18)) / LN2[0] - 32 + Fr(64, 2**35)
check(f"129 pairs pass this with chance 2^{float(tail):.2f}; a try of 65 entries is dropped with chance 2^{float(miss):.1f}; "
      f"193 vectors give 2^{float(tail + ln(Fr(386))[1] / LN2[0]):.2f}, and 2^560 names 2^{float(tail + ln(Fr(386))[1] / LN2[0] + 560):.2f}",
      tail < Fr(-16807, 10) and miss < -1 and Fr(1, 4) < LN2[0] - Fr(1, 2**34) and tail + ln(Fr(386))[1] / LN2[0] < -1672)

print("7. Terms in calls")
for name, b0 in (("a block", 2**24), ("the link", 1100000)):
    guess = Fr(2**13, (46 * b0 + 1) ** 95 * 2 * b0)
    check(f"the masks of the dropped draws of a proof for {name}, given the rows that fail: 2^-{bits(guess):.0f} for a call", guess < Fr(1, 2**2400))
used = Fr(1, 5**96) + sum(Fr(1, 2**e) for e in (235, 239, 256, 256, 256, 256, 384, 384, 400, 439, 2000))
term, added = Fr(11486, 10**4) / 2**223, sum(Fr(1, 2**e) for e in (320, 424, 1112))
check(f"the term 2^-222.8 leaves 2^-{bits(term - used):.2f} beside the parts that Game 4 charges, and the first hops take 2^-{bits(added):.2f}; "
      "control, 95 rows leave nothing", Fr(11486, 10**4) ** 5 < 2 and term - used > Fr(1, 2**227) > added and Fr(1, 5**95) > 2 * term)
raise SystemExit(bool(failed))
