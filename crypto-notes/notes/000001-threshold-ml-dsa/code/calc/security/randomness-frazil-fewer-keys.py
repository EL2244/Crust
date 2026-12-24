"""Frazil at 5 of 7: six lasting ML-KEM seeds, read beside a record, give the key although all holders prepare (security/randomness-seeds.md).

Run: python3 randomness-frazil-fewer-keys.py   (about three minutes)
On slots a packed place has no pad, and covers hide it. The keys of covers come from the set-up as seeds do, and holder 6 makes none.
Models: the set-up with its keys for covers and bundles (sections 7 and 9 of specs/seed-engine.md, section 1 of specs/serac.md), steps 1
and 2 of key generation, and in a batch of one attempt the squares of the lifts, the replies of the kept bits and the product of nonce and
key under its mask (sections 3 and 4 of specs/frazil.md). The coordinator asks for batches of one attempt and no kit, which fill
one slot of three. Batches that fill more slots are not played.
Nobody is corrupt, and no message is signed. ML-KEM, hashes and streams are ideal, magnitudes are rounded normals, and all other places
are left out. Controls: arcs that hold the unread holder, where an unknown pad leaves noise, one batch fewer, which leaves this solver short of equations, and an unread holder who makes
keys of covers. The last shows that this route fails, and part 1 counts what the bundles still show.
"""
from itertools import combinations
from math import prod

from numba import njit

from _mldsa65 import *
from _seed_setup import *


def crews(n, f, slots):
    count = (n - f - 1) // (slots - 1)
    groups = [[j for j in range(f + count * (slots - 1) + 1) if j % count == g] for g in range(count)]
    return sorted({tuple(sorted(A + (x,))) for g in groups for A in combinations(g, slots) for x in range(n) if x not in A})


def rank16(rows):
    rows, r = [list(v) for v in rows], 0
    for c in range(len(rows[0]) if rows else 0):
        p = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if p is not None:
            rows[r], rows[p] = rows[p], rows[r]
            rows[r + 1:] = [[x ^ int(MUL[over(v[c], rows[r][c]), y]) for x, y in zip(v, rows[r])] for v in rows[r + 1:]]
            r += 1
    return r


print("1. N = 3f + 1 on f + 1 slots, one filled. With all seeds read but that of holder 0, 1, ...: equations that a bundle leaves on an open product, and on a masked one")
for n, f in ((4, 1), (7, 2), (10, 3)):
    slots, row = [0] + [n + s for s in range(1, f + 1)], []
    for m in range(n):
        shut = [[product([(j + 1) ^ a for a in slots] + [(j + 1) ^ (l + 1) for l in range(n) if l not in B]) for j in range(n)]
                for B in crews(n, f, f + 1) if makers(n, [j for j in range(n) if j not in B])[0] == m]
        masks = [[product([phi(U, j)] + [(j + 1) ^ a for a in slots[1:]]) for j in range(n)] for U in combinations(range(n), f) if makers(n, U)[0] == m]
        row.append(f"{2 * f - rank16(shut)} and {2 * f + 1 - rank16(shut + masks)}")
    print(f"   N = {n}: " + "; ".join(row))

# Key generation, step 1: an arc of five keeps a^2 and opens a^3 on one piece in seven of the trits, modulo P and under pads.
SETS = list(combinations(range(7), 2))
P = 60392640 * Q + 1
inv = lambda x: pow(int(x), -1, P)
trit = lambda a: ((a * inv(c := pow(a**3, 112470112651307, P)) - a * a * inv(c * c)) * inv(142677775827555) + 1) % P - 1
at_zero = lambda arc, j: prod((l + 1) * inv(l - j) for l in arc if l != j) % P


def coefficients(xs, ys):
    out = [0] * len(xs)
    for x, y in zip(xs, ys):
        basis = [y * inv(prod(x - w for w in xs if w != x))]
        for w in xs:
            basis = basis if w == x else [(lo - w * hi) % P for lo, hi in zip([0] + basis, basis + [0])]
        out = [a + b for a, b in zip(out, basis)]
    return [a % P for a in out]


def piece(first, read):
    """The lanes of one piece, and the trits that the reader gets right from pair keys alone. Points of degree 2 stand for the sums of pieces."""
    rng, lanes = np.random.default_rng(first), 5632 * (first + 1) // 7 - 5632 * first // 7
    d, pairs, _, sent = set_up(7, SETS, rng)
    arc = sorted((first + i) % 7 for i in range(5))
    pads = lambda keys, j, r: sum((1 if j < l else -1) * draw(keys.get((min(j, l), max(j, l))), r, lanes, P).astype(object) for l in arc if l != j)
    a, mu = rng.integers(0, P, (2, 3, lanes)).astype(object)
    value = lambda w, j: (w[0] + w[1] * (j + 1) + w[2] * (j + 1)**2) % P
    kept = {j: (at_zero(arc, j) * (value(a, j)**2 - value(mu, j)) + pads(pairs, j, 1)) % P for j in arc}
    e = sum(kept.values()) % P
    opened = {j: (at_zero(arc, j) * value(a, j) * (value(mu, j) + e) + pads(pairs, j, 2)) % P for j in arc}
    mine, right = rebuild(7, SETS, {j: d[j] for j in read}, sent)[0], 0
    u, v = ([(m[j] - pads(mine, j, r)) * inv(at_zero(arc, j)) % P for j in arc] for m, r in ((kept, 1), (opened, 2)))
    for l in range(lanes):  # U = a^2 - mu and V = a (mu + e) as polynomials, whose top coefficients give a
        U, V = (coefficients([j + 1 for j in arc], [w[l] for w in m]) for m in (u, v))
        alpha, beta = (U[2] - U[3]**2 * inv(4 * U[4])) * inv(2 * U[4]), V[4] * inv(2 * U[4])
        top = (V[3] - 2 * beta * U[3]) * inv(alpha * U[3] - U[1])
        right += trit((alpha * top + beta) % P) == trit(a[0][l])
    return lanes, right


print("2. Key generation: trits of a piece that show")
for first in range(7):
    lanes, right = piece(first, [(first + i) % 7 for i in range(5)])
    report("event", f"the arc from holder {first}, with its five seeds: {right} of {lanes} right", right == lanes)
for first in (2, 6):
    lanes, right = piece(first, range(6))
    report("control", f"the arc from holder {first}, with all seeds but that of its member 6: {right} of {lanes} right", right == lanes)

# Batches. Points lie in the Galois ring modulo 2^17 over GF(16), as four coordinates.
MOD, ONE = 1 << 17, np.array([1, 0, 0, 0])
element = lambda v: np.array([v >> i & 1 for i in range(4)])
low = lambda v: (v[..., 0] & 1) | (v[..., 1] & 1) << 1 | (v[..., 2] & 1) << 2 | (v[..., 3] & 1) << 3


def gmul(a, b):
    p = [sum(a[..., i] * b[..., k - i] for i in range(max(0, k - 3), min(k, 3) + 1)) for k in range(7)]
    for d in (6, 5, 4):
        p[d - 3], p[d - 4] = p[d - 3] - p[d], p[d - 4] - p[d]
    return np.stack(p[:4], -1) % MOD


def ginv(a):
    x = reduce(gmul, [a] * 14)
    for _ in range(5):
        x = gmul(x, 2 * ONE - gmul(a, x))
    return x


gprod = lambda xs: reduce(gmul, xs, ONE)
PT, SLOT, CREWS = [element(j + 1) for j in range(7)], [element(0), element(8), element(9)], crews(7, 2, 3)
lack = lambda B: tuple(j for j in range(7) if j not in B)
PHI = {U: [gprod([gmul(PT[j] - PT[u], ginv(-PT[u])) for u in U]) for j in range(7)] for U in SETS}
FIRST = [gprod([gmul(PT[j] - a, ginv(-a)) for a in SLOT[1:]]) for j in range(7)]
ZERO = {lack(B): [gprod([PT[j] - a for a in SLOT] + [PT[j] - PT[l] for l in lack(B)]) for j in range(7)] for B in CREWS}
points = lambda pieces: np.stack([sum(x[:, None] * PHI[U][j] for U, x in pieces.items()) % MOD for j in range(7)])
lay = lambda x: sum(gmul(part, element(1 << b)) for b, part in enumerate(np.split(x, 4, 1))) % MOD  # lane b P + i joins point i
cover = lambda keys, label, n, m: sum(np.stack([gmul(w, z) for z in ZERO[U]]) for U, k in keys.items() for w in [draw(k, label, (n, 4), 1 << m)])
send = lambda x, keys, label, m: (np.stack([gmul(p, w) for p, w in zip(lay(x), FIRST)]) + cover(keys, label, x.shape[1] // 4, m)) % (1 << m)
strip = lambda y, keys, label, m: np.stack([gmul(p, ginv(w)) for p, w in zip(y - cover(keys, label, y.shape[1], m), FIRST)]) % (1 << m)
LIFTS = [(0, i, 17 - i % 4, 1280) for i in range(5)] + [(1, i, 16 - i % 5, 1536) for i in range(6)]  # part, bit (the last is the sign), ring, lanes
RINGS = range(17, 11, -1)


@njit
def star(x, s):
    """The sum of x_l(X) s_l(1/X) modulo X^256 + 1, at one holder."""
    out = np.zeros((256, 7), np.int64)
    for at in range(len(s)):
        l, t = at // 256, at % 256
        for k in range(256):
            sign = 1 if k + t < 256 else -1
            for a in range(4):
                for b in range(4):
                    out[k, a + b] += sign * x[256 * l + (k + t) % 256, a] * s[at, b]
    for d in (6, 5, 4):
        out[:, d - 3] -= out[:, d]
        out[:, d - 4] -= out[:, d]
    return out[:, :4] % 131072


def nonce(rho, squares, replies):
    """The points of (x1, 2 x2), from those of the lifts and public values."""
    parts = [0, 0]
    for (a, i, m, lanes), r, th, e in zip(LIFTS, rho, squares, replies):
        root, inverse_ = 0 * th, 0 * th - 1
        for _ in range(m):
            root = (th - root * root) % (1 << m)
        for _ in range(5):
            inverse_ = inverse_ * (2 - (-1 - 2 * root) * inverse_ % MOD) % MOD
        wire = (r - root[:, None] * ONE) % MOD * ((1 - 2 * e) * inverse_ % MOD)[:, None] + e[:, None] * ONE
        parts[a] = (parts[a] + wire % MOD * (1 << i if i < 4 + a else 1 - (1 << 4 + a))) % MOD
    return np.concatenate([parts[0], 2 * parts[1] % MOD], 1)


def left_inverse(M):
    """Three holders and a matrix over GF(16) that turns their values into the three unknown pieces."""
    for J in combinations(range(7), 3):
        A = [[int(v) for v in M[j]] + [int(j == k) for k in J] for j in J]
        if rank16([row[:3] for row in A]) == 3:
            for c in range(3):
                p = next(r for r in range(c, 3) if A[r][c])
                A[c], A[p] = A[p], A[c]
                A[c] = [over(v, A[c][c]) for v in A[c]]
                A = [row if r == c else [v ^ int(MUL[row[c], w]) for v, w in zip(row, A[c])] for r, row in enumerate(A)]
            return J, [row[3:] for row in A]


def basis(k):
    """Interpolation over the first k holders, by coefficients."""
    rows = []
    for j in range(k):
        poly = [ginv(gprod([PT[j] - PT[l] for l in range(k) if l != j]))]
        for l in set(range(k)) - {j}:
            poly = [(lo - gmul(hi, PT[l])) % MOD for lo, hi in zip([0 * ONE] + poly, poly + [0 * ONE])]
        rows.append(poly)
    return rows


B3, B5 = basis(3), basis(5)
coefficient = lambda y, B, c: sum(gmul(y[j], B[j][c]) for j in range(len(B))) % MOD
tops = lambda y: np.stack([coefficient(y, B5, 3), coefficient(y, B5, 4)])


@njit
def equations(x1, x2, p1, p2, MUL):
    """Modulo 2: the two top coefficients of each product, on the unknown pieces of the key, beside a unit matrix. It is brought to reduced form."""
    rows, cols = 512 * len(x1), 3 * 2816
    M, one, where, rank = np.zeros((rows, (cols + rows + 63) // 64), np.uint64), np.uint64(1), -np.ones(cols, np.int64), 0
    for a in range(len(x1)):
        for col in range(cols):
            u, l, t = col // 2816, col % 2816 // 256, col % 256
            for i in range(64):
                c3, c4 = 0, 0
                for b in range(4):
                    k = 256 * l + (64 * b + i + t) % 256
                    c3 ^= MUL[1 << b, MUL[x1[a, k], p2[u]] ^ MUL[x2[a, k], p1[u]]]
                    c4 ^= MUL[1 << b, MUL[x2[a, k], p2[u]]]
                for c in range(4):
                    M[512 * a + 4 * i + c, col >> 6] |= np.uint64(c3 >> c & 1) << np.uint64(col & 63)
                    M[512 * a + 256 + 4 * i + c, col >> 6] |= np.uint64(c4 >> c & 1) << np.uint64(col & 63)
    for r in range(rows):
        M[r, (cols + r) >> 6] |= one << np.uint64((cols + r) & 63)
    for c in range(cols):
        w, bit, p = c >> 6, one << np.uint64(c & 63), rank
        while p < rows and not M[p, w] & bit:
            p += 1
        if p < rows:
            for k in range(M.shape[1]):
                M[p, k], M[rank, k] = M[rank, k], M[p, k]
            for r in range(rows):
                if r != rank and M[r, w] & bit:
                    for k in range(w, M.shape[1]):
                        M[r, k] ^= M[rank, k]
            where[c] = rank
            rank += 1
    return M, where, rank


def play(unread, count):
    rng = np.random.default_rng(unread)
    key = Key(rng)
    d, _, keys, sent = set_up(7, SETS + list(ZERO), rng)
    seeds, covers = ({U: keys[U] for U in sets} for sets in (SETS, ZERO))
    move = {U: draw(k, "move", 2816, 1 << 26) for U, k in seeds.items()}
    moved = np.concatenate([key.s1.ravel(), key.s2.ravel()]) + sum(move.values())  # the reply of step 2 of key generation
    share, record = (moved[:, None] * ONE - points(move)) % MOD, []
    for _ in range(count):
        name = rng.bytes(32)
        pieces = [{U: draw(k, (name, c), lanes, 1 << m) for U, k in seeds.items()} for c, (_, _, m, lanes) in enumerate(LIFTS)]
        rho, value = [points(p) for p in pieces], [sum(p.values()) for p in pieces]
        squares = [(v * v + v) % (1 << m) for v, (_, _, m, _) in zip(value, LIFTS)]
        size, sign = [np.minimum(np.abs(np.rint(rng.normal(0, s, n))), top).astype(np.int64) for s, n, top in ((1.63, 1280, 15), (2.83, 1536, 31))], [value[4] & 1, value[10] & 1]
        replies = [(size[a] >> i ^ sign[a] ^ v) & 1 if i < 4 + a else 0 * v for (a, i, _, _), v in zip(LIFTS, value)]
        bundles = {m: send(np.concatenate([gmul(r, r) + r for r, l in zip(rho, LIFTS) if l[2] == m], 1), covers, (name, 1, m), m) for m in RINGS}
        x, r = nonce(rho, squares, replies), points({U: draw(k, (name, "r"), 256, MOD) for U, k in seeds.items()})
        record.append((name, bundles, squares, replies, send(np.stack([star(x[j], share[j]) for j in range(7)]) - r, covers, (name, 2), 17)))
    assert (coefficient(x, B3, 0)[:1280, 0] == np.where(sign[0], -size[0], size[0]) % MOD).all()

    # From here on: the record, the reply above, the public key and six seeds.
    keys = rebuild(7, SETS + list(ZERO), {j: d[j] for j in range(7) if j != unread}, sent)[1]
    known, mine, lost = {U: keys[U] for U in SETS if U in keys}, {U: keys[U] for U in ZERO if U in keys}, [U for U in SETS if U not in keys]
    small = np.array([[low(PHI[U][j]) for U in lost] for j in range(7)])
    solvers, nonces, seen_tops, fit = (left_inverse(MUL[small, small] ^ small), left_inverse(small)), [], [], 0
    for name, bundles, squares, replies, masked in record:
        rho, good = {}, True
        for m in RINGS:  # each bit of the three unknown pieces in turn, from the lowest
            at = [c for c, l in enumerate(LIFTS) if l[2] == m]
            now = np.concatenate([points({U: draw(k, (name, c), LIFTS[c][3], 1 << m) for U, k in known.items()}) for c in at], 1)
            seen = strip(bundles[m], mine, (name, 1, m), m)
            for k in range(m):
                gap, (J, W) = low((seen - lay(gmul(now, now) + now)) % (1 << m) >> k), solvers[k > 0]
                found = [add([MUL[W[u][c], gap[j]] for c, j in enumerate(J)]) for u in range(3)]
                now = (now + points({U: np.concatenate([v >> b & 1 for b in range(4)]).astype(np.int64) << k for U, v in zip(lost, found)})) % MOD
            good &= not ((seen - lay(gmul(now, now) + now)) % (1 << m)).any()
            rho |= dict(zip(at, np.split(now, np.cumsum([LIFTS[c][3] for c in at])[:-1], 1)))
        nonces.append(nonce([rho[c] for c in range(11)], squares, replies))
        seen_tops.append(tops(strip(masked, mine, (name, 2), 17)))
        fit += good
    half = lambda x: np.concatenate([x[:1280], x[1280:] >> 1])  # the second part carries a factor 2, so its bits come one level later
    x1, x2 = (np.array([low(half(coefficient(x, B3, c))) for x in nonces]) for c in (1, 2))
    p1, p2 = (np.array([low(coefficient(np.array(PHI[U]), B3, c)) for U in lost]) for c in (1, 2))
    M, where, rank = equations(x1, x2, p1, p2, MUL.astype(np.int64))
    undo = np.unpackbits(M[where].view(np.uint8), axis=1, bitorder="little")[:, 3 * 2816:3 * 2816 + len(M)].astype(np.float32)
    pieces = {U: draw(k, "move", 2816, 1 << 26) for U, k in known.items()} | {U: np.zeros(2816, np.int64) for U in lost}
    for k in range(4):
        guess = (moved[:, None] * ONE - points(pieces)) % MOD
        gap = np.array([tops(lay(np.stack([star(x[j], guess[j]) for j in range(7)]))) - top for x, top in zip(nonces, seen_tops)]) % MOD
        bit = ((undo @ (gap.ravel() >> k & 1).astype(np.float32)).astype(np.int64) & 1).reshape(3, 2816)
        for U, b in zip(lost, bit):
            pieces[U] = pieces[U] + np.concatenate([b[:1280] << k, b[1280:] << k >> 1])
    s1 = ((moved - sum(pieces.values()) + 8) % 16 - 8)[:1280].reshape(L, N)
    return f"{len(mine)} of {len(ZERO)} keys of covers, {fit} nonces read" + f", rank {rank} of 8448" * (fit == count), bool((s1 == key.s1).all()) and forges(key.pk, s1, rng)


print("3. Batches of one attempt and no kit")
for kind, unread, count in (("event", 6, 17), ("control", 6, 16), ("control", 3, 17)):
    text, got = play(unread, count)
    report(kind, f"{count} batches, all seeds but that of holder {unread}: {text}" + ": key and forgery" * (kind == "event"), got)
