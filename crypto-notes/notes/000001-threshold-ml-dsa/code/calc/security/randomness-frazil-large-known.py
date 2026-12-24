"""What a known source shows in Frazil for large groups if the own key of a batch reads fresh bytes alone (proofs/frazil-large-resets.md, section 5).

Run:  python3 randomness-frazil-large-known.py   (about two minutes; it reads large-engine/src/points.rs and needs numpy)

Part 1 counts the columns that a dealer fills from its own key. Parts 2 and 3 deal one group of a pool among seven holders by the frames and the mix of the
specification, over GR(2^64, 8), and read one message on a known own key. Part 4 is a model on values, from the top bits of a kit to s_2. Streams are draws of
a generator, and each play has a control.
"""
import random
import re
from itertools import product
from math import ceil, log2
from pathlib import Path

import numpy as np

say = lambda good, text: print(("ok   " if good else "FAIL ") + text)
src = (Path(__file__).resolve().parents[2] / "large-engine" / "src" / "points.rs").read_text()
table = lambda name: [[int(x, 16) for x in re.findall(r"0x[0-9a-f]+", row)] for row in src.split("pub const " + name)[1].split("];")[0].split("],")[:4]]
IN, OUT = [r[-8:] for r in table("IN")], [r[-8:] for r in table("OUT")]
MOD, q = 2 ** 64, 8380417
rng = random.Random(1)


def mul(a, b, m=MOD):
    """The product in GR(m, 8), modulo z^8 + z^4 + z^3 + z + 1."""
    c = [0] * 15
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                c[i + j] += x * y
    for k in range(14, 7, -1):
        for d in (4, 3, 1, 0):
            c[k - 8 + d] -= c[k]
    return [x % m for x in c[:8]]


add = lambda a, b: [(x + y) % MOD for x, y in zip(a, b)]
sub = lambda a, b: [(x - y) % MOD for x, y in zip(a, b)]
scale = lambda k, a: [k * x % MOD for x in a]
digits = lambda n: [n >> c & 1 for c in range(8)]
byte = lambda a: sum((x & 1) << c for c, x in enumerate(a))
ONE, ZERO = digits(1), [0] * 8
TIMES = [[byte(mul(digits(a), digits(b), 2)) for b in range(256)] for a in range(256)]
INV = [0] + [TIMES[a].index(1) for a in range(1, 256)]
into = lambda v: [sum(v[b] * IN[b][c] for b in range(4)) % MOD for c in range(8)]
out = lambda a: [sum(OUT[b][c] * a[c] for c in range(8)) % MOD for b in range(4)]
total = lambda xs: [sum(c) % MOD for c in zip(*xs)]


def inverse(a):
    x = digits(INV[byte(a)])
    for _ in range(6):
        x = mul(x, sub(scale(2, ONE), mul(a, x)))
    return x


def weights(nodes, at):
    """The Lagrange weights of the nodes at a point."""
    res = []
    for i, n in enumerate(nodes):
        up, down = ONE, ONE
        for k, o in enumerate(nodes):
            if k != i:
                up, down = mul(up, sub(digits(at), digits(o))), mul(down, sub(digits(n), digits(o)))
        res.append(mul(up, inverse(down)))
    return res


print("1. Own columns")
KER = {x for x in range(256) if not any(v & 1 for v in out(digits(x)))}


def own(others, base, k):
    """The dimension of the c with out(L_{p,s} c) = 0 in all k slots, where the other preparers have these numbers."""
    at = []
    for s in range(k):
        v = 1
        for l in others:
            v = TIMES[v][s ^ (base + l)]
        at.append(v)
    return int(log2(1 + sum(all(TIMES[c][v] in KER for v in at) for c in range(1, 256))))


ROWS = [(5, 7, 2, 2), (9, 13, 4, 3), (17, 25, 8, 5), (34, 50, 16, 9), (67, 100, 33, 17)]
for T, N, f, k in ROWS:
    d = {p: own([l for l in range(N) if l != p], k, k) for p in range(N)}
    two = 0
    for p in range(N):
        part = [l for l in range(N) if l != p and (k + l) ^ 1 != k + p and 0 <= ((k + l) ^ 1) - k < N]
        two += len(part) + 1 >= max(T, 2 * f + 3) and own(part, k, 2) == 4
    print("  %d of %d: holder and own columns on the whole list: %s; holders with four on some part with two slots: %d; N - f - f' = %d, T - 2f = %d"
          % (T, N, {p: x for p, x in d.items() if x} or "none", two, N - 2 * f - k + 1, T - 2 * f))

M, F, K = 7, 2, 2
point = lambda j: K + j
L = [weights([point(j) for j in range(M)], s) for s in range(K)]          # L[s][j]
draw = lambda: [rng.getrandbits(64) for _ in range(8)]


def solve(rows, rhs):
    """A square system over Z_(2^64) that is invertible modulo 2."""
    a = [r[:] + [y] for r, y in zip(rows, rhs)]
    for i in range(len(a)):
        p = next(r for r in range(i, len(a)) if a[r][i] & 1)
        a[i], a[p] = a[p], a[i]
        a[i] = scale(pow(a[i][i], -1, MOD), a[i])
        for r in range(len(a)):
            if r != i and a[r][i]:
                a[r] = sub(a[r], scale(a[r][i], a[i]))
    return [r[-1] for r in a]


def extra(columns):
    """The first columns whose rows are independent modulo 2."""
    base, taken = [], []
    for name, row in columns:
        v = sum((x & 1) << u for u, x in enumerate(row))
        for b in base:
            v = min(v, v ^ b)
        if v:
            base.append(v)
            taken.append((name, row))
    return taken


def through(free, j):
    """Weights at holder j of the slots and of the free holders."""
    return weights(list(range(K)) + [point(l) for l in free], point(j))


def frame(p, kind):
    """For dealer p: the free holders, the slots of each unknown, and the extra columns."""
    circle = [(p + 1 + i) % M for i in range(M)]
    if kind == "gate":
        free, unknowns = circle[:F], [[into(out(mul(L[s][p], digits(1 << c)))) for s in range(K)] for c in range(8)]
    else:
        one = [sub(digits(1 << c), into(out(digits(1 << c)))) for c in (1, 2, 4, 5)]
        free, unknowns = circle[:M - K], [[x if t == s else ZERO for t in range(K)] for s in range(K) for x in one]
    columns = []
    for j in circle[len(free):]:
        w = through(free, j)
        values = [total([mul(w[s], u[s]) for s in range(K)]) for u in unknowns]
        if kind == "gate" and j == p:
            values = [digits(1 << c) for c in range(8)]
        columns += [((j, c), [v[c] for v in values]) for c in range(8)]
    return free, unknowns, extra(columns)


FRAMES = {(p, kind): frame(p, kind) for p in range(M) for kind in ("gate", "zero")}


def deal(p, kind):
    """One word. It gives the drafts of the cover, the own stream and the true cover."""
    free, unknowns, taken = FRAMES[p, kind]
    stream, cover = [draw() for _ in range(M)], [draw() for _ in range(M)]
    if kind == "gate":
        fixed = [into(out(total([mul(L[s][j], cover[j]) for j in range(M) if j != p]))) for s in range(K)]
        mine = cover[p]
    else:
        fixed, mine, cover = [ZERO] * K, stream[p], stream
    part = lambda j, slots: total([mul(w, x) for w, x in zip(through(free, j), slots + [stream[l] for l in free])])
    rhs = [(mine[c] if kind == "gate" and j == p else stream[j][c] - part(j, fixed)[c]) % MOD for (j, c), _ in taken]
    u = solve([row for _, row in taken], rhs)
    if kind == "gate":
        word = cover[:p] + [u] + cover[p + 1:]
    else:
        slots = [total([scale(x, v[s]) for x, v in zip(u, unknowns)]) for s in range(K)]
        word = [stream[j] if j in free else part(j, slots) for j in range(M)]
        assert all(not any(out(total([mul(L[s][j], word[j]) for j in range(M)]))) for s in range(K))
    return cover[:p] + [word[p]] + cover[p + 1:], mine


def mix(first, kind):
    """One group of a pool with five rows: the drafts of row i, word t at each holder, beside all that was dealt."""
    rank = [(first + i) % M for i in range(M)]
    words = {p: [deal(p, kind) for _ in range(8)] for p in rank}
    V = [[[digits(TIMES[INV[i ^ (M - F + J)]][1 << t]) for t in range(8)] for J in range(F)] for i in range(M - F)]
    tail = lambda i, t, j: total([scale(V[i][J][u][t], words[rank[M - F + J]][u][0][j]) for J in range(F) for u in range(8)])
    return rank, words, tail


def wire(values):
    """A packed wire with these eight values and drawn points at the holders 2 and 3."""
    at = [draw(), draw()]
    slots = [into(values[4 * s:4 * s + 4]) for s in range(K)]
    return lambda j: total([mul(w, x) for w, x in zip(through(C, j), slots + at)]), at


def public(values):
    slots = [into(values[4 * s:4 * s + 4]) for s in range(K)]
    return lambda j: total([mul(w, x) for w, x in zip(through([0, 1], j), slots + [ZERO, ZERO])])


P, C = 6, [2, 3]
cols = {kind: [c for (j, c), _ in FRAMES[P, kind][2] if j == P] for kind in ("gate", "zero")}
say([sum(j == p for (j, c), _ in FRAMES[p, kind][2]) for p in range(M) for kind in ("gate", "zero")] == [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 4, 4],
    "among seven the frames of gates and zero covers take these columns")

print("2. The gate that keeps s + 4 in key generation, at holder 6 beside the cheaters 2 and 3")
W = 352
G = ceil(W / 40)
print("  the pool has %d words in %d rows, so the row of holder 6 holds %d wires, or %d of 2816 coefficients" % (W, ceil(W / (8 * G)), 8 * G, 64 * G))
at_p = through(C, P)


def search(coef, target):
    """All vectors of 32 bits with sum(bit * coef) = target modulo 2^64, digit by digit. Bit 8 i + v has the factor 2^i."""
    found = [(0, [0] * 4)]
    for d in range(64):
        if d < 4:
            sums = [(x << 8 * d, [sum(coef[8 * d + v][c] for v in range(8) if x >> v & 1) for c in range(4)]) for x in range(256)]
            found = [(a | b, [s + t for s, t in zip(u, v)]) for a, u in found for b, v in sums if all((s + t - y) >> d & 1 == 0 for s, t, y in zip(u, v, target))]
        else:
            found = [(a, u) for a, u in found if all((s - y) >> d & 1 == 0 for s, y in zip(u, target))]
    return [[sum((a >> 8 * i + v & 1) << i for i in range(4)) for v in range(8)] for a, _ in found]


rank, words, tail = mix(4, "gate")
got, control = 0, 0
for t in range(8):
    s4, form, base, coef = [rng.randrange(9) for _ in range(8)], ZERO, ZERO, []
    for i in range(4):
        m = 2 ** (64 - i)
        rho = draw()
        root = [(-1 - r if x >> i & 1 else r) % m for r, x in zip(rho, s4)]
        (w, at), iota = wire(rho), public([pow(-1 - 2 * r, -1, m) for r in root])(P)
        form = add(form, mul(iota, scale(2 ** i, sub(w(P), public(root)(P)))))
        zero = total([mul(a, x) for a, x in zip(at_p, [into(root[:4]), into(root[4:])] + at)])
        base = add(base, mul(iota, scale(2 ** i, sub(zero, public(root)(P)))))
        coef += [mul(iota, scale(2 ** i * (-1 - 2 * root[v]), mul(at_p[v // 4], IN[v % 4]))) for v in range(8)]
    message = sub(form, add(words[P][t][0][P], tail(2, t, P)))
    for mine, right in ((words[P][t][1], True), (draw(), False)):
        seen = sub(add(add(message, mine), tail(2, t, P)), base)
        fit = search([[x[c] for c in cols["gate"]] for x in coef], [seen[c] for c in cols["gate"]])
        got, control = got + (right and fit == [s4]), control + (not right and len(fit))
say(rank[2] == P and rank[5:] == C and got == 8 and control == 0, "all eight coefficients of %d of 8 wires; on other bytes %d vectors fit" % (got, control))

print("3. The squares of a batch of kits")
for sets in (1, 3):
    G = ceil(99 * sets / 40)
    inside = [i for i in range(64) if 16 * G <= i * sets and (i + 1) * sets <= 24 * G]
    print("  %d kits: %d rows, and row 2 holds the bits %d to %d of the mask" % (8 * sets, ceil(99 * sets / (8 * G)), inside[0], inside[-1]))
rank, words, tail = mix(4, "zero")
WIRES, shown, control = 24, {}, 0
for i in range(48, 64):
    m, t, shown[i] = 2 ** (64 - i), i % 8, 0
    for run in range(WIRES):
        rho = draw()
        root = [(-1 - r if r & 1 else r) % m for r in rho]
        w, at = wire(rho)
        message = sub(add(mul(w(P), w(P)), w(P)), add(words[P][t][0][P], tail(2, t, P)))
        parts = [[mul(at_p[v // 4], scale(x, IN[v % 4])) for x in (root[v], -1 - root[v])] for v in range(8)]
        known = total([mul(a, y) for a, y in zip(at_p[K:], at)])
        values = {}
        for bits in product((0, 1), repeat=8):
            x = total([known] + [parts[v][bits[v]] for v in range(8)])
            values[bits] = add(mul(x, x), x)
        for mine, right in ((words[P][t][1], True), (draw(), False)):
            seen = add(add(message, mine), tail(2, t, P))
            fit = [bits for bits, x in values.items() if all((x[c] - seen[c]) % m == 0 for c in cols["zero"])]
            if right:
                assert tuple(r & 1 for r in rho) in fit
                shown[i] += len(fit) == 1
            elif i <= 58:
                control += len(fit)
print("  wires of %d on which one vector of eight bits fits, by weight:" % WIRES, shown)
say(all(shown[i] == WIRES for i in range(48, 60)) and shown[60] >= WIRES - 1 and shown[61] >= WIRES * 3 // 4 and control == 0,
    "the bits 48 to 60 show, and bit 61 on most wires; on another own key no vector fits at the bits 48 to 58")

print("4. From the number less the bits 48 to 61 of its mask to s_2, on values; the coordinator lists only kits whose bit 61 has shown")
g = np.random.default_rng(2)
D1, D2, V1, V2, CIRCLE = 516 * q / 2 ** 17, 43 * q / 2 ** 16, 8 / 3, 8.0, 1.490
LEVEL = 9.13 * 3140 / (V1 ** .5 * D1)
turn = np.exp(1j * np.pi * np.arange(256) / 256)
fwd = lambda a: np.fft.fft(a * turn, axis=-1)
back = lambda a: (np.fft.ifft(a, axis=-1) / turn).real


def gauss(v, top, shape):
    x = np.arange(-top, top + 1)
    return x[np.searchsorted(np.cumsum(np.exp(-x * x / (2 * v))) / np.exp(-x * x / (2 * v)).sum(), g.random(shape, dtype=np.float32)).clip(0, 2 * top)]


while True:
    s = g.integers(-4, 5, (11, 256))
    fs = fwd(s)
    gam = back((abs(fs[:5]) ** 2).sum(0) + 12 * (abs(fs[5:]) ** 2).sum(0))
    if gam[0] <= 138100 and (gam[1:128] ** 2).sum() <= 1912958658:
        break
honest = np.repeat(np.array([5 - len({(a + i) % 7 for i in range(5)} & set(C)) for a in range(7)]), 220)[:1536].reshape(6, 256)
XX, XY, XZ, SX, done, n, seen_sum, far, mid = np.zeros((1536, 1536)), np.zeros(1536), np.zeros(1536), np.zeros(1536), 0, 4096, 0.0, 0, None
while done < 2 ** 17:
    c = np.zeros((n, 256))
    np.put_along_axis(c, g.random((n, 256)).argsort(1)[:, :49], g.choice([-1.0, 1.0], (n, 49)), 1)
    fc = fwd(c)
    c, fc = [a[(np.rint(back(abs(fc) ** 2))[:, 1:128] ** 2).sum(1) <= 1250] for a in (c, fc)]
    nu = np.rint(back(fc[:, None, :] * fs[None]))
    x1, x2 = gauss(V1, 15, (len(c), 5, 256)), gauss(V2, 31, (len(c), 6, 256))
    theta = -((2 * D1 * x1 * nu[:, :5] + nu[:, :5] ** 2).sum((1, 2)) / (2 * V1 * D1 ** 2) + (2 * D2 * x2 * nu[:, 5:] + nu[:, 5:] ** 2).sum((1, 2)) / (2 * V2 * D2 ** 2))
    coin = g.exponential(size=len(c))
    go = coin >= LEVEL + g.random(len(c)) * CIRCLE / 128 - theta
    h = np.roll(honest.ravel(), g.integers(1536)).reshape(6, 256)
    wide = np.sqrt(h / 3 * (1.7 * D2 ** 2 + 1200 ** 2) + h * (q / 2 ** 12) ** 2 / 12)
    z2 = D2 * x2[go] + nu[go, 5:] + wide * g.standard_normal((go.sum(), 6, 256), dtype=np.float32)
    X = (back(np.conj(fc[go])[:, None, :] * fwd(z2)) / 1e5).reshape(-1, 1536).astype(np.float32)
    true = theta[go] + coin[go] % (CIRCLE / 128) - g.random(go.sum()) * CIRCLE / 2 ** 16
    quarter = CIRCLE / 4                                                   # the bits 62 and 63 stay open
    mid = np.angle(np.exp(2j * np.pi * true / quarter).sum()) * quarter / (2 * np.pi) if mid is None else mid
    seen = (true - mid + quarter / 2) % quarter + mid - quarter / 2
    XX += X.T @ X
    XY += X.T @ seen.astype(np.float32)
    XZ += X.T @ g.permutation(seen).astype(np.float32)
    SX += X.sum(0)
    seen_sum, far = seen_sum + seen.sum(), far + (abs(seen - true) > quarter / 2).sum()
    done += go.sum()
say(far < done / 1000, "read modulo a quarter of the circle, under one number in 1,000 is misread")
fits = [-np.linalg.solve(XX - np.outer(SX, SX) / done, xy - SX * seen_sum / done) for xy in (XY, XZ)]
unit = (20 / 3 / (fits[0].var() - 6e-4 * np.trace(np.linalg.inv(XX)) / 1536)) ** .5      # 6e-4 is the variance that z_2 leaves in the number
for name, xy, fit in (("with the bits", XY, fits[0] * unit), ("control, numbers of other lists", XZ, fits[1] * unit)):
    guess = np.rint(fit).clip(-4, 4)
    sure = np.argsort(abs(fit.clip(-4, 4) - guess))[:1280]
    wrong = guess != s[5:].ravel()
    say(wrong[sure].sum() == 0 and wrong.sum() < 16 if xy is XY else wrong[sure].sum() > 1000,
        "%s: after 2^17 releases %s" % (name, "under 16 of 1536 coefficients miss, and none of the 1280 surest, which give s_1 from t" if xy is XY else "over 1000 of the 1280 surest miss"))
