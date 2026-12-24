"""Keys for the number in a ring (proofs/serac-variants-joined.md, section 3).

Run:  python3 moulin_variants_keys.py              (about four minutes)
      python3 moulin_variants_keys.py --controls   breaks one rule in each marked check; all marked checks must then fail

Part 3 runs key generation on dealt values at full size on real points, up to the key test, with an ideal supply and no pads.
The check of the engine does not run: the tie of the sum is tested on values, and no reply but D' is ever false. Planted keys take the place of step 1.
Part 5 makes each marked check again with its rule dropped, and prints what then shows (section 6: the simulators, and the rows of Table 2 on key generation).
"""
import sys
from functools import lru_cache
from itertools import combinations, product
from math import ceil, comb, exp, isqrt, log, log2, pi, sqrt
from pathlib import Path

import numpy as np

np.seterr(over="ignore")
HERE, WRONG, bad, marks, again = Path(__file__).resolve().parent, "--controls" in sys.argv, [], [], []
q, U, CAP = 8380417, np.uint64, (9125, 10212485)
P, C0, G = 330 * 2 ** 17 * q + 1, 2 ** 20 - 8191, 86
rng = np.random.default_rng(1)


def check(name, holds, marked=False):
    print(("ok   " if holds else "FAIL ") + "marked: " * marked + name, flush=True)
    marks.extend([holds] * marked)
    bad.extend([] if holds else [name])


def marked(run, right, wrong):      # run(x) gives a text and whether the claim holds, with x the rule or what takes its place
    check(*run(wrong if WRONG else right), True)
    again.append((run, wrong))


low = lambda x, n: x & U(2 ** n - 1)
rnd = lambda *shape: rng.integers(0, 2 ** 64, shape, dtype=U)
arr = lambda x: np.array(x, np.int64).astype(U)


def cut(o):      # GR(2^64, 5) on X^5 + X^2 + 1; smaller rings are its quotients
    for i in (8, 7, 6, 5):
        o[..., i - 3] -= o[..., i]
        o[..., i - 5] -= o[..., i]
    return o[..., :5]


def mul(a, b):
    o = np.zeros(np.broadcast_shapes(a.shape, b.shape)[:-1] + (9,), U)
    for i in range(5):
        o[..., i:i + 5] += a[..., i:i + 1] * b
    return cut(o)


def inv(a):
    y = ONE
    for _ in range(30):
        y = mul(y, a)
    for _ in range(6):
        y = mul(y, ONE * U(2) - mul(a, y))
    return y


def odd_inv(a):
    y = a
    for _ in range(6):
        y = y * (U(2) - a * y)
    return y


def even_root(t, n):
    r = t * U(0)
    for _ in range(n):
        r = t - r * r
    return low(r, n)


ONE, unit = arr([1, 0, 0, 0, 0]), arr([1, -1, 1, 0, 0])
IN = mul(arr([[1, -1, 0, 0, 0], [0, 1, 0, 0, 0], [0, -1, 1, 0, 0]]), inv(unit))
OUT = mul(np.eye(5, dtype=U), mul(unit, unit)) @ arr([[1, 1, 0], [0, 1, 0], [0, 1, 0], [0, 1, 0], [0, 1, 1]])
WIRE, PLAIN = (lambda x: x @ IN, lambda z: z @ OUT, 3), (lambda x: x * ONE, lambda z: z[..., :1], 1)
at = lambda j: arr([j >> i & 1 for i in range(5)])


def weight(zeros, one, x):      # the polynomial with these zeros and the value 1 at one, read at x
    r = ONE
    for z in zeros:
        r = mul(r, mul(at(x) - at(z), inv(at(one) - at(z))))
    return r


def gamma(s):
    s = np.asarray(s, np.int64).reshape(5, 256)
    return np.array([(np.c_[s[:, i:], -s[:, :i]] * s).sum() for i in range(128)])


passes = lambda g: g[0] <= CAP[0] and int((g[1:] ** 2).sum()) <= CAP[1]

print("1. Constants")
BITS, n0, side = 26, comb(25, 12), isqrt(CAP[1])
kappa = 1280 * log(1 + 2 ** -23) + 2 * log(P / (329 * 2 ** 40)) + log(1 + CAP[0] / 2 ** 26) + 127 * log(1 + 2 * side / 2 ** 26)
check(f"after the test an entry is at most {side:,}; with the second move the factor is {exp(kappa):.5f}, or {kappa / log(2):.4f} bit", side == 3195 and exp(kappa) < 1.0167)
marked(lambda b: (f"{n0:,} pieces of {b} bits and an entry reach {(n0 * (2 ** b - 1) + 20480) / (P - 2 ** 15):.2f} times P - 2^15", n0 * (2 ** b - 1) + 20480 < P - 2 ** 15), BITS, 27)
check(f"a second name needs a residue under {8191 * 17:,}, a line starts at {C0:,} and ends under q; 20,480 < 2^15; 127 squares stay under 2^{log2(127 * 20480 ** 2):.1f}",
      8191 * 17 < C0 and C0 + 2 ** 20 < q and 20480 < 2 ** 15 and 127 * 20480 ** 2 < 2 ** 36)
print(f"   by Parseval Y2 is at most 63.5 Y1^2, which is 2^{log2(63.5 * 20480 ** 2):.1f} for all keys and 2^{log2(63.5 * CAP[0] ** 2):.1f} where Y1 passes")
arc = lambda y, cap, r, m: (lambda D: ((r <= D).astype(int) + (r < (D - cap) % m) + (D < cap)) % 2)((y + r) % m)
r, small = np.arange(2 ** 15), np.arange(64)
r2 = np.r_[rng.integers(0, 2 ** 36, 10 ** 5), [(a - b) % 2 ** 36 for a in (0, CAP[1], 2 ** 36 - 1) for b in (0, 1, CAP[1], CAP[1] + 1)]]
check("the sum of three comparisons is the test: all values modulo 64, all masks modulo 2^15 and edges modulo 2^36",
      all((arc(y, c, small, 64) == (y <= c)).all() for y in range(64) for c in range(64))
      and all((arc(y, CAP[0], r, 2 ** 15) == (y <= CAP[0])).all() for y in (0, 1, CAP[0] - 1, CAP[0], CAP[0] + 1, 20480))
      and all((arc(y, CAP[1], r2, 2 ** 36) == (y <= CAP[1])).all() for y in (0, CAP[1], CAP[1] + 1, 127 * 20480 ** 2)))
shared = lambda top: int(np.bincount(np.arange(top, dtype=np.int32) % q).max())      # the numbers under top that share one residue
marked(lambda top: (f"a number under {top:,} gives a residue at most {shared(top) * q / top:.3f} times the uniform mass", shared(top) * q == top), q, 2 ** 23)
exec((HERE / "moulin_cores_keys.py").read_text().split('25 signers")\n')[1].split("worst, holds")[0])
fits = [(fit(2 ** 17 * sqrt((1.7 * (k * q / 2 ** 17) ** 2 + 32 * 1183 ** 2) / h)), fit(1200 / sqrt(h))) for k in (320, 384, 480) for h in range(1, 31)]
worst = max(1280 * a[3] + 1536 * b[3] for a, b in fits)
check(f"all 90 pairs of chains up to h0 = 30 meet the lemma; the noise of 31 signers costs 2^{log2(31 * worst) + 67:.2f} nat, and 2^{log2(31) - 22:.2f} as printed",
      all(a[4] and b[4] and a[0] <= 11 and b[0] <= 3 for a, b in fits) and worst < 2 ** -89 and 31 * 2.0 ** -22 < 2 ** -17)

print("2. The second move on points, five holders with two corrupt")
sets, lift = list(combinations(range(1, 6), 2)), lambda e: e - P if e >= P - 2 ** 15 else e
wP = lambda zeros, one, x: int(np.prod([(x - z) * pow(one - z, -1, P) % P for z in zeros], dtype=object)) % P
phiP, phiR = ({(S, j): w(S, 0, j) for S in sets for j in range(1, 6)} for w in (wP, weight))
reads = [[(j, weight(set(T) - {j}, j, 0)) for j in T] for T in ((1, 2, 3), (3, 4, 5), (1, 2, 5))]
good = total = 0
for key in (rng.integers(-4, 5, 1280), rng.integers(-4, 5, 1280), np.full(1280, 4)):
    for g in gamma(key):
        pieces = {S: int(rng.integers(P)) for S in sets}
        pieces[sets[0]] += int(g) - sum(pieces.values())
        mask = {S: int(rng.integers(2 ** BITS)) for S in sets}
        e = lift(sum(wP({1, 3, 4} - {j}, j, 0) * sum((pieces[S] + mask[S]) * phiP[S, j] for S in sets) for j in (1, 3, 4)) % P)
        pts = {j: arr(e) * ONE - sum(U(mask[S]) * phiR[S, j] for S in sets) for j in range(1, 6)}
        total += 1
        good += all((low(sum(mul(w, pts[j]) for j, w in T) - arr(g) * ONE, 62) == 0).all() for T in reads)
check(f"{good} of {total} entries of three keys have their value in a plain wire over GR(2^62, 5)", good == total)
back = lambda most: sum(lift((v + most) % P) - most == v for v in (-20480, -1, 0, 20480))
marked(lambda b: (f"with all pieces of {b} bits at their largest among 25 holders the lift returns {back(n0 * (2 ** b - 1))} of 4 entries", back(n0 * (2 ** b - 1)) == 4), BITS, 27)


def qpow(a, e):
    r = a * 0 + 1
    while e:
        r, a, e = r * a % q if e & 1 else r, a * a % q, e >> 1
    return r


third = (q - 1) // 3
w3 = next(x for x in (pow(g, third, q) for g in range(2, 99)) if x != 1)


class Batch:
    """N parties with points of degree d. A wire is a pair (points, first round in which a place may read it)."""

    def __init__(s, N, d):
        s.N, s.d, s.ties, s.n = N, d, 0, dict.fromkeys(("gates", "linear", "plain gates", "owned", "lifted", "square bits", "plain lifted", "plain masks"), 0)
        s.two, s.one = range(min(N, 2 * d + 1)), range(N - d - 1, N)
        s.L = {p: [weight({i + 1 for i in p} - {j + 1}, j + 1, 0) for j in p] for p in (s.two, s.one)}

    def share(s, v, n):
        c = [rnd(*v.shape) for _ in range(s.d)]
        out = []
        for j in range(1, s.N + 1):
            x = v * U(0)
            for k in c:
                x = mul(x + k, at(j))
            out.append(low(x + v, n))
        return np.array(out)

    def share_q(s, v):
        c, out = rng.integers(0, q, (s.d,) + v.shape), []
        for j in range(1, s.N + 1):
            x = v * 0
            for k in c:
                x = (x + k) * j % q
            out.append((x + v) % q)
        return np.array(out)

    def lq(s, who): return [int(np.prod([-(i + 1) * pow(j - i, -1, q) % q for i in who if i != j], dtype=object)) % q for j in who]
    def sum_q(s, x, who): return sum(l * x[j] % q for j, l in zip(who, s.lq(who))) % q
    def value(s, x, n): return low(sum(mul(l, x[j]) for j, l in zip(s.one, s.L[s.one])), n)
    def terms(s, x, panel, kind, n): return low(sum(low(kind[1](mul(l, x[j])), n) for j, l in zip(panel, s.L[panel])), n)

    def fits(s, x, n):
        who = range(1, s.d + 2)
        return all((low(sum(mul(weight(set(who) - {j}, j, k), x[j - 1]) for j in who) - x[k - 1], n) == 0).all() for k in range(s.d + 2, s.N + 1))

    def keep(s, form, panel, kind, n, mask=None):
        mask = s.share(kind[0](rnd(*form.shape[1:-1], kind[2])), n) if mask is None else mask
        e = s.terms(form - mask, panel, kind, n)
        return low(mask + kind[0](e), n), e

    def gate(s, x, y, z, kind):      # the kept bit x y + z
        s.n["gates" if kind is WIRE else "plain gates"] += 1
        return s.keep(mul(x[0], y[0]) + z[0], s.two, kind, 1)[0], max(x[1], y[1], z[1]) + 1

    def add(s, cols):      # column by column, the three earliest operands first; no carry leaves the top column
        out, plus = [], lambda *w: (low(sum(x[0] for x in w), 1), max(x[1] for x in w))
        zero = (cols[0][0][0] * U(0), 0)
        for i, col in enumerate(cols):
            while len(col) > 1:
                col.sort(key=lambda x: x[1])
                a, b, c = (col[:3] + [zero])[:3]
                s.n["linear"] += i + 1 < len(cols) and len(col) == 2 and len(a) + len(b) > 4
                if i + 1 < len(cols):
                    cols[i + 1].append(s.gate(plus(a, c), plus(b, c), c, WIRE))
                col[:3] = [plus(a, b, c)]
            out.append(col[0] if col else zero)
        return out

    def lines(s, V, D, f):      # steps 2 and 3 from the owned numbers V (dealer, triple, lane) and the reply D (triple, lane)
        bit = lambda x, i: (x >> i & 1).astype(U)
        public = lambda x, r: (np.broadcast_to(low(WIRE[0](x), 1), (s.N, G, 5)), r, "public")
        cols = [[(s.share(WIRE[0](bit(v, i)), 1), 2) for v in V] + [public(bit(D, i), 7)] for i in range(23)] + [[] for _ in range((f + 1).bit_length())]
        s.n["owned"] += 23 * len(V)
        T = s.add(cols)
        Q, one = T[23:], public(np.ones((G, 3), U), 0)
        cols = [[T[i], (low(Q[i][0] + one[0], 1), Q[i][1]) if i < len(Q) else one] if i < 13 else [T[i]] + Q[i - 13:i - 12] for i in range(20)]
        return s.add(cols), Q

    def lifted(s, shape, kind, n):      # a drawn rho with its opened square: points, even root and the inverse of -1 - 2 root
        rho = s.share(kind[0](rnd(*shape, kind[2])), 62)
        root = even_root(s.terms(mul(rho, rho) + rho, s.two, kind, n), n)
        s.n["lifted" if kind is WIRE else "plain lifted"] += 1
        s.n["square bits"] += n * kind[2] * (G if kind is WIRE else 1)
        return rho, root, odd_inv(-U(1) - U(2) * root)

    def test(s, Y, start, sizes):      # step 6 on plain wires Y1, Y2 with one more axis for cases
        res = []
        for y, n, cap in zip(Y, sizes, CAP):
            src = [s.lifted(y.shape[1:-1], PLAIN, n - j) for j in range(n)]
            D = s.terms(y + sum(U(2 ** j) * a * (rho - root * ONE) for j, (rho, root, a) in enumerate(src)), s.one, PLAIN, n)
            both = []
            for c in (D, low(D - U(cap), n)):
                node = [((low((rho + ONE) * (c >> U(j) & U(1)), 1), start + 1), (low(rho + ONE + (c >> U(j) & U(1)) * ONE, 1), start + 1)) for j, (rho, _, _) in enumerate(src)]
                while len(node) > 1:
                    node = [(s.gate(hi[1], lo[0], hi[0], PLAIN), s.gate(hi[1], lo[1], (lo[0][0] * U(0), 0), PLAIN)) for lo, hi in zip(node[::2], node[1::2])] + node[len(node) & ~1:]
                both.append(node[0])
            res.append((low(both[0][0][0] + both[0][1][0] + both[1][0][0] + (D < U(cap)) * ONE, 1), both[0][0][1]))
        return s.terms(mul(res[0][0], res[1][0]), s.two, PLAIN, 1)[..., 0], max(res[0][1], res[1][1])


def keygen(N, f, key=None, c0=C0, lie=0, tie=True, ring=62, sizes=(15, 36), numbers=True):
    B = Batch(N, f)
    if key is None:
        a, m = (B.share_q(rng.integers(0, q, (2, 2816))) for _ in range(2))
        a2 = (m + B.sum_q((a * a - m) % q, B.two)) % q
        c = qpow(qpow(B.sum_q(a * a2 % q, B.two), pow(3, -1, third)), q - 2)
        trit = (a * c % q - a2 * (c * c % q)) % q * pow(w3 - w3 * w3, -1, q) % q
        s = (3 * trit[:, 0] + trit[:, 1]) % q
    else:
        s = B.share_q(np.r_[key, rng.integers(-4, 5, 1536)] % q)
    true = (B.sum_q(s, B.one) + 4) % q - 4
    Y = np.zeros((N, 3 * G), np.int64)
    Y[:, :256] = ((s[:, :1280].reshape(N, 256, 5) + 4) * 16 ** np.arange(5)).sum(2) % q
    Y, V, D, known = Y.reshape(N, G, 3), np.zeros((f + 1, G, 3), np.int64), np.zeros((G, 3), np.int64), np.zeros((G, 3), np.int64)
    for t in range(G):      # parties under f cheat and own numbers up to 2^23 - 1
        who = [(t + i) % N for i in range(f + 1)]
        for i, p in enumerate(who):
            V[i, t] = rng.choice([2 ** 23 - 1, q, int(rng.integers(2 ** 23))], 3) if p < f else rng.integers(0, q, 3) * numbers      # with no numbers an honest dealer sends its term of the wire alone
            known[t] += V[i, t] * (p < f)
        D[t] = (B.sum_q((Y[:, t] + c0) % q, who) - V[:, t].sum(0)) % q
    value = B.sum_q(Y, B.one)
    guess = ((D - c0 + known) % q).reshape(-1)[:256]      # what the cheaters take for Y, from the reply and their own numbers
    read = int((guess == value.reshape(-1)[:256]).sum()), int(((guess[:, None] >> 4 * np.arange(5) & 15).ravel() - 4 == true[:1280]).sum())
    D[0, 0] = (D[0, 0] + lie) % q
    B.ties = int(((V.sum(0) + D - value - c0) % q != 0).sum())
    digits, _ = B.lines(V, D, f)
    total, false = V.sum(0) + D, sum(WIRE[1](B.value(x[0], 1)).astype(np.int64) % 2 << i for i, x in enumerate(digits)) != value
    second = total % 2 ** 23 + 8191 * (total >> 23) >= q      # the fold is its residue plus q
    off = [int((false & x).reshape(-1)[:256].sum()) for x in (True, second, ~second & (value + c0 < 0))]
    wires = np.zeros((N, G, 3, 5, 5), U)
    for i in range(5):
        form, const = 0, -U(4)
        for b in range(4):
            rho, root, a = B.lifted((G,), WIRE, ring - b)
            e = B.keep(digits[4 * i + b][0], B.one, WIRE, 1, low(rho, 1))[1]
            a = a * (U(1) - U(2) * e) * U(2 ** b)
            form, const = form + np.array([WIRE[1](mul(l, rho[j])) * a for j, l in zip(B.one, B.L[B.one])]), const + e * U(2 ** b) - a * root
        mask = B.share(rnd(G, 3, 1) * ONE, 62)
        e = low(sum(low(form[k] - mul(l, mask[j])[..., 0], 62) for k, (j, l) in enumerate(zip(B.one, B.L[B.one]))) + const, 62)
        wires[:, :, :, i] = low(mask + e[..., None] * ONE, 62)
    S = wires.reshape(N, 3 * G * 5, 5)[:, :1280].reshape(N, 5, 256, 5)
    form = np.zeros((N, 128, 9), U)
    for i in range(128):
        M = np.einsum("nlau,nlav->nuv", np.concatenate([S[:, :, i:], -S[:, :, :i]], 2), S)
        for u in range(5):
            form[:, i, u:u + 5] += M[:, u]
    Gam = B.keep(cut(form), B.two, PLAIN, 62)[0]
    Y2 = B.keep(mul(Gam[:, 1:], Gam[:, 1:]).sum(1, keepdims=True), B.two, PLAIN, 62)[0]
    start = max(d[1] for d in digits) + 4
    verdict, last = B.test((Gam[:, :1], Y2), start, sizes)
    g, plain = gamma(true[:1280]), lambda x, v, n: B.fits(x, n) and (B.value(x, n) == low(arr(v)[..., None] * ONE, n)).all()
    B.n["plain masks"] = 1280 + 129
    return dict(range=abs(true).max() <= 4, s17=plain(low(S, 17), true[:1280].reshape(5, 256), 17), s62=plain(S, true[:1280].reshape(5, 256), 62), gamma=plain(Gam, g, 62),
                verdict=int(verdict[0]), test=int(passes(g)), stored=verdict[0] == 1 and not (tie and B.ties), read=read, off=off, rounds=last + 2, counts=B.n, seen=np.bincount(true + 4))


print("3. Key generation on dealt values, on points, with cheating dealers")
whole = lambda x: x["range"] and x["s17"] and x["s62"] and x["gamma"] and x["verdict"] == x["test"]
for N, f, n in ((5, 2, 4), (7, 3, 2)):
    runs = [keygen(N, f) for _ in range(n)]
    check(f"{N} holders, {f} corrupt: in {sum(map(whole, runs))} of {n} runs the forms modulo q, 2^17 and 2^62 agree, Gamma is true and the verdict is the key test; verdicts {[x['verdict'] for x in runs]}; counts of values {runs[0]['seen'].tolist()}",
          all(map(whole, runs)) and min(runs[0]["seen"]) > 250)
print("   at f = 3, for three lines: gates, those of degree one, owned and lifted wires; in all: plain gates, bits of squares, plain lifted wires and masks:", runs[0]["counts"], "; rounds of the program", runs[0]["rounds"])


def edge(energy):      # a key with this Gamma_0 whose second number passes
    while True:
        key = rng.integers(-4, 5, 1280)
        while (key ** 2).sum() != energy:
            i, new = rng.integers(1280), rng.integers(-4, 5)
            if abs((key ** 2).sum() + new * new - key[i] ** 2 - energy) < abs((key ** 2).sum() - energy):
                key[i] = new
        if (gamma(key)[1:] ** 2).sum() <= CAP[1]:
            return key


wave = lambda A: np.tile(np.rint(A * np.cos(np.pi * 37 * np.arange(256) / 256 + 0.3)), 5).astype(np.int64)
near = wave(next(A for A in np.arange(3.3, 4, 0.002) if (gamma(wave(A))[1:] ** 2).sum() >= 2 ** 32 - 3e7))
while not 2 ** 32 <= (gamma(near)[1:] ** 2).sum() <= 2 ** 32 + CAP[1]:
    i = rng.integers(1280)
    other = near.copy()
    other[i] = np.clip(other[i] + rng.choice([-1, 1]), -4, 4)
    near = other if abs((gamma(other)[1:] ** 2).sum() - 2 ** 32 - CAP[1] / 2) < abs((gamma(near)[1:] ** 2).sum() - 2 ** 32 - CAP[1] / 2) else near
runs = [keygen(5, 2, k) for k in (edge(CAP[0]), edge(CAP[0] + 1), np.full(1280, 4), np.full(1280, -4), np.zeros(1280, np.int64))]
check(f"planted keys with Gamma_0 = 9,125 and 9,126, all 4, all -4 and all 0: verdicts {[x['verdict'] for x in runs]}, all forms true", all(map(whole, runs)) and [x["verdict"] for x in runs] == [1, 0, 0, 0, 1])
B, cases = Batch(5, 2), np.array([(a, b) for a in (0, CAP[0], CAP[0] + 1, 20480) for b in (0, CAP[1] - 1, CAP[1], CAP[1] + 1, 2 ** 35, 2 ** 35 + 9, 127 * 20480 ** 2)] * 8)
for n in (36, 35):
    got = B.test([B.share(arr(cases[:, i])[:, None] * ONE, 62) for i in (0, 1)], 0, (15, n))[0]
    wrong = int((got != ((cases[:, 0] <= CAP[0]) & (cases[:, 1] <= CAP[1]))).sum())
    check(f"planted numbers at the edges, a mask of {n} bits: {wrong} of {len(cases)} verdicts are false" + " (control; no key reaches these numbers)" * (n < 36), (wrong == 0) == (n == 36))
play = lambda tell, **how: tell(keygen(5, 2, **how))
marked(lambda n: play(lambda x: (f"a planted key with Gamma_0 = {gamma(near)[0]:,} and Y2 just over 2^32, under a mask of {n} bits: verdict {x['verdict']}, key test {x['test']}", whole(x)), key=near, sizes=(15, n)), 36, 32)
marked(lambda c0: play(lambda x: (f"with the offset {c0:,} the bits are false on %d of 256 lines, %d by a second name of the fold and %d with Y + offset under 0; the ring holds the key: {bool(x['s17'])}, stored {bool(x['stored'])}" % tuple(x["off"]), x["off"][1] == 0), c0=c0), C0, C0 - 2 ** 20)
marked(lambda tie: play(lambda x: (f"a false reply D', {'with' if tie else 'without'} the tie of the sum: forms agree {bool(x['s17'])}, stored {bool(x['stored'])}", not x["stored"] and not x["s17"]), lie=16 ** 2, tie=tie), True, False)
marked(lambda n: play(lambda x: (f"bits lifted modulo 2^{n}: true modulo 2^17 {bool(x['s17'])}, Gamma true {bool(x['gamma'])}, verdict {x['verdict']}, key test {x['test']}", whole(x)), ring=n), 62, 17)
marked(lambda numbers: play(lambda x: (f"honest dealers own {'a number' if numbers else 'no number'} on each line: the cheaters read Y on {x['read'][0]} of 256 lines, and {x['read'][1]:,} of 1,280 coefficients of s1 (a fixed guess in [-4, 4] meets about 142); stored {bool(x['stored'])}",
                                          x["read"][0] == 0 and x["read"][1] < 190), numbers=numbers), True, False)
print("   f | kept bits for three lines: adder and fold, of them of degree one | largest Q | rounds of the program, with rho and t")
for f in (2, 4, 8, 12, 15):
    B, val = Batch(1, 0), rng.integers(0, 9, (G, 3, 5)) @ 16 ** np.arange(5)
    V = np.r_[np.full((f, G, 3), 2 ** 23 - 1), rng.integers(0, q, (1, G, 3))]
    V[f, :2], val[:2] = q - 1, [[0, 1, 559240], [2, 8 * 16 ** 4, 16 ** 4]]
    digits, Q = B.lines(V, (val + C0 - V.sum(0)) % q, f)
    number = lambda w: sum(WIRE[1](x[0][0]).astype(np.int64) % 2 << i for i, x in enumerate(w))
    check(f"{f} | {B.n['gates']}, {B.n['linear']} | {number(Q).max()} | {max(d[1] for d in digits) + 4 + 1 + 6 + 2}", (number(digits) == val).all() and number(Q).max() <= f + 1)

print("4. Lemma 3 on Z_8, all states and all 4,096 fixed shifts of the replies (even ones on squares)")
x, a1, m, a2, a3, a4 = (v.ravel() for v in np.meshgrid(*map(np.arange, (2, 8, 8, 8, 4, 2)), indexing="ij"))
sq = lambda v, n: (v * v + v) % n
ROOT = {n: {sq(r, n): r for r in range(0, n, 2)} for n in (8, 4)}
root = lambda t, n: np.array([ROOT[n].get(i, 0) for i in range(n)])[t]
up = lambda v, t, n: (v - root(t, n)) * np.array([pow(-1 - 2 * r, -1, n) if r % 2 == 0 else 0 for r in range(n)])[root(t, n)] % n
show = lambda w: np.where(w == 3, 0, w)      # equal on both true values of w


def rest(d, v1, mu, v2, v3, v4, sent=None):      # true replies from values: squares, the bit x under v1, 3 beta + beta beta2 (1 - beta2) under mu, w + R, and a function of D - R
    t1, t2, t3 = sq(v1, 8), sq(v2, 8), sq(v3, 4)
    e1 = (x + v1 + d[3]) % 2
    b1, b2, b3 = (e1 + (1 - 2 * e1) * up(v1, (t1 + d[0]) % 8, 8)) % 8, up(v2, (t2 + d[1]) % 8, 8), up(v3, (t3 + d[2]) % 4, 4)
    form = (3 * b1 + b1 * b2 * (1 - b2)) % 8
    D = (form + d[4] + b2 + 2 * b3 + 4 * v4) % 8 if sent is None else sent
    return [t1, t2, t3, (x + v1) % 2, (form - mu) % 8, D, show((D + d[5] - v2 % 2 - 2 * (v3 % 2) - 4 * v4) % 8)], form


def simulated(d, how):      # a1 holds the root of the first square and a coin, m a second coin
    r1, c1 = a1 & 6, a1 & 1
    ideal = rest((0,) * 5 + d[5:], r1, 0 * m, a2, a3, a4)[0]      # what the functionality shows at squares and bare places
    shown, doom = ideal[:3] + [c1, m] + ideal[5:], next((i for i in range(6) if d[i]), 6)
    if how == "sealed":
        return [shown]
    stage, out = (0, 0, 0, 1, 2, 3, 4)[doom], []
    par = (x + c1) % 2 if stage >= 1 else c1
    v1 = np.where(par, 7 - r1, r1)
    for fresh in product((0, 1), repeat=3) if how == "blind" else [None]:
        v2, v3, v4 = (a2, a3, a4) if fresh is None else (np.where(fresh[0], 7 - root(sq(a2, 8), 8), root(sq(a2, 8), 8)), np.where(fresh[1], 3 - root(sq(a3, 4), 4), root(sq(a3, 4), 4)), 0 * a4 + fresh[2])
        mu = (rest(d, v1, 0 * m, v2, v3, v4)[1] - m) % 8 if stage >= 2 else m
        keep = (3, 4, 5, 6, 7)[stage]
        out.append(shown[:keep] + rest(d, v1, mu, v2, v3, v4, shown[5] if stage >= 3 else None)[0][keep:])
    return out


hist = lambda views: sum(np.bincount(np.ravel_multi_index([x] + v, (2, 8, 8, 4, 2, 8, 8, 8)), minlength=2 ** 19) for v in views) / len(views) / len(x)
patterns = list(product((0, 2, 4, 6), (0, 2, 4, 6), (0, 2), (0, 1), range(8), range(8)))
gaps = lru_cache(None)(lambda how: [abs(hist([rest(d, a1, m, a2, a3, a4)[0]]) - hist(simulated(d, how))).sum() / 2 for d in patterns])


def distance(kind):
    name, dist = kind[0], gaps(kind[1])
    return f"a simulator that {name}: distance above 0 on {sum(v > 1e-12 for v in dist)} of {len(patterns)} patterns, at most {max(dist):.2f}, and {dist[0]:.0f} with no lie", max(dist) < 1e-12


marked(distance, ("spoils at the doom and reads no mask", "spoil"), ("never spoils", "sealed"))
marked(distance, ("is given the lifted sources whole (the same one)", "spoil"), ("draws the parities of the lifted sources afresh", "blind"))
if WRONG:
    print(marks.count(False), "of", len(marks), "marked checks fail")
    sys.exit(any(marks))

print("5. Controls: each marked check with its rule dropped, where its claim must not hold")
for run, wrong in again:
    text, holds = run(wrong)
    check("control: " + text, not holds)
x = keygen(5, 2, near, sizes=(15, 33))
check(f"the planted key with Y2 just over 2^32 under a mask of 33 bits: verdict {x['verdict']}, key test {x['test']}", whole(x) and not x["verdict"])
runs = [[keygen(5, 2, **how) for _ in range(60)] for how in ({}, dict(c0=C0 - 2 ** 20), dict(ring=17), dict(ring=36))]
x, y, z, u = ([sum(bool(r[i]) for r in some) for i in ("stored", "s17", "gamma")] for some in runs)
check(f"60 runs each, with the keys that are stored, those with s1 true modulo 2^17 and those with a true Gamma: under all rules {x}; with the offset -8,191 {y}; with bits lifted modulo 2^17 {z}, and modulo 2^36 {u}",
      all(map(whole, runs[0])) and 0 < y[0] < 15 and y[1:] == [0, 0] and z == [0, 60, 0] and u[0] > 50 and u[1:] == [60, 0])
print("   in the mean, uniform pieces of 26, 27 and 28 bits among 25 holders reach %.2f, %.2f and %.2f times P - 2^15" % tuple(n0 * (2 ** b - 1) / 2 / (P - 2 ** 15) for b in (26, 27, 28)))
sys.exit(1 if bad else 0)
