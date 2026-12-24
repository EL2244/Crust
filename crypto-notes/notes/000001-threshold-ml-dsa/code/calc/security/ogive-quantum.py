# Terms and checks for proofs/ogive-quantum.md.
# Command, from code/: python3 calc/security/ogive-quantum.py   (under a minute)
# Part 1 prints the small terms of both theorems. Part 2 counts the check of a pool. Part 3 lists the labels that a step changes, and constants.
# Part 4 counts the steps that rename or reorder on toys, exactly. Part 5 runs the lemma on late names on a toy with exact amplitudes. Controls must fail.
from decimal import Decimal as Dec, getcontext
from fractions import Fraction as Fr
from itertools import permutations, product
from math import comb, factorial, log2
import numpy as np

getcontext().prec = 60
getcontext().Emin, getcontext().Emax = -10**7, 10**7
P = lambda x: Dec(2) ** Dec(x)
lg = lambda x: float(x.ln() / Dec(2).ln())
rt = lambda x: Dec(x).sqrt()
PI = Dec("3.14159265358979323846264338327950288419716939937511")
word = lambda ok: "pass" if ok else "WRONG"
must_fail = lambda ok: "DID NOT FAIL" if ok else "fail"


def circuit(g, nb, a):
    """Gates and products of one kit, by the program Kit of the specification."""
    mono = lambda n: 2**n - 1 - n
    nc, h = 2**(nb - g) - a, nb - nb // 2
    single = mono(g) + 10 * 7 + 8 + g + (nc - 1) + g + (nb - 1) + (nb - 2) + nb + 2 * mono(nb - h) + 2 * mono(h)
    return single + 10 + 1 + 2**nb, single + 80 + 9 + 2 * 2**nb


def levels(slots):
    """Algorithm C1 of the check."""
    m, L = max(slots, 1), []
    for i in (2, 3, 4, 5):
        x = 1
        while x ** (6 - i) < m:
            x += 1
        L.append(x)
        m = -(-m // x)
    return L


def degrees(g, nb, a, kits):
    L = levels(kits // 16 * 2 * circuit(g, nb, a)[1])
    return [30] + [2 * x - 2 for x in L[:3]] + [2 * L[3]]


SHAPES = ((3, 6, 2), (4, 7, 2), (3, 7, 2), (3, 7, 3))  # g, bits of the circle, a
WORST = max((degrees(*s, 4096) for s in SHAPES), key=sum)


def terms(form, N, lQ, lD, ln=90, lrun=None, count=False, named=False, lu=None, empty=False):
    """form is "three" or "pairs". All advantages are 0. lrun = None is one run at each honest party.
    count: the win on the number of signatures. named: blind, across, start and key also read pid.
    lu: log2 of the labels lb on the lists of one pool, under cloning. empty: no corrupt party."""
    three, h = form == "three", N - 1 + empty
    Q, D, n, Qp, Qa = P(lQ), P(min(lD, lQ)), P(ln), P(66), P(70) if three else 12 * P(64)
    run = Dec(h) if lrun is None else P(lrun)
    G, s, n1, d = run / h, Q + n, n + P(25) * Qa, P(-512)
    B = lambda m, kappa: (2 * rt(D * Q * m) + rt(3 * n * m)) ** 2 / P(kappa)
    R = lambda kappa: 2 * PI * rt(6 * s / P(kappa)) * (2 * rt(D * Q) + n)

    def chain(e, nu):
        A = 2 * rt(D * Q) * (rt(e) + rt((nu * nu + nu + 2) * s * d)) + n * rt((nu + 1) * s * d)
        return (A + rt(n * e + 2 * A * rt(n * e))) ** 2

    once = 4 * (2 * rt(2 * D * Q) + rt(n)) ** 2 * s * d + B(h, 256) + 2 * B(run, 512) + run ** 2 / P(254) + (G * Qp) ** 2 / P(385)
    once += (rt(n) + 2 * rt(D * Q)) ** 2 / P(384) if count else 0
    seeds = N if three and empty else 1
    once += seeds * run ** 2 / P(257) if seeds > 1 else 0
    e0 = Dec("1.01") * run / P(256)
    keys = B(h, 256) + B((4 if empty else max(1, N - 3)) if three else 1, 256) + B(h * N, 512) + seeds * run / P(256) + N * N / P(511)
    rp = 3 * rt((Q + n1) * Qa / P(600))
    if three:
        u, toss = (3 * 4096, Qp) if lu is None else (P(lu), 2 * Qp)
        lead = chain(Dec("1.01") / P(256), 2) + sum(chain(x / (P(256) - P(16)), j + 3) for j, x in enumerate(WORST))
        sign = (3 if named and N > 3 else 2) * B(1, 256) + 11 * n / P(256) + s * toss * d + lead
        late = Dec(0) if N == 3 or named else (2 * (1 + rt(u)) * rt(D * Q) + (1 + rt(2) * u) * rt(s) + rt(u * n)) / P(128)
        x = late + 2 * rt(3 * D * Q / P(256)) + R(512) + rt(s * toss * d)
        core = rp + 4 * Qa / P(200) + Dec("1.6") * ((1 + P(-34)) * Qa * (P(-197) + P(-680))) ** (1 - Dec(1) / ORDER[N])
    else:
        lead = (2 * rt((2 if named else 32) * D * Q) + rt(264 * n)) ** 2 / P(256)
        sign = B(1, 256) + lead + (5 * n + 1) / P(256) + Qp ** 17 / P(1328) + 68 * s * n * d
        x = 2 * rt(Dec("1.01") * D * Q / P(256)) + 67 * rt(s * n * d) + R(512) + (0 if named else 2 * R(432))
        core = rp + Dec("1.5") * ((1 + P(-34)) * Qa * (P(-443) + P(-680))) ** (1 - Dec(1) / 4080)
    Z = P(-219) + P(-230) + P(-540) + Dec("1.003") * core ** (1 - P(-14))
    x0 = 2 * rt(D * Q * e0)
    total = once + (rt(2 * n * e0 + G * (keys + sign + Z)) + x0 + rt(G) * x) ** 2
    return dict(once=once, keys=G * keys, sign=G * sign, lead=G * lead, x0=x0 * x0, x=G * x * x, rp=rp, Z=G * Z, total=total)


ORDER = {3: 128, 5: 128, 13: 96}


def first(test, lo, hi):
    for _ in range(50):
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if test(mid) else (mid, hi)
    return hi


void = lambda form, N, lD, **o: first(lambda q: terms(form, N, q, lD, **o)["total"] >= 1, 64.0, 260.0)
price = lambda lQ, lD: 2 + lQ + lD - 225.35  # log2 of 4 D Q / 2^225.35

print("Part 1. log2 of the small terms at Q = 2^128, n = 2^90, Qp = 2^66, Qa = 2^70 or 12 2^64, Qg = Qrun / (N - 1), Qoff = Qg Qp, all advantages 0")
print("form, N, runs, log2 D: once, Qg run, Qg sign, its leading term, x0^2, Qg x^2, Qg Z, sum, void from")
ROWS = (("three", 3, None), ("three", 5, None), ("three", 13, None), ("three", 5, 24), ("pairs", 4, None), ("pairs", 16, None), ("pairs", 4, 24))
for form, N, lrun in ROWS:
    for lD in (40, 64):
        t = terms(form, N, 128, lD, lrun=lrun)
        print(f"{form}, {N}, {'one each' if lrun is None else '2^%d' % lrun}, {lD}: " + ", ".join(f"{lg(t[k]):.1f}" for k in ("once", "keys", "sign", "lead", "x0", "x", "Z", "total"))
              + f", 2^{void(form, N, lD, lrun=lrun):.1f}")
for form, N in (("three", 3), ("three", 5), ("three", 13), ("pairs", 4), ("pairs", 16)):
    t = lg(terms(form, N, 128, 64)["total"])
    gap = min(price(q, lD) - lg(terms(form, N, q, lD)["total"]) for lD in (32, 40, 64, 96) for q in [112 + (223.35 - lD - 112) * i / 20 for i in range(21)])
    top = min(first(lambda x: lg(terms(form, N, q, lD, ln=x)["total"]) >= price(q, lD), 90.0, 200.0) for q, lD in ((128, 40), (128, 32), (112, 32)))
    print(f"{form}, N = {N}: sum / (D Q 2^-256) = 2^{t - 192 + 256:.1f}, {price(128, 64) - t:.1f} bits under 4 D Q / 2^225.35; least gap {gap:.1f} for D from 2^32 to 2^96 and Q from 2^112 until the price passes 1; "
          f"the sum meets the price from n = 2^{top:.1f}; with the count {lg(terms(form, N, 128, 64, count=True)['total']):.1f}")
move = max(abs(lg(terms(f, N, 128, lD, ln=100, lrun=r)["total"]) - lg(terms(f, N, 128, lD, lrun=r)["total"])) for f, N, r in ROWS for lD in (40, 64))
print(f"at n = 2^100 the sums move by at most {move:.2f} bit")
move = max(abs(lg(terms(f, N, 128, lD, ln=104, lrun=r)["total"]) - lg(terms(f, N, 128, lD, lrun=r)["total"])) for f, N, r in ROWS for lD in (40, 64))
print(f"at n = 2^104 the sums move by at most {move:.2f} bit")
for form, N in (("three", 5), ("pairs", 4)):
    print(f"if blind, across, start and key read pid: {form}, N = {N}, D = 2^40: sum {lg(terms(form, N, 128, 40, named=True)['total']):.1f}, void from 2^{void(form, N, 40, named=True):.1f}")
for lu in (16, 20, 24, 30):
    gap = min(price(q, lD) - lg(terms("three", 5, q, lD, lu=lu)["total"]) for lD in (32, 40, 64, 96) for q in [112 + (223.35 - lD - 112) * i / 20 for i in range(21)])
    print(f"cloning, three, N = 5, 2^{lu} labels on a pool: sum {lg(terms('three', 5, 128, 40, lu=lu)['total']):.1f} and {lg(terms('three', 5, 128, 64, lu=lu)['total']):.1f} at D = 2^40 and 2^64; least gap to the price {gap:.1f}")
print("no corrupt party, D = 2^40: " + "; ".join(f"{f}, N = {N}: {lg(terms(f, N, 128, 40, empty=True)['total']):.1f} for {lg(terms(f, N, 128, 40)['total']):.1f}" for f, N in (("three", 3), ("three", 5), ("three", 13), ("pairs", 4), ("pairs", 16))))
print(f"cloning, three, N = 5, Q = 2^128, D = 2^40: void from 2^{first(lambda x: terms('three', 5, 128, 40, lu=x)['total'] >= 1, 16.0, 100.0):.1f} labels on a pool")
print("mass under common with all seeds hidden, at most 4 2^-256:", word(all(comb(N, 3) / P(256 * (N - 3)) <= 4 / P(256) for N in range(4, 14))))
print("a list of Qp keys in place of the lemma on late names: 4 D Q Qp 2^-256 = 2^%d at D = 2^40" % (2 + 168 + 66 - 256))
print("reprogramming stays under 2^-130 while Q and n stay under 2^256:", word(3 * rt((2 * P(256) + P(95)) * P(70) / P(600)) < P(-130)))

print("\nPart 2. The check of a pool")
for s in SHAPES:
    gates, products = circuit(*s)
    print(f"g = {s[0]}, bits = {s[1]}, a = {s[2]}: {gates} gates, {products} products, relations of a lane at 4,096 kits {256 * gates}, degrees {degrees(*s, 4096)}")
sent = lambda s, kits: 128 + 48 + circuit(*s)[0] * kits // 8 + 32 * (15 + sum(degrees(*s, kits)[1:])) + 32 + 384 + 32 + 2 * (96 + 32) + 64 + 48
print("bytes of a party, against 3,022, 30,464 and 42,368 in the specification:", sent(SHAPES[0], 16), sent(SHAPES[0], 1024), sent(SHAPES[1], 1024),
      word((sent(SHAPES[0], 16), sent(SHAPES[0], 1024), sent(SHAPES[1], 1024)) == (3022, 30464, 42368)))
print(f"largest degree {max(WORST)}, sum of the six shares {1.01 + sum(WORST):.2f} 2^-256 = 2^{log2(1.01 + sum(WORST)) - 256:.1f}")
print("no smaller pool has a larger degree at any level:", word(all(x <= y for s in SHAPES for k in range(16, 4097, 16) for x, y in zip(degrees(*s, k), WORST))))
print("relations of a lane under 2^17:", word(max(256 * circuit(*s)[0] for s in SHAPES) + 512 < 2**17))

print("\nPart 3. Labels that a step renames or writes. A formed input has 64 bytes and 8 more than each part. Each entry gives the lengths, then the length of the first part")
H = (32, 64, 2)  # key of the group, pid, group
KEYS = {"identity": [(32,)], "run": [(32, 64, 32)], "box": [(32, 64)], "draw": [(64, 64, k) for k in (3, 4, 5)] + [(64, 64, 1, 2, 1568)], "pair (HK)": [(32, 64, 2, 2, 1568)],
        "pad": [(64,)], "tag": [(64, 0), (64, 32)], "piece/key": [(32, 64, 2)], "dkg/draw": [(64, 4, 2), (64, 7, 64)], "dkg/coin": [(64, 2, 32)], "dkg/image": [(64, 2, 0), (64, 2, 48)]}
BOTH = {"commit": [(64, 64, 2, 2, 2, 48)], "nonce": [H + (64, 2)], "first": [H + (64, 2, 2)], "round": [H + (64, 2, 2, 1)], "half": [H + (64, 2)]}
THREE = {**KEYS, "mac": [(32, 64, 2, 32 * (N - 1)) for N in range(3, 14)], "pair (H)": [(64, 2) + (32,) * x for x in range(1, 13)], "dkg/deal": [(64, 2, 2, 32 * x) for x in range(13)],
         "dkg/rho": [(64, 32 * N) for N in range(3, 14)], "common": [(64,) + (32,) * (N - 3) for N in range(3, 14)], **BOTH, "shift": [(96, 64, 2)],
         "toss": [(64, 2, 2, 2, 2, 1, 48)], "pool": [(64, 2, 2, 2, 384, 144)], "coins": [(64, 144)], "mask": [(64, 2, 32)], "blind": [(32, 64)],
         "score-pad": [H + (64, 2)], "dither": [H + (64, 2)], "veil": [H + (64, 2, 2)], **{k: [H + (64,)] for k in ("hide", "zero", "row", "cancel", "cover")},
         "pool/bit": [H], "pool/blind": [H], "pool/pad": [H + (2, 2)], "pool/salt": [H + (2,)], "pool/first": [H + (2,)], "pool/second": [H + (2,)]}
PAIRS = {**KEYS, "mac": [(32, 64, 2, 32 * (N + 1)) for N in range(4, 17)], "give": [(64,)], "root/key": [(32,)], "dkg/pairkey": [(64,)], "dkg/deal": [(64, 2, 2, 0), (64, 2, 2, 32)],
         "dkg/rho": [(64, 32 * N) for N in range(4, 17)], **BOTH, "shift": [(64, 64, 2)], "accept": [H + (2,)], "link": [H + (2,)], "mate": [H + (64, 2)], "fill": [H + (64, 2, 32)],
         "list": [(64, 64, 2, 2, 2, 64) + (2, 64) * L for L in range(1, 65)], "opened": [(64, 64)], "across": [(32, 64)], "start": [(32, 64)], "key": [(32, 64, 2, 1)],
         "begin": [(64, 2, 128)], "chain": [(64, 1, 64)], "show": [(64, 64)], "body": [(64, 2, 32)], "slot": [(64, 32, 2, 32)]}
size = lambda parts: 64 + sum(8 + p for p in parts)
INNER = {33, 34, 64, 66, 128, 1088, 1600, 2592}
for name, table, free in (("three signers", THREE, ("proof", "pool/mac")), ("two pairs", PAIRS, ())):
    span = lambda v: str(min(map(size, v))) + (f" to {max(map(size, v))}" if len(v) > 1 else "")
    print(f"{name}: " + "; ".join(f"{k} {span(v)}, {v[0][0]}" for k, v in table.items()) + "".join(f"; {k} of any length" for k in free))
    lengths = {size(x) for v in table.values() for x in v}
    print(f"  {len(table) + len(free)} prefixes, at most 64: {word(len(table) + len(free) <= 64)}; no listed length is that of a call inside ML-DSA-87 or ML-KEM-1024: {word(not lengths & INNER)}; "
          f"byte 65 is never zero: {word(all(x[0] % 256 for v in table.values() for x in v))}")
print("an input under proof can have 832 bytes, so lengths do not part the labels from challenge inputs:", word(any(size((64, 2, 2, 32, x)) == 832 for x in range(2000))))
whole = 64 * (1 + 16) + 64 * (4 + 1 + 1 + 2 + 2) + 8
print(f"calls for a whole list of two pairs: {whole}, twice under 2^12: {word(2 * whole < 4096)}")
print(f"calls for an attempt: at most 16 for each of 2^20 + 1 trials and 7 for each of 2^10 draws, under 2^25: {word(16 * (2**20 + 1) + 7 * 1024 + 1 < 2**25)}")
print(f"the load of names is Qp^17 2^-{1280 + log2(factorial(17)):.1f}; 2^768 / 171! = 2^{768 - log2(factorial(171)):.1f}; mass of a use of Hide among two pairs at n = 2^120: {1 + 2.0**(120 - 256) + 2.0**(240 - 256):.5f} 2^-256")
print(f"2,650 rounds at 0.9885 / 9 all miss with chance 2^{2650 * log2(1 - 0.98849 / 9):.1f}; 336 candidates of ExpandA run short with chance under 2^{log2(comb(336, 81)) + 81 * log2(8191 / 2**23):.0f}")

print("\nPart 4. Renaming and reordering")


def best(cases):
    """cases: pairs (view, secret), all equally likely. The best chance to name the secret from the view."""
    seen = {}
    for view, secret in cases:
        seen.setdefault(view, {}).setdefault(secret, 0)
        seen[view][secret] += 1
    return Fr(sum(max(v.values()) for v in seen.values()), len(cases))


def address(rule, x, listed, opened):
    name = lambda known: tuple(("number", listed.index(v)) if v in known else ("string", v) for v in x)
    if rule == "all fields":
        return name(listed) if all(v in opened for v in x if v in listed) else name(())
    if rule == "families" and x[:2] == listed[:2] and set(x[:2]) <= set(opened):
        return name(listed)
    return name(opened)


def pattern(rule, listed, times):
    """What whole tables show: which pairs of a time and an input read one cell."""
    cells = {}
    return tuple(cells.setdefault(address(rule, x, listed, listed[:t]), len(cells)) for t in range(times + 1) for x in product(range(5), repeat=3))


for rule, text in (("opened", "only opened values rename"), ("families", "the same, and a family shows the entries of the first game"), ("all fields", "control, an entry shows once all renamed fields have opened")):
    chance = [best([((L[:t], pattern(rule, L, t)), L[t]) for L in permutations(range(5), 3)]) for t in (1, 2)]
    print(f"{text}: the next unopened value among 4 and among 3 is named with chance {chance[0]} and {chance[1]}, {(must_fail if 'control' in text else word)(chance == [Fr(1, 4), Fr(1, 3)])}")
print("control, with no rule for families a family keeps its entries when a string at the third place opens later:",
      must_fail(all(address("opened", L[:2] + (z,), L, L[:2]) == address("opened", L[:2] + (z,), L, L) for L in permutations(range(5), 3) for z in range(5))))
M = 8
for rule in (lambda x: x, lambda x: (3 * x + 1) % M, lambda x: 5):
    real = sorted((t ^ p, rule(t ^ p) ^ p, t) for t in range(M) for p in range(M))
    print("string, taken key and true link key have one distribution if the taken key is drawn first:", word(real == sorted((x, g, g ^ x ^ rule(x)) for x in range(M) for g in range(M))))
print("control, the true key in place of the taken one:", must_fail(real == sorted((x, g, g) for x in range(M) for g in range(M))))
shown = [((old, tuple(old[c] if c == key else new[c] for c in range(3))), key) for key in range(3) for old in product(range(3), repeat=3) for new in product(range(3), repeat=3)]
print(f"control, all other cells under an open chain value change: the unsent key among 3 is named with chance {best(shown)}, {must_fail(best(shown) == Fr(1, 3))}")

print("\nPart 5. Late names on a toy: 3 keys in a row, 3 rows of bits, two hidden keys, adaptive uses, and classical calls in used rows")
K, X = 3, 3
W = K * X * 2 * 2  # the register: key, row, answer, one bit of memory
cell = lambda k, x: k * X + x


def unitary(rng):
    q, r = np.linalg.qr(rng.normal(size=(W, W)) + 1j * rng.normal(size=(W, W)))
    return q * (np.diag(r) / abs(np.diag(r)))


def norm2(v): return float(np.mean(np.sum(abs(v) ** 2, axis=-1)))
def mean(v, ax): return np.broadcast_to(v.mean(axis=ax, keepdims=True), v.shape)


def at_key(v, a, x, f):
    """Apply f(slice, axis of the cell) on each value of key a. Axes: cells, two keys, register."""
    out = np.empty_like(v)
    for k in range(K):
        ix = [slice(None)] * v.ndim
        ix[K * X + a] = slice(k, k + 1)
        out[tuple(ix)] = f(v[tuple(ix)], cell(k, x))
    return out


def layer(v, used):
    """One query. used maps a row to a list of (key number, value shown at this key)."""
    w = v.reshape(v.shape[:-1] + (K, X, 2, 2)).copy()
    for k in range(K):
        for x in range(X):
            ix = [slice(None)] * w.ndim
            ix[cell(k, x)], ix[-4], ix[-3] = 1, k, x
            plain = w.copy() if used.get(x) else None
            w[tuple(ix)] = w[tuple(ix)][..., ::-1, :].copy()
            for a, val in used.get(x, ()):
                jx = [slice(None)] * w.ndim
                jx[K * X + a], jx[-4], jx[-3] = k, k, x
                w[tuple(jx)] = plain[tuple(jx)][..., ::-1, :] if val else plain[tuple(jx)]
    return w.reshape(v.shape)


def take(v, ax, val):
    ix = [slice(None)] * v.ndim
    ix[ax] = slice(val, val + 1)
    return np.broadcast_to(v[tuple(ix)], v.shape)


def only(v, ax, val):
    out, ix = np.zeros_like(v), [slice(None)] * v.ndim
    ix[ax] = val
    out[tuple(ix)] = v[tuple(ix)]
    return out


def play(seed, real, rows, queries=True):
    """Returns the weights of all leaves and the sums of the proof. real: a use reads the cell; else it writes a fresh value.
    After each of the first two uses a classical call in its row ends the branch if it meets the key."""
    rng = np.random.default_rng(seed)
    U = [unitary(rng) for _ in range(2 * len(rows) + 1)]
    start = np.zeros((2,) * (K * X) + (K, K, W), complex)
    start[..., 0] = 1
    leaves, S = {}, dict(gamma=0.0, free=0.0, cuts=0.0, frozen={}, source={}, layers=[0.0] * len(rows))

    def F(v, a): return v - mean(v, K * X + a)

    def go(v, t, used, count, path):
        if t == len(rows):
            v = v @ U[-1]
            for o in range(W):
                leaves[path + (o,)] = float(np.mean(abs(v[..., o]) ** 2))
            return
        v = v @ U[2 * t]
        after = layer(v, used) if queries else v
        S["layers"][t] += sum(norm2(F(layer(mean(v, K * X + a), used), a)) for a in (0, 1)) if queries else 0
        after = after @ U[2 * t + 1]
        for bit in (0, 1):  # a measured bit names the key of the next use
            w = after.reshape(after.shape[:-1] + (W // 2, 2)).copy()
            w[..., 1 - bit] = 0
            w = w.reshape(after.shape)
            a, x = bit, rows[t]
            off = lambda y: at_key(y, a, x, lambda z, ax: z - mean(z, ax))
            S["gamma"] += norm2(off(w))
            S["free"] += sum(norm2(w - mean(w, cell(k, x))) for k in range(K))
            l = count[a]
            S["frozen"][l] = S["frozen"].get(l, 0.0) + norm2(F(w, a))
            for val in (0, 1):
                use = (lambda y: at_key(y, a, x, lambda z, ax: take(z, ax, val)) / 2 ** 0.5) if real else (lambda y: y / 2 ** 0.5)
                S["source"][l] = S["source"].get(l, 0.0) + norm2(F(use(mean(w, K * X + a)), a))
                y, more, k = use(w), ({**used, x: [(a, val)]}, {**count, a: l + 1}), (t + val) % K
                if t == len(rows) - 1:
                    go(y, t + 1, *more, path + (bit, val))
                    continue
                S["cuts"] += norm2(only(mean(y, K * X + a), K * X + a, k))
                leaves[path + (bit, val, "hit")] = norm2(only(y, K * X + a, k))
                for b in (0, 1):
                    z = only(y - only(y, K * X + a, k), cell(k, x), b)
                    go(np.roll(z, b, axis=-1), t + 1, *more, path + (bit, val, b))

    go(start, 0, {}, {0: 0, 1: 0}, ())
    return leaves, S


def gap(p, q):
    """The largest root of p(E) less the root of q(E), over events cut by the ratio."""
    order, a, b, best = sorted(p, key=lambda z: -p[z] / max(q[z], 1e-300)), 0.0, 0.0, 0.0
    for z in order:
        a, b = a + p[z], b + q[z]
        best = max(best, a ** 0.5 - b ** 0.5)
    return best


ok = [True] * 5
for seed in range(2):
    p, S = play(seed, True, (0, 1, 2))
    q, _ = play(seed, False, (0, 1, 2))
    lay = sum(x ** 0.5 for x in S["layers"])
    ok[0] &= gap(p, q) <= S["gamma"] ** 0.5 + 1e-9
    ok[1] &= S["free"] <= 3 + 1e-9
    ok[2] &= sum(S["source"].values()) <= 2 * S["free"] / K + 1e-9 and all(x <= 4 / K + 1e-9 for x in S["layers"]) and S["cuts"] <= 2 / K + 1e-9
    ok[3] &= all(S["frozen"][l] ** 0.5 <= lay + sum(S["source"][j] ** 0.5 for j in range(l)) + S["cuts"] ** 0.5 + 1e-9 for l in S["frozen"])
    ok[4] &= S["gamma"] ** 0.5 <= (S["free"] / K) ** 0.5 + sum(S["frozen"].values()) ** 0.5 + 1e-9
for text, x in zip(("the roots differ by at most the root of Gamma", "the counts of used rows sum to at most the queries", "sources of uses, layers and classical calls meet their bounds",
                    "each frozen weight meets the sum of its sources", "Gamma meets its two parts"), ok):
    print(text + ":", word(x))
_, S = play(0, True, (0, 1), queries=False)
print("control, with no layer the stopped weight comes from classical calls alone, so a bound without them:", must_fail(S["frozen"][1] ** 0.5 <= S["source"][0] ** 0.5 + 1e-9))
rng = np.random.default_rng(1)
worst = 0.0
for _ in range(20000):
    k = int(rng.integers(2, 9))
    v, e = rng.normal(size=(k, 3)) * rng.random() * 3, np.broadcast_to(rng.normal(size=(1, 3)), (k, 3))
    v = v - v.mean(axis=0)
    hit = np.zeros((k, 3))
    hit[0] = (v + e)[0]
    worst = max(worst, np.mean(np.sum((v - hit + hit.mean(axis=0)) ** 2, axis=1)) / (np.mean(np.sum(v ** 2, axis=1)) + np.sum(e[0] ** 2) / k))
print(f"the sources of classical calls add in squares on 20,000 random vectors, largest ratio {worst:.3f}:", word(worst <= 1 + 1e-9))
trials, keys, m, calls = 20000, 2**12, 64, 16
own = sum(any(rng.integers(keys) == w for _ in range(calls)) for w in rng.integers(keys, size=trials)) / trials
both = sum(bool(set(rng.integers(keys, size=calls)) & set(rng.integers(keys, size=m))) for _ in range(trials)) / trials
print(f"control: {calls} classical calls on keys of 12 bits find a key at the rate {own:.3f} with a row for each use, and {both:.2f} if {m} keys share a row;",
      "the bound for rows of their own must fail there:", must_fail(both <= 2 * calls / keys))
