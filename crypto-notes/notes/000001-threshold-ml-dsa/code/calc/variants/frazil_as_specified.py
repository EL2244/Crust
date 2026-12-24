"""Frazil as specified (proofs/frazil-as-specified.md): each profile, table and position against the conditions of the proof, and the new constants.

Run: python3 frazil_as_specified.py   (it reads specs/frazil.md and code/frazil/src/tables, and needs mpmath)
"""
import re
from fractions import Fraction as Fr
from math import comb, isqrt, log2, prod
from pathlib import Path

from mpmath import ceil, exp, mp, mpf, sqrt

mp.prec = 500
TOP = Path(__file__).resolve().parents[3]
q = 8380417
P = 60392640 * q + 1
# n, k_2, v_2, t_1, t_2, 100 V_s / step^2, G, k_0, level over B, digits of the coin
ROWS = {"3": (17, 43, "8", 48, 59, (260, 170), 128, 4, "9.13", ((4, 27), (5, 32), (5, 37))),
        "2": (18, 86, "8", 48, 59, (260, 170), 16, 1, "9.12", ((4, 27), (4, 31), (4, 35), (5, 40))),
        "2s": (17, 44, "6.8", 47, 59, (310, 172), 32, 1, "9.14", ((4, 27), (4, 31), (4, 35), (4, 39)))}
SMALL, LARGE = (31, 37, 41, 43, 47), (41, 43, 47, 53, 59)
say = lambda good, text: print(("ok   " if good else "FAIL ") + text)
prime = lambda x: x > 1 and all(x % d for d in range(2, isqrt(x) + 1))
lg = lambda x: log2(x.numerator) - log2(x.denominator)
count = lambda p: next(n for n in range(1, 99) if p ** n >= 2 ** 256)


def level(row, n0, M0):
    n, _, v2, *_, lv, _ = ROWS[row]
    eta = mpf("10.9") * sqrt(n0) / 2 ** 22 + mpf(25 * (n0 + 1)) / P if row == "3" else mpf("10.9") * sqrt(n0 * (mpf(2) ** -44 + mpf(7450) / M0 ** 2)) + mpf(448) / M0
    return int(ceil((mpf(lv) * 3140 * sqrt(mpf(v2) / 3) / 2 ** n + eta) * 2 ** 40))


def chain(row, part, h, half):
    """The index m and the last weight of the chain of section 5, and whether its width reaches that of the proof."""
    n, k2, _, _, _, hid, *_ = ROWS[row]
    ring, k = n - part + half, (12 * k2, k2)[part]
    W = hid[part] * 4 ** half * (k * q) ** 2 + (3200 * 1183 ** 2, 100 * 1200 ** 2)[part] * 4 ** ring
    want, a = -(-W // (17424 * h)), [1, 6]
    while len(a) < 20:
        a.append(7 * a[-1] - a[-2])
    m = max(i for i in range(20) if sum(x * x for x in a[:i]) < want)
    last = isqrt(want - sum(x * x for x in a[:m]) - 1) + 1
    return m, last <= a[m] and 17424 * h * (sum(x * x for x in a[:m]) + last * last) >= W


def profile(T, N, f, kappa, row, last, T1, T2, r, lam):
    """The conditions of section 1 of the proof, of the slots and of key generation. It gives those that fail."""
    n0, G = comb(N, f), ROWS[row][6]
    primes = LARGE if N == 25 else SMALL
    field = 4 if N + kappa - 1 == 3 else 16 if N + kappa - 1 <= 15 else 256
    arcs = {-(-G * (2 ** 40 * (2 * d + 5) + 2 * last * lam) // (2 ** 41 * last)) % G for d in range(last)} if last else range(G)
    chains = [chain(row, a, (T1, T2)[a] - f, h) for h in (0, 1) for a in (0, 1)]
    tests = {"sizes": 2 * f + 1 <= T <= N <= 25 and 2 * T - N > f,
             "panels": f + 1 <= T1 <= N and f + 1 <= T2 <= N and r <= 14,
             "slots": kappa <= min(N - 2 * f, f + 1) and N + kappa <= field and (kappa == 1) == (N <= 3 * f),
             "primes": primes == (SMALL if n0 < 2 ** 15 else LARGE) and min(primes) > N,
             "row": row != "2s" or n0 < 2 ** 15,
             "last prime": row == "3" or prime(last) and (151 if row == "2s" else 61) <= last <= 211 and last > max(primes) and last ** count(last) < 2 ** 264,
             "arcs": len(arcs) == G,
             "level": lam == level(row, n0, prod(primes)),
             "chains": all(good for _, good in chains) and chains[0][0] <= 11 and chains[1][0] <= 10 and chains[2][0] <= 11 and chains[3][0] <= 10,
             "no wrap": n0 * (2 ** 26 - 1) + 8 < P,
             "cut terms": 4 ** 8 >= 512 * T1}
    return [k for k, v in tests.items() if not v], [m for m, _ in chains]


print("1. Profiles. T of N, f; form | tests that fail | indices of the chains, then with half integers")
text, rows = (TOP / "specs" / "frazil.md").read_text(), []
for T, N, f, k, a, b, r, lam, row, last, c, d, s, mu in re.findall(r"\| (\d+) of (\d+), (\d+) \| (\d+) \| (\d+), (\d+), (\d+); ([\d,]+) \| (\w+), (\d+); (\d+), (\d+), (\d+); ([\d,]+) \|", text):
    num = lambda *x: [int(y.replace(",", "")) for y in x]
    rows += [(*num(T, N, f, k), "3", 0, *num(a, b, r, lam)), (*num(T, N, f, k), row, *num(last, c, d, s, mu))]
for x in rows:
    bad, ms = profile(*x)
    say(not bad, "%d of %d, %d; row %s | %s | %s" % (*x[:3], x[4], ", ".join(bad) or "none", ms))
say(len(rows) == 22, "the table has eleven rows in two forms")
T, N, f, k, row, last, a, b, r, lam = rows[-1]
say(profile(T, N, f, k, row, last, a, b, r, lam - 1)[0] == ["level"] and "sizes" in profile(T - 1, N, f, k, row, last, a, b, r, lam)[0] and "panels" in profile(T, N, f, k, row, last, f + 1, 26, r, lam)[0],
    "controls: a level less one, 16 signers and a panel of 26 are refused")
say(all(count(p) <= 52 and p ** count(p) < 2 ** 264 for p in SMALL + LARGE) and prod(LARGE) < 2 ** 32, "a vector for a prime has at most 52 values and fits 33 bytes, and M_0 fits four")

say((P - 1) % 6 == 0 and pow(31, (P - 1) // 2, P) != 1 and pow(31, (P - 1) // 3, P) != 1 and all(P % d for d in range(2, isqrt(P) + 1)), "P is prime, 6 divides P - 1, and 31 is no square and no cube modulo P")

print("\n2. Positions, in blocks of 16 bytes, for 25 holders and 9 garblers")
spans = {"attempt": [(0, 320), (320, 64), (384, 64), (448, 64), (512, 64)] + [(576 + 26 * i, 26) for i in range(9)],
         "kit": [(0, 1)] + [(1 + 4 * i, 4) for i in range(25)] + [(128 + 3 * i, 3) for i in range(25)] + [(224 + 3 * i, 3) for i in range(25)],
         "coin": [(0, 4)] + [(4 + 6 * i, 6) for i in range(25)]}
for name, s in spans.items():
    s.sort()
    say(all(a + l <= b for (a, l), (b, _) in zip(s, s[1:] + [(4352, 0)])), "%s: %d values apart, up to block %d of 4,352" % (name, len(s), sum(s[-1])))
say(1280 * 4 == 320 * 16 and 256 * 4 == 128 * 8 == 64 * 16 and 52 * 8 == 26 * 16 and 6 * 8 == 3 * 16, "the sizes in bytes fill these blocks")
say((4352 * 3 * 2 ** 20 + 26 * 25) // 68 < 2 ** 28, "pages of pieces have numbers under 2^28, and pages of spares from 2^64 on")

print("\n3. Tables of the crate against the masses of the proof, on exact integers")
src = "".join((TOP / "code" / "frazil" / "src" / "tables" / x).read_text() for x in ("data.rs", "deeper.rs"))
const = {k: eval(v) for k, v in re.findall(r"const (\w+): \[.*?\] = (\[.*?\]);", src)}


def gauss(var, bits, size, half=0, lead=None):
    w = lambda x: exp(-(mpf(x) + mpf(half) / 2) ** 2 / (2 * var))
    norm = sum(w(x) for x in range(-300, 300))
    m = [int((1 + (x > 0 or half)) * w(x) / norm * 2 ** bits) for x in range(size)]
    if lead:
        m = [v >> max(v.bit_length() - lead, 0) << max(v.bit_length() - lead, 0) for v in m]
    return [2 ** bits - sum(m[1:])] + m[1:]


def nearest(w, bits):
    m = [int(v / sum(w) * 2 ** bits + mpf(1) / 2) for v in w]
    return [2 ** bits - sum(m[1:])] + m[1:]


def by_cells(cells, t):
    m = [0] * len(cells)
    for j, (th, a) in enumerate(cells):
        assert th < 2 ** t
        m[j], m[a] = m[j] + th, m[a] + 2 ** t - th
    return m


def by_rows(flat, size, first, t, unit, m):
    """Adds rows first, first + 1, ...: a cell of row g weighs unit 2^(t - g), and one of row t + 1 weighs unit."""
    for i, x in enumerate(flat):
        m[x] += unit << max(t - first - i // size, 0)
    return m


for row, up in (("3", "THREE"), ("2", "TWO"), ("2s", "SMALL")):
    n, k2, v2, t1, t2, _, G, k0, _, digits = ROWS[row]
    good = True
    for a, (var, t, w) in enumerate(((mpf(v2) / 3, t1, 4), (mpf(v2), t2, 5)), 1):
        want = gauss(var, t + w - 1, 2 ** w, 0, 57 if (a, v2) == (2, "8") else None)
        flat = const["%s_ROWS_%d" % (up, a)]
        good &= len(flat) == (t + 1) * 2 ** (w - 1) and by_rows(flat, 2 ** (w - 1), 1, t, 1, [0] * 2 ** w) == want == by_cells(const["%s_CELLS_%d" % (up, a)], t - 1)
    u, at = mpf(4) ** n / (mpf(v2) / 3 * 12 * k2 * q) / 2 ** 22, 1
    for i, (w, t) in enumerate(digits, 1):
        good &= by_cells(const["%s_DIGIT_%d" % (up, i)], t) == nearest([exp(-u * 2 ** at * j) for j in range(2 ** w)], w + t)
        at += w
    r, cap = exp(-u * 2 ** at), G - 1 - k0
    good &= 2 ** at * G == 2 ** 22 and by_cells(const[up + "_TOP"], 44) == nearest([r ** j * (1 - r) for j in range(cap)] + [r ** cap], 44 + G.bit_length() - 1) + [0] * k0
    say(good, "row %s: rows and cells of both parts, the digits and the top of the coin" % row)
for up, v2, half in (("WHOLE", "8", 0), ("HALF", "8", 1), ("SMALL_WHOLE", "6.8", 0), ("SMALL_HALF", "6.8", 1)):
    good = True
    for a, (var, t, w) in enumerate(((mpf(v2) / 3, 52, 4), (mpf(v2), 64, 5)), 1):
        want = gauss(var, t + w - 1, 2 ** w, half, 56 if (a, v2, half) == (2, "8", 0) else None)
        own, other, deep = (const["%s_%s_%d" % (up, x, a)] for x in ("OWN", "HALVES", "DEEP"))
        m = by_rows(deep, 2 ** (w - 1), 18, t, 1, by_rows(own, 2 ** (w - 2), 1, t, 2, [0] * 2 ** w))
        for g, x in enumerate(other):
            m[own[g * 2 ** (w - 2)]] -= 1 << (t - 1 - g)
            m[x] += 1 << (t - 1 - g)
        good &= len(own) == 17 * 2 ** (w - 2) and len(deep) == (t - 16) * 2 ** (w - 1) and m == want == by_cells(const["%s_CELLS_%d" % (up, a)], t - 1)
    say(good, "deeper tables at the variance %s on %s integers: own rows, halves, deep rows and cells" % (v2, ("whole", "half")[half]))

def shared(up, a, t, w):
    """The logarithm of the bound on the levers over its order less one, for a group of 64 places with five deep coins, on the filling of the crate."""
    m, low = by_cells(const["%s_CELLS_%d" % (up, a)], t - 1), by_rows(const["%s_DEEP_%d" % (up, a)], 2 ** (w - 1), 18, t, 1, [0] * 2 ** w)
    unit, z = mpf(2) ** -(t + w - 1), mpf(2) ** -17
    assert sum(low) * unit == z
    r = [(x - y) * unit + z * (j == 0) for j, (x, y) in enumerate(zip(m, low))]
    phi = sum(x ** 4096 * (y * unit) ** -4095 for x, y in zip(r, m) if x)
    return mp.log1p(sum(comb(x - 1, 4) * z ** 5 * (1 - z) ** (x - 5) * (phi ** (64 - x) - 1) for x in range(5, 64))) / 4095


price = [20 * shared(up, 1, 52, 4) + 24 * shared(up, 2, 64, 5) for up in ("WHOLE", "HALF", "SMALL_WHOLE", "SMALL_HALF")]
say(max(price) < mpf(2) ** mpf("-71.4"), "shared coins on these four fillings, log2 of the price for a nonce: " + ", ".join("%.2f" % mp.log(x, 2) for x in price))
cells = list(const["THREE_CELLS_1"])
cells[3] = (cells[3][0] + 1, cells[3][1])
say(by_cells(cells, 47) != gauss(mpf(8) / 3, 51, 16), "control: one threshold raised by one is refused")

print("\n4. Constants, as base-2 logarithms")
room = lambda m, bits: Fr(2 ** bits - m * ((2 ** bits - 1) // m), 2 ** bits)
spare = {"P": room(P, 64) ** 17, "small M_0": room(prod(SMALL), 64) ** 17, "large M_0": room(prod(LARGE), 64) ** 17, "q": Fr(2 ** 23 - q, 2 ** 23) ** 33}
say(max(spare.values()) < Fr(1, 2 ** 265), "all spares of a string are refused: " + ", ".join("%s %.1f" % (k, lg(v)) for k, v in spare.items()))
state = [Fr(1)] + [Fr(0)] * 49      # the signs that are placed so far
for _ in range(248):
    new = [Fr(0)] * 50
    for s, x in enumerate(state):
        hit = Fr(208 + s, 256) if s < 49 else Fr(0)
        new[s] += x * (1 - hit)
        if s < 49:
            new[s + 1] += x * hit
    state = new
short = 1 - state[49]
say(short < Fr(1, 2 ** 420), "256 bytes give fewer than 49 signs: %.1f" % lg(short))
miss = Fr(2 ** 23 - q, 2 ** 23)
fill = 30 * sum(comb(336, j) * miss ** j * (1 - miss) ** (336 - j) for j in range(81, 337))
say(fill < Fr(1, 2 ** 500), "336 candidates do not fill one of 30 polynomials: %.1f" % lg(fill))
say(Fr(5632 + 134, P) < Fr(1, 2 ** 36), "a zero under one of 5,766 digits: %.2f" % lg(Fr(5766, P)))
call = {"a batch": 14 * Fr(2, 2 ** 256) + Fr(2, P ** 6), "key generation": 14 * (Fr(1, 2 ** 256) + Fr(1, q ** 11) + Fr(1, P ** 6))}
say(max(call.values()) < Fr(1, 2 ** 249), "the check, for each call: " + ", ".join("%s %.2f" % (k, lg(v)) for k, v in call.items()))
item = max(1280 + 256 + 52 * 9, 2 + 12 * 25) + 2 + 52 * 25 + 6 * 25
nodes = lambda w: 0 if w == 1 else 2 * (w // 2) - 1 + nodes((w + 1) // 2)
run = 5766 + 5632 + 129 + 6 * nodes(9) + 4 * nodes(49) + 17 * (14 * 6 + 1 + 2 * 25)
say(item < 2 ** 12 and run < 2 ** 14, "strings with spares under one seed: %d for an attempt or kit with its batch, %d for a run of key generation" % (item, run))
for name, sets in (("one hidden set", 1), ("all 1,081,575 sets", comb(25, 8))):
    total = 2 ** 128 * Fr(1, 2 ** 420) + Fr(3 * 2 ** 256, 2 ** 512) + sets * (2 ** 12 * 2 ** 70 + 2 ** 14 * 2 ** 30) * Fr(1, 2 ** 265)
    print("     the added term at 2^128 calls, 2^70 attempts and kits and 2^30 runs, %s: %.1f" % (name, lg(total)))
