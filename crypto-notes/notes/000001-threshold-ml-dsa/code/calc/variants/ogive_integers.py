"""Checks the integer program of the score and the rows in integers of code/ogive against proofs/ogive.md.

Run: python3 ogive_integers.py            (under a minute)
     python3 ogive_integers.py --vectors  writes code/ogive/vectors/score.txt, which a test of the crate meets
It reads rows and constants from the crate. The laws of counts are taken in closed form at 400 bits. Each check has a control that fails.
"""
import random
import re
import sys
from fractions import Fraction
from hashlib import shake_256
from math import factorial, isqrt
from pathlib import Path

from mpmath import erfc, exp, floor, log, mp, mpf, sqrt

from _ogive import alias

mp.prec = 400
CRATE, ok = Path(__file__).resolve().parents[2] / "ogive", []
ints = lambda s: [int(x.replace("_", "")) for x in re.findall(r"\d[\d_]*", s)]
text = (CRATE / "src/params.rs").read_text()
flat = ints(text[text.index("const THREE"):].split("= [", 1)[1].split("];")[0])
ROWS = [dict(zip("number n p1 p2 v hid grid g bits a bnd level".split(), flat[i:i + 12])) for i in range(0, len(flat), 12)]
text = (CRATE / "src/score.rs").read_text()
RL, RS, K3, K4 = [x for name in ("const RL", "const RS", "const KAP") for x in ints(text[text.index(name):].split("=", 1)[1].split(";")[0])]
LN2, V0, VAR, lg = log(2), 1183**2, 2**31 * (1 + 2**28 + 2**56 + 2**84), lambda x: float(log(x, 2))
UNIT = LN2 / 2**65
D2 = VAR * UNIT**2      # the square of the deviation of the first pad value


def check(name, holds, control):
    ok.append(bool(holds) and not control)
    print("ok  " if ok[-1] else "FAIL", name, flush=True)


# The program, as specs/ogive.md gives it.
def constants(r): return ((RL >> 2) // (6 * 10**8) * (2 * 10**5 * r["level"] + 3 * r["bnd"]**2) >> 60, (RL >> 14) // (96 * r["v"]), 288 * r["v"] * r["bnd"]**2, RS // (225 * 10**6 * r["v"]))
def mul(a, b): return 2 * (a >> 64) * (b >> 64) + ((a >> 64) * (b % 2**64) >> 63) + ((a % 2**64) * (b >> 64) >> 63)


def dither(g, u, terms=20):
    z, p = mul(u << 63, {3: K3, 4: K4}[g]), RL // terms
    for k in range(terms - 1, 0, -1):
        p = RL // k - mul(p, z)
    return mul(p, z) >> 62


def total(r, P, S, second, u, terms=20):
    c0, k1, m0, k2 = constants(r)
    square = (m0 - 10**8 * S) * k2 - 2**118
    assert 2**118 <= square < 2**128 - 2**118 and abs(P * k1) < 2**127 and abs(isqrt(square) * second) < 2**127
    return c0 + (P * k1 >> 48) - (isqrt(square) * second >> 59) + dither(r["g"], u, terms)


def exact(r, P, S, second, u):
    B2, nu2 = mpf(r["bnd"])**2 / 10**8, mpf(S) / (288 * r["v"])
    return (mpf(r["level"]) / 3000 + B2 / 2 + mpf(P) / (96 * r["v"])) / UNIT - sqrt((B2 - nu2) / D2 - 1) * second + 2**65 * log(1 + mpf(u) / 2**64 * (mpf(2)**(mpf(1) / 2**r["g"]) - 1), 2)


# Rime's sampler (specs/rime.md, section 9) on four lanes.
THETA, TAN, ONE = (26000000, 750000, 75000, 15500, 5200, 1950, 920, 600, 360, 260, 0), (1, 2, 16, 272, 7936, 353792, 22368256, 1903757312, 209865342976, 29088885112832), 2**256


def ladder(top):
    J = next(j for j in range(99) if top <= 496 * 4**j)
    m = [next(k for k in range(4, 15) if top >= THETA[k - 4] * (4**l + 2)) for l in range(J)]
    return J, [m[0] + m[0] % 2] + m[1:]


def table(top):
    (J, m), mu = ladder(top), lambda a, b: a * b >> 256
    s = [sum(m[l] * 4**(r * l) for l in range(J)) for r in range(11)]
    w, c, d = ONE * 4**(J + 1) // (4 * top - s[1]), {r: ONE * TAN[r - 1] * s[r] // (factorial(2 * r) * 4**(r * (J + 1))) for r in range(2, 11)}, [ONE, 0]
    for n in range(2, 11):
        d.append(sum(r * mu(c[r], d[n - r]) for r in range(2, n + 1)) // n)
    a = u = ONE
    for i in range(1, 81):
        u = -mu(u, w) // (2 * i)
        a += u
    e, b, p = ONE, mu(a, a), []
    for y in range(256):
        if y * y * 4**J > 144 * top:
            break
        h0, h1, t = ONE, y * w, ONE
        for n in range(1, 20):
            h0, h1 = h1, mu(y * h1 - n * h0, w)
            t += (-1)**((n + 1) // 2) * mu(d[(n + 1) // 2], h1) * (n % 2)
        p.append(mu(e, t) * (2 if y else 1))
        e, a = mu(e, a), mu(a, b)
    n = [x * 2**104 // sum(p) for x in p] + [0] * (256 - len(p))
    n[0] = 2**104 - sum(n[1:])
    thr, al, small, large = [0] * 256, list(range(256)), [y for y in range(256) if n[y] < 2**96], [y for y in range(256) if n[y] >= 2**96]
    while small:
        x, g = small.pop(), large.pop()
        thr[x], al[x], n[g] = n[x], g, n[g] - (2**96 - n[x])
        (small if n[g] < 2**96 else large).append(g)
    return thr, al


def pads(stream):
    (J, m), (thr, al), out = ladder(2**31), table(2**31), []
    levels = [l for l in range(J) for _ in range(m[l])]
    b = stream(8 * (369 + 4 * len(levels)))
    for i in range(8):
        X = sum((b[8 * x + i // 8] >> i % 8 & 1) << x for x in range(len(b) // 8))
        bits = lambda at, count: sum((X >> at + 4 * r & 1) << r for r in range(count))
        idx = bits(0, 8)
        size = idx if bits(36, 36) * 2**60 + (X >> 180 ^ X >> 240 ^ X >> 303) % 2**60 < thr[idx] else al[idx]
        out.append(2**J * size * (1 - 2 * (X >> 32 & 1)) + sum((X >> 369 + 4 * r & 1) << l for r, l in enumerate(levels)) - sum(2**l for l in levels) // 2)
    return [sum(x << 14 * r for r, x in enumerate(out[at:at + 4])) for at in (0, 4)]


reach = lambda v: isqrt(144 * v) + 7 * 2**ladder(v)[0]      # a bound on the size of a value of Sample
PAD = reach(2**31) * (1 + 2**14 + 2**28 + 2**42)
most_s = lambda r: 288 * r["bnd"]**2 * (r["v"] - V0) // 10**8
most_p = lambda r: 32 * isqrt(2816 * 32 * r["v"] * most_s(r)) + 32


def inputs(r, rng, count):
    ends = [(P, S, g, u) for P in (-most_p(r), 0, most_p(r)) for S in (0, most_s(r)) for g in (-PAD, PAD) for u in (0, 2**64 - 1)]
    return ends + [(rng.randint(-most_p(r), most_p(r)) >> rng.randrange(12), rng.randint(0, most_s(r)), rng.randint(-PAD, PAD), rng.getrandbits(64)) for _ in range(count)]


def vectors():
    rng, out = random.Random(2), []
    value = lambda a, one, two: [(a * p * p + p) % (one if p < 1280 else two) - (one if p < 1280 else two) // 2 for p in range(2816)]
    wt = lambda x, y: sum(a * b * (1 if p < 1280 else 32) for p, (a, b) in enumerate(zip(x, y)))
    for r in ROWS:
        k = r["number"]
        out.append(f"constants {k} = " + " ".join(map(str, constants(r))))
        out += [f"total {k} {P} {S} {g} {u} = {total(r, P, S, g, u)}" for P, S, g, u in inputs(r, rng, 6)[k % 4::4]]
        name = f"noise {k}"
        out.append(f"{name} = " + " ".join(map(str, pads(shake_256(name.encode()).digest) + [int.from_bytes(shake_256(b"dither").digest(8), "little")])))
        for a in (3, 5 + k):
            y, w, g1, g2, u = value(a, 200001, 40001), value(a + 2, 201, 151), rng.randint(-2**59, 2**59), rng.randint(-2**59, 2**59), rng.getrandbits(64)
            out.append(f"count {k} {a} {g1} {g2} {u} = {total(r, wt(y, w), wt(w, w), g2, u) - g1 >> 65 - r['g']}")
        c, X = [(-1)**(p // 5) * (p % 5 == 0 and p < 245) for p in range(256)], value(k, 13, 13)
        W = [sum(c[j] * X[l + (p - j) % 256] * (1 if j <= p else -1) for j in range(0, 245, 5)) for l in range(0, 2816, 256) for p in range(256)]
        out.append(f"shifted {k} {k} {g1} {g2} {u} = {total(r, wt(y := value(k, 200001, 40001), W), wt(W, W), g2, u) - g1 >> 65 - r['g']}")
    for n in range(1, 5):      # n lanes of each string tie with the threshold of one cell on the high bits, so the low bits decide, and four ties fail
        idx = 3 * n
        hi, b = table(2**31)[0][idx] >> 60, bytearray(shake_256(b"tie").digest(5320))
        for at, bit in [(p + 4 * r, idx >> r & 1) for p in range(n) for r in range(8)] + [(36 + p + 4 * r, hi >> r & 1) for p in range(n) for r in range(36)]:
            b[8 * at:8 * at + 8] = bytes([255 * bit]) * 8
        out.append(f"tie 1 {n} {idx} {hi} = " + (" ".join(map(str, pads(lambda size: bytes(b)))) if n < 4 else "fails"))
    return "# Values of the program of the score, from calc/variants/ogive_integers.py. The name of a line holds the row and the inputs.\n" + "\n".join(out) + "\n"


if "--vectors" in sys.argv:
    (CRATE / "vectors").mkdir(exist_ok=True)
    sys.exit(not (CRATE / "vectors/score.txt").write_text(vectors()))


# The laws of counts.
def law(B, level, g):
    """The masses of floor(t + dither), for t = (level / 3 - score) / step and a score N(-B^2 / 2, B^2)."""
    u = LN2 / 2**g
    mean, dev, rho, out = (level / 3 + B * B / 2) / u, B / u, exp(-u), {}
    mass = lambda a, b, m: (erfc((a - m) / dev / sqrt(2)) - erfc((b - m) / dev / sqrt(2))) / 2 if a > m else (erfc((m - b) / dev / sqrt(2)) - erfc((m - a) / dev / sqrt(2))) / 2
    for k in range(int(mean - 30 * dev) - 2, int(mean + 30 * dev) + 3):
        cell = mass(k, k + 1, mean)
        stay = (rho**(mean - k) * exp((u * dev)**2 / 2) * mass(k, k + 1, mean - u * dev**2) - rho * cell) / (1 - rho)
        out[k], out[k + 1] = out.get(k, 0) + stay, cell - stay
    return out


def add(a, b):
    out = {}
    for i, x in a.items():
        for j, y in b.items():
            out[i + j] = out.get(i + j, 0) + x * y
    return out


def span(x):
    """The greatest lo and the least hi with tails of at most 2^-200 below lo and above hi."""
    under = lambda keys: next(k for i, k in enumerate(keys) if sum(x[j] for j in keys[:i + 1]) > mpf(2)**-200)
    return under(sorted(x)), under(sorted(x, reverse=True))


def terms(r):
    B, level, rho = mpf(r["bnd"]) / 10**4, mpf(r["level"]) / 1000, mpf(2)**(-mpf(1) / 2**r["g"])
    one = law(B, level, r["g"])
    two = add(one, one)
    (cut, top), lack = span(two), {n: sum(x * (rho**(n + k) - 1) for k, x in one.items() if n + k < 0) for n in two}
    flat_ = sum(two[n] * lack[n] for n in two)
    omega = lambda a: max(sum(two[n] * ((1 + lack[n])**a - 1) for n in two if n >= cut), (1 + flat_)**a - 1)
    loss = lambda a: 204 / a + 2**70 * log(1 + 1.21 * 1.01 * omega(a), 2) / a + 0.033
    order = r.get("order") or min(range(16, 257, 8), key=loss)
    return dict(range=span(add(two, one)), reserve=V0 * B * B / r["v"] / D2, order=order, loss=float(loss(order)), h=(1 + lack[cut])**order - 1, omega=omega(order),
                q=min(rho**top * exp(-level / 3) / (1 + lack[top]), exp(-level) / (1 + flat_)), mean=sum(x * rho**k for k, x in one.items()) * exp(level / 3))


print("1. Constants")
true = lambda d: [int(floor(x)) + d for x in (2**127 / LN2, mpf(2)**(126 + 115) / (LN2**2 * VAR), 2**127 * (mpf(2)**0.125 - 1), 2**127 * (mpf(2)**0.0625 - 1))]
check("RL, RS and KAP are their reals, rounded down", [RL, RS, K3, K4] == true(0), [RL, RS, K3, K4] == true(1))
print(f"RL = {RL}\nRS = {RS}\nKAP = {K3}, {K4}\nladder at 2^31: {ladder(2**31)}, {369 + 4 * sum(ladder(2**31)[1])} words; a pad value is under 2^{lg(PAD):.2f}; D2^2 = {float(D2):.4e}")
check("a value of Sample in a nonce lies within 13 deviations", all(reach(v)**2 < 169 * v for r in ROWS for v in (r["v"], 32 * r["v"])), all(reach(r["v"])**2 < 144 * r["v"] for r in ROWS))
stored = (CRATE / "vectors/score.txt").read_text()
check("the vector file holds the values of this program", stored == vectors(), stored == vectors().replace("1", "2", 1))

print("\n2. The program against exact values, on 24 corners and 300 random inputs of each row")
rng = random.Random(1)
err = lambda t, count: [total(r, *x, t) - exact(r, *x) for r in ROWS for x in inputs(r, rng, count)]
e = err(20, 300)
check(f"each error lies under 9 units (seen: {float(min(e)):.2f} to {float(max(e)):.2f}), and not with ten terms of the series", max(map(abs, e)) < 9, max(map(abs, err(10, 0))) < 2**7)
print(f"largest sizes, in bits: S {max(lg(most_s(r)) for r in ROWS):.1f}, P {max(lg(most_p(r)) for r in ROWS):.1f}, K1 {max(lg(constants(r)[1]) for r in ROWS):.1f}, M0 {max(lg(constants(r)[2]) for r in ROWS):.1f}, "
      f"M0 K2 {max(lg(constants(r)[2] * constants(r)[3]) for r in ROWS):.2f}, x' {max(lg(abs(total(r, *x))) for r in ROWS for x in inputs(r, rng, 0)):.1f}; D1/D2 at most {max(float(sqrt(r['bnd']**2 / D2 / 10**8 - 1)) for r in ROWS):.1f}")

print("\n3. The number E")
for g in (3, 4):
    thr, other, _ = alias(g)
    low = [Fraction(thr[i] + (2**80 - thr[i]) * (other[i] == i) + sum(2**80 - thr[j] for j in range(2**g) if other[j] == i != j), 2**(80 + g)) for i in range(2**g)]
    ratio = lambda rho: max(mpf(x.numerator) / x.denominator / (2 * (1 - rho) * rho**i) - 1 for i, x in enumerate(low))
    rho = mpf(2)**(-mpf(1) / 2**g)
    check(f"g = {g}: the masses sum to 1 and exceed the ideal ones by 2^{lg(ratio(rho)):.2f} at most", sum(low) == 1 and ratio(rho) < mpf(2)**-77.9, ratio(rho * (1 + mpf(2)**-70)) < mpf(2)**-77.9)

print("\n4. The five conditions. row | range within -lo to hi | zeta B^2 / D2^2 | order, bits lost | log2 h, log2 Omega | q")
T = {r["number"]: terms(r) for r in ROWS}
edge = lambda r: (-r["a"] * 2**r["g"], 2**r["bits"] - 1 - r["a"] * 2**r["g"])
for r in ROWS:
    t = T[r["number"]]
    print(f"{r['number']} | {t['range'][0]} to {t['range'][1]} within {edge(r)[0]} to {edge(r)[1]} | {float(t['reserve']):.2f} | {t['order']}, {t['loss']:.2f} | {lg(t['h']):.1f}, {lg(t['omega']):.1f} | {float(t['q']):.4f}")
every = lambda f, **k: all(f(r, T[r["number"]]) for r in ROWS)
bad = lambda f, **k: f(x := dict(ROWS[2], **k), terms(x))
check("the law of a count has the mean of Lemma 1 of the parent", every(lambda r, t: abs(t["mean"] - 1) < mpf(2)**-300), every(lambda r, t: abs(t["mean"] - 1.001) < 1e-4))
for name, f, spoil in (("both tails under 2^-200 and the range inside", lambda r, t: edge(r)[0] <= t["range"][0] and t["range"][1] <= edge(r)[1], dict(level=1500)),
                       ("D2^2 < zeta B^2 / 2", lambda r, t: t["reserve"] > 2, dict(bnd=500)), ("h < 2^130", lambda r, t: t["h"] < 2**130, dict(order=256)),
                       ("Omega > 2^-70", lambda r, t: t["omega"] > mpf(2)**-70, dict(level=2600)), ("q >= 0.008", lambda r, t: t["q"] >= 0.008, dict(level=3000)),
                       ("at most 2.3 bits lost", lambda r, t: t["loss"] < 2.3, dict(level=1400))):
    check(name, every(f), bad(f, **spoil))
small = (3 * 2**70 + 1) * (2824 * mpf(2)**-92.43 + mpf(2)**-118.1 + mpf(2)**-137 + mpf(2)**-92 + mpf(2)**-90) + 6 * 2**70 * 640 * mpf(2)**-105.1
check(f"Lambda_s on cells is {float(small):.5f}, under 0.002", small < 0.002, 2 * small < 0.002)
sys.exit(not all(ok))
