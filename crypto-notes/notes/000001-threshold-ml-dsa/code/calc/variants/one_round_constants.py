"""Constants of the padded test and the program for its roots (proofs/one-round-on-seeds.md).

Run:  python3 one_round_constants.py   (about five minutes)

The test of Frazil holds a term that is quadratic in the challenge. A pad of 256 hidden places, shifted by c s_a with
s_a^2 = C - Gamma at each root of X^256 + 1, makes this term a constant. Printed sections 1 to 3 redo Frazil's constants for all challenges,
section 4 bounds the error of a rounded s_a, section 5 runs the binary program that makes it, and section 6 reads the pass rate.
This form has no filter on the challenge and takes the best offset, so section 7 measures its own chance of the format.
"""
from math import comb, isqrt, prod
from pathlib import Path

FILE = Path(__file__).resolve().parent / "moulin_tables_constants.py"
SRC = FILE.read_text()
exec(SRC.split('print("1. The prime')[0].replace("__file__", "str(FILE)"))
part = lambda a, b: a + SRC.split(a)[1].split(b)[0]
for a, b in (("def rows_table", 'print("\\n2.'), ("ld = lambda", 'print("\\n3.'), ("def coin(", "def walk("), ("def lost(", 'print("\\n4.')):
    exec(part(a, b))
mp.prec, N, V1, V2, CAP0, PHI, EDGE = 400, 18, mpf(8) / 3, mpf(8), 138100, 34, 2.0 ** -14
CAPS, K2, PRIMES, SIZES = (260000, 296000, 350000), (90, 92), lambda n0: (199, 211, 223) if n0 < 2 ** 15 else (241, 251, 257), (4, 120, 715, 1081575, 5200300)
DIGITS[64] = ((5, 28), (5, 33), (5, 38))
steps = lambda k2: (6 * k2 * q / 2 ** (N - 1), k2 * q / 2 ** (N - 1))
tw = np.exp(1j * np.pi * np.arange(256) / 256)
spec = lambda s: (lambda f: f[..., :5, :].sum(-2) + 12 * f[..., 5:, :].sum(-2))(abs(np.fft.fft(s * tw)) ** 2)

print("1. The key test: Gamma at most C at each root, and Gamma_0 at most 138,100")
top, zero = map(np.concatenate, zip(*((g.max(1), g.mean(1)) for g in (spec(rng.integers(-4, 5, (4000, 11, 256))) for _ in range(10)))))
KEEP = {C: float(((top <= C) & (zero <= CAP0)).mean()) for C in CAPS}
check("C = " + ", ".join(f"{C:,} keeps {x:.3f}" for C, x in KEEP.items()) + f" of stock keys; the second test alone removes {1 - float((zero <= CAP0).mean()):.3f}",
      all(abs(x - y) < 0.02 for x, y in zip(KEEP.values(), (0.1, 0.5, 0.89))))
left = {0: 1.0}
for m in range(64):      # the chance of each count of refused bytes, while fewer than 49 are taken
    new = {}
    for r, p in left.items():
        if m - r >= 49:
            new[r] = new.get(r, 0) + p
            continue
        no = (255 - (207 + m - r)) / 256
        new[r], new[r + 1] = new.get(r, 0) + p * (1 - no), new.get(r + 1, 0) + p * no
    left = new
OVER = sum(p for r, p in left.items() if r > 15)
check(f"64 bytes hold fewer than 49 positions with chance {OVER:.2e}", abs(OVER / 4.4e-4 - 1) < 0.05)

print("\n2. The tables under the test, for each challenge of weight 49")
TAB = {1: rows_table(48, V1, 16, 3), 2: rows_table(59, V2, 32, 4)}


def pad_ratio(tab, var, most):
    """A bound on |E exp(-(2 x t + t^2) / 2 var) - 1| / t^2 for all real t up to most: what the table lacks off 0, and the ripple of the lattice."""
    norm = sum(mexp(-mpf(x * x) / (2 * var)) for x in range(-200, 201))
    lack = [2 * mexp(-mpf(x * x) / (2 * var)) / norm - (mpf(tab[0][x]) / 2 ** tab[1] if x < len(tab[0]) else 0) for x in range(1, 200)]
    assert min(lack) >= 0
    return float(sum(d * (mp.cosh((x + 1) * most / var) - 1) for x, d in enumerate(lack)) / most ** 2 + 4.04 * mp.pi ** 2 * mexp(-2 * mp.pi ** 2 * var))


direct = lambda tab, var, t: float(sum(mpf(m) / 2 ** tab[1] * mp.cosh(x * t / var) for x, m in enumerate(tab[0])) * mexp(-t * t / (2 * var)) - 1)
a, b = ratios(TAB[2], V2, "1.7", mpf(86) * q / 2 ** 17, sizes=(1, 98, 196))
check(f"control: at k_2 = 86 the narrow part gives 2^{log2(b[ALPHA]):.1f}, Frazil's printed -81.1", abs(log2(b[ALPHA]) + 81.1) < 0.06)
t, bound = mpf(0.11), pad_ratio(TAB[1], V1, mpf(0.11))
worst = max(abs(direct(TAB[1], V1, t * i / 40)) / float(t * i / 40) ** 2 for i in range(1, 41))
check(f"the bound for real shifts, 2^{log2(bound):.2f}, lies over the direct sums at 40 shifts, 2^{log2(worst):.2f}", worst <= bound < 1.1 * worst)
short = rows_table(30, V1, 16, 3)
check(f"control: a pad on 30 bits leaves 2^{log2(49 * 296000 * pad_ratio(short, V1, t) / steps(92)[0] ** 2):.1f}", 49 * 296000 * pad_ratio(short, V1, t) / steps(92)[0] ** 2 > 2.0 ** -40)
print("   k_2; C | log2 of psi / nu^2 for both parts | log2 of |N - 1|, |N_a - 1|, of both together, of Xi for each c, in the mean, under the circuit's map, and in the mean with no test on Gamma_0")
LEM = {}
for k2 in K2:
    d1, d2 = steps(k2)
    (a1, b1), (a2, b2) = ratios(TAB[1], V1, "2.6", mpf(6 * k2) * q / 2 ** 17), ratios(TAB[2], V2, "1.7", mpf(k2) * q / 2 ** 17)
    b1, b2 = b1[ALPHA], b2[ALPHA]
    for C in CAPS:
        nu2 = 49 * C + 1
        pad = pad_ratio(TAB[1], V1, mpf(sqrt(nu2) / d1)) / d1 ** 2
        off, offa, both, most = (1.01 * nu2 * x for x in (max(a1, a2 / 12), pad, max(a1, a2 / 12, pad), max(b1, b2 / 12) / 1.01))
        rest = (ALPHA * off + most) ** 2 + 1.03 * ALPHA * off * off
        mean = lambda cap: 49 * max(b1 * X + b2 * (cap - X) / 12 for X in (0, 20480)) + rest
        LEM[k2, C] = dict(off=both, most=most + rest, mean=mean(CAP0) + OVER * (most + rest))
        check(f"{k2}; {C:,} | {log2(b1):.1f}, {log2(b2):.1f} | " + ", ".join(f"{log2(x):.1f}" for x in (off, offa, both, most + rest, mean(CAP0), LEM[k2, C]["mean"], mean(C))),
              both < 2.0 ** -51.5 and LEM[k2, C]["mean"] < 2.0 ** -61.4 and most + rest < 2.0 ** -58.5)


def walk(primes, p2, G, count=40000):
    """arc / G - v / M_0 over v, as shares of the circle, at a level of 0.123 circles."""
    M0, v = prod(primes), rng.integers(0, prod(primes), count)
    d = sum((2 * p2 * (v % p * pow(M0 // p, -1, p) % p) + p) // (2 * p) for p in primes) % p2
    return (np.ceil(G * ((d + len(primes) / 2) / p2 + 0.123)) / G - v / M0 - 0.123 + 0.25) % 1 - 0.25


def geometry(k2, C, G, k0, level, n0, p2, primes=None):
    d1, primes = steps(k2)[0], primes or PRIMES(n0)
    B, L, M0 = sqrt(49 * C + 1) / (sqrt(V1) * d1), 2 ** N / (float(V1) * d1), prod(primes)
    top, w = level * B, L / G
    eta = L * (10.9 * sqrt(n0 * (2.0 ** -44 + 49 / M0 ** 2)) + 25 / M0)
    far = (G - 2 - k0) * w - top - 2 * eta - len(primes) * L / p2 - EDGE
    s = np.geomspace(2, 40 / B, 4000)
    over = exp(((s - 1) * np.log(s - 1) - s * np.log(s) + s * (s - 1) * B * B / 2 - (s - 1) * (top - EDGE)).min())
    lack = over + exp(-(top + k0 * w - EDGE - B * B / 2) ** 2 / (2 * B * B)) + exp(-(far + B * B / 2) ** 2 / (2 * B * B))
    gap = walk(primes, p2, G)
    assert gap.min() >= -1e-12 and gap.max() <= 1 / G + len(primes) / p2
    return dict(B=B, L=L, top=top, eta=eta, far=far, wrap=-(far - B * B / 2) ** 2 / (2 * B * B) / log(2), lack=lack, hid=1.01 * ((L / 2 ** 22) ** 2 + 49 * (L / M0) ** 2) / 8,
                p0=exp(-top), mean=exp(-top - eta) * float(np.exp(-L * gap).mean()), small=L * (49 / M0 + 2.0 ** -22))


PAD = 2.0 ** -43      # the error of the pass rate from the rounded s_a (section 4)
print("\n3. The test. k_2; C; G; k_0; p' | steps | B | circle in nats and over B | level over B, in nats | log2 of the lack and of the coin's error | for 4, 120, 715, 1,081,575 and 5,200,300 seeds: margin, far end over B, log2 of its chance, mean pass, log2 eps_t | bits lost at 2^-128 and 2^-192: mean over c; each c")
ROWS, COIN = {}, {}
for k2 in K2:
    for C in CAPS:
        for G, k0, p2 in ((128, 3, 809), (128, 3, 401), (64, 2, 401)):
            if C != CAPS[1] and (G, p2) != (128, 809):
                continue
            level = next(x / 100 for x in range(900, 930) if max(geometry(k2, C, G, k0, x / 100, n0, p2)["lack"] for n0 in SIZES[::3]) < 2.0 ** -68.05)
            gs = [geometry(k2, C, G, k0, level, n0, p2) for n0 in SIZES]
            g, lem = gs[0], LEM[k2, C]
            COIN[k2, G] = err = COIN.get((k2, G)) or coin(g["L"], G, k0)
            loss = [[max(lost(x, err + x["hid"] + PAD, lem["off"], lem[key], ALPHA, lv) for x in gs) for lv in (128, 192)] for key in ("mean", "most")]
            ROWS[k2, C, G, p2] = gs
            check(f"{k2}; {C:,}; {G}; {k0}; {p2} | {steps(k2)[0]:.0f}, {steps(k2)[1]:.0f} | {g['B']:.5f} | {g['L']:.4f}, {g['L'] / g['B']:.1f} | {level}, {g['top']:.4f} | {log2(max(x['lack'] for x in gs)):.2f}, {log2(err):.1f} | "
                  + "; ".join(f"{x['eta']:.4f}, {x['far'] / x['B']:.1f}, {x['wrap']:.0f}, {x['mean']:.3f}, {log2(err + x['hid']):.1f}" for x in gs) + " | %.2f, %.2f; %.2f, %.2f" % (*loss[0], *loss[1]) + f"; largest pass {g['p0']:.3f}",
                  max(x["wrap"] for x in gs) < -400 and loss[0][1] < 1 and max(err + x["hid"] for x in gs) < 2.0 ** -40 and max(x["small"] for x in gs) < EDGE / 2)
g = geometry(92, 296000, 128, 2, 9.11, 715, 809)
check(f"control: k_0 = 2 at G = 128 leaves a lack of 2^{log2(g['lack']):.1f}", g["lack"] > 2.0 ** -67.5)
g = geometry(92, 296000, 128, 3, 9.11, 715, 809, (61, 67, 71))
check(f"control: three primes near 64 leave 2^{log2(g['hid']):.1f} from the hidden roundings", g["hid"] > 2.0 ** -33)
check("control: nine compared bits fewer in each table of the coin leave 2^%.1f" % log2(coin(2.79, 128, 3, 9)), coin(2.79, 128, 3, 9) > 2.0 ** -38)
B, L = sqrt(49 * 296000) / (sqrt(V1) * steps(92)[0]), 2 ** 17 / (float(V1) * steps(92)[0])
check(f"control: on a ring of 17 bits the circle is {L / B:.1f} B, and its far end has 2^{-((L * 122 / 128 - 9.11 * B) / B) ** 2 / 2 / log(2):.0f} at best", L / B < 22)

A, BB, GG, R1 = 40, 30, 44, 68      # fractional bits of C - Gamma(zeta), of its root and of the cosines of the way back; the first ring


def pad_error(C, phi, a=A, b=BB, g=GG):
    """Bounds on |<c c*, E>| over all c, for E = s^2 / 4^phi - (C - Gamma): by norms, and by 49 times the largest value at a root."""
    root, coef = sqrt(127 / 2) * (C + 1) / 2 ** (a + 1) + (2 * sqrt(C + 1) + 1) / 2 ** b, 2.0 ** -phi + sqrt(C + 1) / 2 ** (g + 1)
    side = 49 * sqrt(255) * coef
    return 49 * root + 14 * sqrt(C + 1) * side + side ** 2, root + 510 * sqrt(C + 1) * coef + (255 * coef) ** 2


print("\n4. The rounded root")
room = PAD * 2 * float(V1) * steps(90)[0] ** 2
for C in CAPS:
    x, y = pad_error(C, PHI)
    least = [next(p for p in range(20, 60) if z(p) <= room) for z in (lambda p: pad_error(C, p)[0], lambda p: 49 * pad_error(C, p, g=48)[1])]
    check(f"C = {C:,}: at phi = {PHI} the norm errs by 2^{log2(x):.2f} at most, under 2^{log2(room):.2f}, so the pass rate by 2^{log2(x / room * PAD):.1f}; at a root E is under 2^{log2(y):.1f}; least phi {least[0]}, or {least[1]} by the roots alone", x <= room)
check(f"control: at phi = 30 the bound is 2^{log2(pad_error(CAPS[1], 30)[0]):.1f}", pad_error(CAPS[1], 30)[0] > room)


class Bit:
    """A wire on many runs at once. Constants cost nothing, a sum of wires is free, and a kept place costs one gate and one round."""
    gates, ones = 0, 0

    def __init__(s, v, r=0, fixed=False): s.v, s.r, s.fixed = v, r, fixed
    def __xor__(s, o): return Bit(s.v ^ o.v, max(s.r, o.r), s.fixed and o.fixed)
    def __and__(s, o):
        free = s.fixed or o.fixed
        Bit.gates += not free
        return Bit(s.v & o.v, max(s.r, o.r) + (not free), s.fixed and o.fixed) if not (free and (s if s.fixed else o).v == 0) else Bit(0, 0, True)


def add(x, y, fast):
    """The sum modulo 2^len(x): by a ripple of carries, or by prefixes, where g + p g' is one kept place."""
    n = len(x)
    if not fast:
        out, c = [], Bit(0, 0, True)
        for a, b in zip(x, y):
            out.append(a ^ b ^ c)
            if len(out) < n:
                c = ((a ^ c) & (b ^ c)) ^ c
        return out
    p = [a ^ b for a, b in zip(x, y)]
    G, Pp, step = [a & b for a, b in zip(x[:-1], y[:-1])], p[:-1], 1
    while step < n - 1:
        for i in range(n - 1):
            if i & step:
                j = (i & -step) - 1
                G[i] = G[i] ^ (Pp[i] & G[j])
                if i >= 2 * step:
                    Pp[i] = Pp[i] & Pp[j]
        step *= 2
    return [p[0]] + [a ^ b for a, b in zip(p[1:], G)]


def wires(values, bits, fixed=False):
    a = np.array([[v >> i & 1 for v in values] for i in range(bits)], np.uint8)
    return [Bit(int.from_bytes(np.packbits(r, bitorder="little").tobytes(), "little"), 0, fixed) for r in a]


def numbers(ws, count):
    a = np.array([np.unpackbits(np.frombuffer(w.v.to_bytes((count + 7) // 8, "little"), np.uint8), bitorder="little")[:count] for w in ws])
    return [sum(int(b) << i for i, b in enumerate(col)) for col in a.T]


def root_of(x, fast):
    """The integer root of an even number of bits, with no restoring step: each step adds or subtracts by the last bit of the root."""
    one, rest, out = Bit(Bit.ones, 0, True), [], []
    last = one
    for k in range(len(x) // 2):
        left = x[len(x) - 2 * k - 2:len(x) - 2 * k] + rest
        left += [left[-1] if rest else Bit(0, 0, True)] * (k + 3 - len(left))
        rest = add(left[:k + 3], [one, one] + [w ^ last for w in out] + [last], fast)
        last = rest[-1] ^ one
        out.insert(0, last)
    return out


COS = [[mp.cos(mp.pi * i * (2 * j + 1) / 256) for i in range(128)] for j in range(128)]
fixed = lambda bits, w: np.array([[int(mp.nint(x * 2 ** bits * (w if i else 1))) for i, x in enumerate(r)] for r in COS], dtype=object)
THERE, EXACT = fixed(A, 2), fixed(160, 2)
draw = lambda bits: int.from_bytes(rng.bytes(16), "little") % 2 ** bits


def program(gam, C, fast, phi=PHI, g=GG):
    """For the rows Gamma_0 to Gamma_127 of many keys: the bit of the test, the rounded roots, and gates and rounds for each of the 128 values."""
    D = [v % 2 ** R1 for row in gam for v in (C << A) - THERE.dot(row)]
    n, beta = len(D), [draw(R1) for _ in D]
    Bit.gates, Bit.ones = 0, 2 ** n - 1
    bits = add(wires(beta, R1), wires([(d - b) % 2 ** R1 for d, b in zip(D, beta)], R1, True), fast)
    first = Bit.gates, max(w.r for w in bits)
    r = root_of([Bit(0, 0, True)] * (2 * BB - A) + [Bit(w.v) for w in bits[:59]] + [Bit(0, 0, True)], fast)      # the roots start after the test, so their rounds count from 0
    sign, got, t = numbers(bits[-1:], n), numbers(r, n), BB + g + 7 - phi
    true = numbers(bits, n) == D and all(s or x == isqrt(d << 2 * BB - A) for s, x, d in zip(sign, got, D))
    back, out = fixed(g, 1).T, []
    for k in range(len(gam)):
        wide, ring = back.dot(np.array(got[128 * k:128 * k + 128], dtype=object)), t + N + phi
        mask = [draw(ring) for _ in wide]
        s = [((((w - m) % 2 ** ring >> t) + (m >> t) + 1 + 2 ** (N + phi - 1)) % 2 ** (N + phi)) - 2 ** (N + phi - 1) for w, m in zip(wide, mask)]
        out.append((not any(sign[128 * k:128 * k + 128]), np.array(s, dtype=object)))
    return out, true, first, (Bit.gates - first[0], max(w.r for w in r))


auto = lambda x: np.rint((np.fft.ifft(abs(np.fft.fft(x * tw)) ** 2) * tw.conj()).real).astype(np.int64)
keys = rng.integers(-4, 5, (120, 11, 256))
GAM = np.array([(auto(s[:5]).sum(0) + 12 * auto(s[5:]).sum(0))[:128] for s in keys]).astype(object)
GAM = np.concatenate([GAM, [auto(np.full((1, 256), 4)).sum(0)[:128].astype(object) * 77]])      # the largest value that a root can take
cs = np.zeros((300, 256), np.int64)
np.put_along_axis(cs, np.argsort(rng.random((300, 256)), 1)[:, :49], rng.choice([-1, 1], (300, 49)), 1)


def errors(res, C, phi):
    """The largest |E| at a root and the largest |<c c*, E>|, from exact integers."""
    E = np.array([[float((int(a) ** 2 - ((C << 160) - int(b) << 160 + 2 * phi)) / mpf(2) ** (320 + 2 * phi)) for a, b in zip(EXACT.dot(s), EXACT.dot(g))] for (ok, s), g in zip(res, GAM) if ok])
    return abs(E).max(), abs(E @ ROOTW.T).max(), len(E)


theta = np.pi * (2 * np.arange(128) + 1) / 256
ROOTW = abs(cs @ np.exp(1j * np.outer(np.arange(256), theta))) ** 2 / 128
print("\n5. The program for the test and the roots, on 121 keys at C = 296,000")
COUNT = {}
for fast in (0, 1):
    res, true, first, second = program(GAM, CAPS[1], fast)
    COUNT[fast] = first, second
    want = list(spec(keys).max(1) <= CAPS[1]) + [False]
    e1, e2, n = errors(res, CAPS[1], PHI)
    check(f"{('ripple', 'prefix')[fast]} adders: bits and roots are exact, the test agrees on all keys and passes {n}; E is at most 2^{log2(e1):.1f} at a root and 2^{log2(e2):.1f} under 300 challenges; "
          f"{first[0]} gates in {first[1]} rounds for the bits, {second[0]} in {second[1]} for a root", true and [x[0] for x in res] == want and e1 < pad_error(CAPS[1], PHI)[1] and e2 < pad_error(CAPS[1], PHI)[0])
GOOD = [(x[1], g, s) for x, g, s in zip(res, GAM, keys) if x[0]]
e1, e2, _ = errors(program(GAM, CAPS[1], 0, phi=20)[0], CAPS[1], 20)
check(f"control: at phi = 20 the norm errs by 2^{log2(e2):.1f}", e2 > room)
cost = {"__file__": str(HERE / "moulin_tables_costs.py"), "__name__": "x"}
sys.path.insert(0, str(HERE))
exec((HERE / "moulin_tables_costs.py").read_text().split('\nprint("1. Controls")')[0], cost)
R2, tri = BB + GG + 7 + N, lambda n: n * (n + 1) // 2
check(f"control: the count of lifts gives {cost['lifts'](17, 4)} bits of squares for a wide place of Frazil, its printed 79", cost["lifts"](17, 4) == 79)
print(f"   rings of {R1} and {R2} bits; a place of the pad takes 55 gates and {cost['lifts'](N + PHI, 4)} bits of squares, so the pad and the longer u add {256 * (55 + cost['lifts'](N + PHI, 4) + PHI) / 1e3:.0f} kbit to a nonce")
print("   beside Frazil's key generation. adders | kbit and rounds up to the bit of the test, then for the roots | for 4, 10, 13 and 25 holders: kB sent and received up to the bit; for the roots with the check; GB of streams")
for fast, ((g1, r1), (g2, r2)) in COUNT.items():
    one, two = 128 * (tri(R1) + R1 + g1) + tri(20) + 20 + 19 + 128 + 1, 128 * (g2 + sum(R2 - i for i in range(40)) + tri(R2) + R2)
    cells = []
    for M, f, slots in ((4, 1, 2), (10, 3, 4), (13, 4, 5), (25, 8, 9)):
        x = cost["ring_check"](M, f, slots, 128 * (g1 + g2 + 1), R2, 128 * (R1 + 40 + R2 + 2816))
        cells.append(f"{one * 1.01 / slots / 8e3:.0f}, {one / 8e3:.0f}; {(two * 1.01 / slots / 8 + x['sent']) / 1e3:.0f}, {(two / 8 + x['down']) / 1e3:.0f}; {((one + two) * comb(M - 1, f) + x['stream']) / 8e9:.2g}")
    print(f"   {('ripple', 'prefix')[fast]} | {one / 1e3:.0f}, {r1 + 11}; {two / 1e3:.0f}, {r2 + 3} | " + " | ".join(cells))

print("\n6. The ln of the pass rate beside its public part, for the longest and the shortest of 300 shifts, at k_2 = 92")
d1 = mpf(6 * 92) * q / 2 ** 17
turn = lambda c, s: [sum(int(c[i]) * (s[k - i] if k >= i else -s[k - i + 256]) for i in np.flatnonzero(c)) for k in range(256)]
mom = lambda tab: [sum(mpf(m) / 2 ** tab[1] * x ** (2 * j) for x, m in enumerate(tab[0])) / mp.factorial(2 * j) for j in range(12)]
M1, M2 = mom(TAB[1]), mom(TAB[2])
lncosh = lambda M, ts: sum(mp.log(sum(m * t ** (2 * j) for j, m in enumerate(M))) for t in ts)
root, gam, s = GOOD[0]
full = list(root) + [0] + [-x for x in root[:0:-1]]
size = ROOTW @ np.array([float(x) / 2.0 ** 160 for x in EXACT.dot(gam)])
rate, bare, cut_pad = [], [], []
for c in (cs[size.argmax()], cs[size.argmin()]):
    own = lncosh(M1, [x / (V1 * d1) for p in s[:5] for x in turn(c, p.tolist())]) + lncosh(M2, [2 * x / (V1 * d1) for p in s[5:] for x in turn(c, p.tolist())])
    pad = [lncosh(M1, [mpf(x) / 2 ** PHI / (V1 * d1) for x in turn(c, v)]) for v in (full, [x >> 30 << 30 for x in full])]
    rate.append(float(own + pad[0] - 49 * CAPS[1] / (2 * V1 * d1 * d1)))
    bare.append(float(own))
    cut_pad.append(float(own + pad[1] - 49 * CAPS[1] / (2 * V1 * d1 * d1)))
check(f"with the pad {rate[0]:.1e} and {rate[1]:.1e}, under 2^-43 = {PAD:.1e}", max(map(abs, rate)) < PAD)
check(f"control: with no pad {bare[0]:.3e} and {bare[1]:.3e}, which differ by the key and the challenge", bare[0] - bare[1] > 1e-4)
check(f"control: with a root cut to four fractional bits {cut_pad[0]:.1e} and {cut_pad[1]:.1e}", abs(cut_pad[0] - cut_pad[1]) > 2.0 ** -36)

print("\n7. The chance that an accepted attempt has at most 55 hints, by the deviation of all noise on w beside c t_0, on 400 keys with 20 commitments each")
sys.path.insert(0, str(HERE.parent / "moulin"))
exec(part("GAMMA2, Matrix", "for _ in range(32)"))
WIDTHS, rng, got = range(17500, 21501, 500), np.random.default_rng(7), []
for _ in range(400):
    s, mA = rng.integers(-4, 5, 2816), expand_a(rng.bytes(32))
    mat, offs, own = Matrix(mA), Offsets(mA), []
    t0 = power2round((mat.times(s[:1280]) + s[1280:]) % q)[1]
    turns = np.concatenate([rotations(t0[i:i + 256]) for i in range(0, 1536, 256)]).astype(float)
    for i in range(20):
        w, plus, mu = rng.integers(0, q, 1536), mat.times(rng.integers(-4, 5, 1280)) % q, rng.bytes(64)
        w14 = (rd(w) + rd(plus)) % 2 ** 14
        chance = lambda k, w1, ch: [within(centre(w + plus + offs.product(k) + (turns @ ch).astype(np.int64) - w1 * 2 * GAMMA2, q), x) for x in WIDTHS]
        k = int(np.argmin(offs.scores(w14)))
        w1, _, ch, _ = challenge(mu, offs.moved(w14, k))
        best = chance(k, w1, ch)
        k2, w1, _, ch, _ = pick(mu, w14, offs)
        own.append((best, best if k2 == k else chance(k2, w1, ch)))
    got.append(np.mean(own, 0))
mean, err = np.mean(got, 0), lambda x: np.std(x, 0) / sqrt(len(x))
print("   the best offset, no filter: " + ", ".join(f"{x:,}: {y:.4f}" for x, y in zip(WIDTHS, mean[0])) + f"; errors up to {err(got)[0].max():.4f}")
print("   Pick with its filter: " + ", ".join(f"{x:,}: {y:.4f}" for x, y in zip(WIDTHS, mean[1])))
gain = np.array(got)[:, 0, 3] - np.array(got)[:, 1, 3]
check(f"at 19,000 the best offset gains {gain.mean():.4f} +- {err(gain):.4f}; control, with the filter the same draws lie within {max(abs(y - cost['FIT'][x]) for x, y in zip(WIDTHS, mean[1])):.4f} of Frazil's table, which has 32 keys",
      gain.mean() > 4 * err(gain) and all(abs(y - cost["FIT"][x]) < 0.008 for x, y in zip(WIDTHS, mean[1])))
sys.exit(1 if bad else 0)
