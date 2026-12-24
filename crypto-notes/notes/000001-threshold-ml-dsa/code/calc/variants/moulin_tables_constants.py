"""Constants, tables, the test and the loss of Frazil (proofs/frazil.md).

Run:  python3 moulin_tables_constants.py   (about a minute)

Units in sections 2 and 3: the step of a part is 1. A place x has its table p of variance var, the test weighs it by exp(theta), and a
hidden real Gaussian of variance s is added. l is the ratio of this density to that of the same table with no shift, and
psi = E (l^a - 1 - a (l - 1)). Integrals are sums at the step 1/8 on 64-bit mantissas, checked against long integers. An entry of
c s is an integer of size at most 196 and tables are even, so section 3 runs over all shifts that can occur.
"""
import contextlib
import io
import importlib
import sys
from math import comb, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
text = (HERE / "moulin_variants_table.py").read_text().replace("range(4)", "range(IDX)")
with contextlib.redirect_stdout(io.StringIO()):
    exec(text.split("full = table")[0])
    exec("class Wire" + text.split("class Wire")[1].split('print("\\n2. Circuits')[0])
mp.prec, LD, SERAC = 400, np.longdouble, dict(table=table, moments=moments)
assert np.finfo(LD).nmant >= 63
P, FILTER, ALPHA, Q, rng = 60392640 * q + 1, 1250, 256, 2.0 ** 65, np.random.default_rng(5)
SMALL, LARGE = (31, 37, 41, 43, 47), (41, 43, 47, 53, 59)
# name: rounds, ring of the narrow part, its variance, rho, k_2, t and s of both parts, G, k_0, level over B
ROW = {"3": (3, 16, "8", 12, 43, 48, "2.6", 59, "1.7", 128, 4, 9.13), "2": (2, 17, "8", 12, 86, 48, "2.6", 59, "1.7", 16, 1, 9.12),
       "2f": (2, 17, "8", 12, 86, 48, "2.6", 59, "1.7", 32, 1, 9.12), "2s": (2, 16, "6.8", 12, 44, 47, "3.1", 59, "1.72", 32, 1, 9.14)}
KEY = {12: (138100, 3140)}      # rho: the cap on Gamma_0, and nu_w
DIGITS = {16: ((4, 27), (4, 31), (4, 35), (5, 40)), 32: ((4, 27), (4, 31), (4, 35), (4, 39)), 128: ((4, 27), (5, 32), (5, 37))}

print("1. The prime, the key test and the filter")
check(f"P = 60,392,640 q + 1 = {P:,} has {log2(P):.2f} bits and passes twelve Fermat tests; 3 divides P - 1 once, and 2 rho k_2 q divides it on all rows",
      prime(P) and (P - 1) // 3 % 3 and all((P - 1) % (2 * r[3] * r[4] * q) == 0 for r in ROW.values()))
tw = np.exp(1j * np.pi * np.arange(256) / 256)
auto = lambda x: np.rint((np.fft.ifft((abs(np.fft.fft(x * tw)) ** 2).sum(-2)) * tw.conj()).real)
G1, G2 = (np.concatenate([auto(rng.integers(-4, 5, (8000, n, 256))) for _ in range(5)]) for n in (5, 6))
CAP = {rho: (a, int(((nu * nu - 49 * a) / 2) ** 2 / FILTER)) for rho, (a, nu) in KEY.items()}
for rho, (a, b) in CAP.items():
    g = G1 + rho * G2
    rate = float(((g[:, 0] <= a) & ((g[:, 1:128] ** 2).sum(1) <= b)).mean())
    check(f"rho {rho}: caps {a:,} and {b:,} give nu_w = {KEY[rho][1]:,}, and {rate:.3f} of stock keys pass", rate > 0.985 and 49 * a + 2 * sqrt(FILTER * b) <= KEY[rho][1] ** 2)
c = np.zeros((200000, 1, 256))
np.put_along_axis(c[:, 0], np.argsort(rng.random((200000, 256)), 1)[:, :49], rng.choice([-1.0, 1.0], (200000, 49)), 1)
cc = np.concatenate([auto(c[i:i + 20000]) for i in range(0, 200000, 20000)])[:, :128]
s = np.rint(4 * np.cos(np.pi * 5 * np.arange(256) / 256))      # one tone: the least flat polynomial
gam, fair, skew = auto(s[None])[:128], (cc[:, 1:] ** 2).sum(1) <= FILTER, cc[:, 1] > 0
mean = lambda keep: float((49 * gam[0] + 2 * cc[keep, 1:] @ gam[1:]).mean() / (49 * gam[0]))
check(f"{fair.mean():.3f} of challenges are admitted; for a polynomial on one tone the mean of |c s|^2 over them is {mean(fair):.3f} times 49 |s|^2", abs(mean(fair) - 1) < 0.01)
check(f"control: under a filter that the Galois group does not keep, it is {mean(skew):.3f}", abs(mean(skew) - 1) > 0.05)


def rows_table(t, var, mags, idx):
    """Masses in units of 2^-(t + idx), rounded down and cut to the most leading bits that go to rows of 2^idx cells."""
    norm = sum(mexp(-mpf(x * x) / (2 * var)) for x in range(-200, 201))
    m = [int((1 + (x > 0)) * mexp(-mpf(x * x) / (2 * var)) / norm * 2 ** (t + idx)) for x in range(mags)]
    m[0] += 2 ** (t + idx) - sum(m)
    lead = next(s for s in range(t + idx, 20, -1) if deal(cut(m, s), t, 2 ** idx))
    return cut(m, lead), t + idx, lead


print("\n2. Tables by rows at the first 1: variance, t, index bits | leading bits kept, last magnitude | gates, and rounds with the place for u, in 1 to 5 blocks")
TAB = {}
for _, _, var, rho, _, t1, _, t2, *_ in ROW.values():
    for v, t, IDX in ((4 * mpf(var) / rho, t1, 3), (mpf(var), t2, 4)):
        if (v, t) in TAB:
            continue
        TAB[v, t] = m, bits, lead = rows_table(t, v, 2 ** (IDX + 1), IDX)
        rows, got, good = deal(m, t, 2 ** IDX), [], True
        for blocks in range(1, 6):
            Wire.gates, sg = 0, Wire(rng.integers(0, 2, 4000, dtype=np.uint8))
            res, true = draw(rows, t, IDX + 1, blocks, 4000, sg)
            good &= bool((sum((w.v ^ sg.v).astype(int) << i for i, w in enumerate(res)) == true).all())
            got.append(f"{Wire.gates}, {max(w.r for w in res) + 1}")
        check(f"{float(v):.4f}, {t}, {IDX} | {lead}, {max(j for j, x in enumerate(m) if x)} | " + "; ".join(got), good and back(rows, t, len(m)) == m)
ld = lambda x: LD(float(x)) + LD(float(x - mpf(float(x))))


def psi(m, bits, var, s, shifts, orders, reach=80):
    """For each shift: E l - 1, psi at each order, and the largest term at the two ends of the sum."""
    xs = [x for x in range(1 - len(m), len(m)) if m[abs(x)]]
    pm = [mpf(m[abs(x)]) / (1 + (x != 0)) / 2 ** bits for x in xs]
    p, z, S = np.array([ld(v) for v in pm]), np.arange(-reach * 8, reach * 8 + 1).astype(LD) / 8, ld(mpf(s))
    d = z[:, None] - np.array(xs, dtype=LD)
    base = np.exp(-d * d / (2 * S))
    den = base @ p
    mass, out = den / (8 * np.sqrt(2 * ld(mp.pi) * S)), []
    for nu in shifts:
        th, N = [-(2 * x * nu + nu * nu) / (2 * var) for x in xs], ld(nu)
        y = (base * np.expm1(np.array([ld(v) for v in th]) + d * N / S - N * N / (2 * S))) @ p / den
        terms = {o: mass * np.where(abs(o * y) < 1e-3, o * (o - 1) / 2 * y * y * (1 + (o - 2) * y / 3 + (o * y) ** 2 / 10), np.expm1(o * np.log1p(y)) - o * y) for o in orders}
        out.append((float(sum(v * mexp(w) for v, w in zip(pm, th)) - 1), {o: float(x.sum()) for o, x in terms.items()}, max(float(x[[0, -1]].max()) for x in terms.values())))
    return out


def ratios(tab, var, s, step, orders=(ALPHA,), sizes=range(1, 197)):
    """The largest |E l - 1| / nu^2 and psi / nu^2 over all sizes of an entry."""
    res = psi(*tab[:2], var, s, [mpf(x) / step for x in sizes], orders)
    assert max(r[2] for r in res) < 2.0 ** -200
    return max(abs(r[0]) / x ** 2 for r, x in zip(res, sizes)), {o: max(r[1][o] / x ** 2 for r, x in zip(res, sizes)) for o in orders}


print("\n3. The tables under the test. Controls first")
a, b = ratios((SERAC["table"](60)[0], 65), mpf(9), "1.7", mpf(320) * q / 2 ** 17, (2, 1024), (1, 49, 147, 196))
x = [log2(v * 843 ** 2) for v in (b[2], b[1024], a)]
check("on Serac's table at k = 320 the sums are 2^%.1f, 2^%.1f and 2^%.1f, its printed -82.0, -62.3 and -69.7" % tuple(x), all(abs(u - v) < 0.06 for u, v in zip(x, (-82.0, -62.3, -69.7))))
SIG2, mp.prec, sh = 8, 1600, [mpf(x) / (mpf(43) * q / 2 ** 16) for x in (1, 98, 196)]
slow, mp.prec = SERAC["moments"](TAB[mpf(8), 59][0], 58, mpf("1.7"), sh, (ALPHA,)), 400
gap = max(abs(u[1][ALPHA] / v[1][ALPHA] - 1) for u, v in zip(psi(*TAB[mpf(8), 59][:2], mpf(8), "1.7", sh, (ALPHA,)), slow))
check("on the narrow table the sums on integers of 1,500 bits agree within 1e-9", gap < 1e-9)


def xi(row, parts, o, mean=True):
    """Bounds on |N - 1| and on the sum of psi for each admitted c, and on Xi: in the mean over c, or for each c."""
    rho, (cap, nu) = row[3], KEY[row[3]]
    off, most = 1.01 * nu * nu * max(parts[0][0], parts[1][0] / rho), nu * nu * max(parts[0][1][o], parts[1][1][o] / rho)
    avg = 49 * max(parts[0][1][o] * X + parts[1][1][o] * (cap - X) / rho for X in (0, 20480))
    return off, most, (avg if mean else most) + (o * off + most) ** 2 + o * off * off


def both(row, orders=(ALPHA,), sizes=range(1, 197), t1=None, s1=None, t2=None, s2=None):
    _, n2, var, rho, k2, a, b, c, d = row[:9]
    step, v1, v2 = mpf(k2) * q / 2 ** n2, 4 * mpf(var) / rho, mpf(var)
    one, two = (TAB.get((v, t)) or rows_table(t, v, 2 ** (i + 1), i) for v, t, i in ((v1, t1 or a, 3), (v2, t2 or c, 4)))
    return ratios(one, v1, s1 or b, step * rho / 2, orders, sizes), ratios(two, v2, s2 or d, step, orders, sizes)


print("   row | log2 of psi / nu^2 at the order 256 for the wide and the narrow part | log2 of |N - 1|, of the largest sum of psi, of Xi in the mean and of Xi for each c")
PART, seen = {}, {}
for name, row in ROW.items():
    key = (row[2:4], row[4] / 2 ** row[1], row[5:9])
    PART[name] = seen[key] = seen.get(key) or both(row, (128, 192, ALPHA))
    off, most, avg = xi(row, PART[name], ALPHA)
    check(f"{name} | {log2(PART[name][0][1][ALPHA]):.1f}, {log2(PART[name][1][1][ALPHA]):.1f} | {log2(off):.1f}, {log2(most):.1f}, {log2(avg):.1f}, {log2(xi(row, PART[name], ALPHA, False)[2]):.1f}", avg < 2.0 ** -60.9 and off < 2.0 ** -48)


def coin(L, G, k0, less=0):
    """The largest relative error of Pr[E >= y] over all integers y up to (G - 1 - k0) cells: a fair bit, digits from tables, and the capped top part on 44 bits."""
    low, cap, u = 22 - G.bit_length() + 1, G - 1 - k0, mpf(L) / 2 ** 22
    def masses(x, bits):
        m = [int(v / sum(x) * 2 ** bits + mpf(1) / 2) for v in x]
        return [2 ** bits - sum(m[1:])] + m[1:]
    at = low - sum(w for w, _ in DIGITS[G])
    t = (LD(2 ** at) - np.arange(2 ** at, dtype=LD)) / LD(2 ** at)
    for w, b in DIGITS[G]:
        m = masses([mexp(-u * 2 ** at * j) for j in range(2 ** w)], b - less + w)
        t, at = np.concatenate([(LD(sum(m[j + 1:])) + LD(m[j]) * t) / LD(sum(m)) for j in range(2 ** w)]), at + w
    r = mexp(-u * 2 ** low)
    top, rise = masses([r ** j * (1 - r) for j in range(cap)] + [r ** cap], 44 - less + cap.bit_length()), np.exp(np.arange(len(t), dtype=LD) * ld(u))
    return max([float(abs((LD(sum(top[j + 1:])) + LD(top[j]) * t) / LD(sum(top)) * rise * ld(r ** -j) - 1).max()) for j in range(cap)] + [abs(float(top[cap] / mpf(sum(top)) / r ** cap - 1))])


def walk(primes, p2, G, count=40000):
    """The mean and the range of arc / G - v / M_0 over v, as shares of the circle, at a level of 0.123 circles."""
    M0, v = prod(primes), rng.integers(0, prod(primes), count)
    d = sum((2 * p2 * (v % p * pow(M0 // p, -1, p) % p) + p) // (2 * p) for p in primes) % p2
    return (np.ceil(G * ((d + 2.5) / p2 + 0.123)) / G - v / M0 - 0.123 + 0.25) % 1 - 0.25


def geometry(row, n0, p2=101, level=None):
    form, n2, var, rho, k2, *_, G, k0, lv = row
    d1, v1, primes = rho * k2 * q / 2 ** (n2 + 1), 4 * float(var) / rho, SMALL if n0 < 2 ** 15 else LARGE
    B, L, M0, edge = KEY[rho][1] / (sqrt(v1) * d1), 2 ** (n2 + 1) / (v1 * d1), prod(primes), 2.0 ** -14
    W2, W1, top, w = 49 + 49 ** 2 + 4 * FILTER, 99 + 2 * sqrt(127 * FILTER), (level or lv) * B, L / G
    eta = L * (10.9 * sqrt(n0 * (2.0 ** -44 + (form == 2) * W2 / M0 ** 2)) + (25 * (n0 + 1) / P if form == 3 else W1 / (2 * M0)))
    far = (G - 2 - k0) * w - top - 2 * eta - (form == 2) * 5 * L / p2 - edge
    s = np.geomspace(2, 40 / B, 4000)
    over = exp(((s - 1) * np.log(s - 1) - s * np.log(s) + s * (s - 1) * B * B / 2 - (s - 1) * (top - edge)).min())
    lack = over + exp(-(top + k0 * w - edge - B * B / 2) ** 2 / (2 * B * B)) + exp(-(far + B * B / 2) ** 2 / (2 * B * B))
    hid = 24.5 * L / P + (L / 2 ** 22) ** 2 / 8 if form == 3 else ((L / 2 ** 22) ** 2 + W2 * (L / M0) ** 2) / 8
    gap = walk(primes, p2, G) if form == 2 else (np.arange(1000) + 0.5) / 1000 / G
    assert form == 3 or (gap.min() >= -1e-12 and gap.max() <= 1 / G + 5 / p2 and L * (W1 / M0 + 2.0 ** -22) < edge)
    return dict(B=B, L=L, top=top, eta=eta, far=far, wrap=-(far - B * B / 2) ** 2 / (2 * B * B) / log(2), lack=lack, hid=1.01 * hid, p0=exp(-top), mean=exp(-top - eta) * float(np.exp(-L * gap).mean()), d1=d1)


def lost(g, eps_t, off, x, o, level):
    e = eps_t + off + 2 * g["lack"] + 2.0 ** -100
    return Q * 1.01 * g["p0"] * (2 * x / o + g["lack"] + o * e * e * (1 + g["p0"] / (2 - 2 * g["p0"]))) / log(2) + level / o


print("\n4. The test. row | steps | g | B | circle in nats and over B | level | log2 of the lack, of the coin's error | for 715, 24,310, 31,824, 1,081,575 and 5,200,300 seeds: margin in nats, far end over B and log2 of the chance below it, mean pass, log2 eps_t | bits lost at 2^-128 and 2^-192, order 256")
SIZES, GEO = (715, 24310, 31824, 1081575, 5200300), {}
for name, row in ROW.items():
    p2 = 151 if name == "2s" else 101
    gs = [geometry(row, n0, p2) for n0 in (SIZES[:3] if name == "2s" else SIZES)]
    g, err = gs[0], coin(gs[0]["L"], row[9], row[10])
    GEO[name] = eps = max(err + x["hid"] for x in gs)
    off, _, avg = xi(row, PART[name], ALPHA)
    a, b = (max(lost(x, eps, off, avg, ALPHA, lv) for x in gs) for lv in (128, 192))
    check(f"{name} | {g['d1']:.0f}, {g['d1'] * 2 / row[3]:.0f} | {(P - 1) // (2 * row[3] * row[4] * q):,} | {g['B']:.5f} | {g['L']:.4f}, {g['L'] / g['B']:.1f} | {g['top']:.4f} | {log2(max(x['lack'] for x in gs)):.1f}, {log2(err):.1f} | "
          + "; ".join(f"{x['eta']:.4f}, {x['far'] / x['B']:.1f}, {x['wrap']:.0f}, {x['mean']:.3f}, {log2(err + x['hid']):.1f}" for x in gs) + f" | {a:.3f}, {b:.3f}; largest pass {g['p0']:.3f}",
          max(x["wrap"] for x in gs) < -160 and b < 1 and max(x["lack"] for x in gs) < 2.0 ** -68 and eps < 2.0 ** -39.4)
print("   mean pass in two rounds with p' = 61, 101, 151 and 211, among 1,081,575 seeds:", {n: [round(geometry(ROW[n], 1081575, p)["mean"], 3) for p in (61, 101, 151, 211)] for n in ("2", "2f")}, "; on row 2s among 24,310:", [round(geometry(ROW["2s"], 24310, p)["mean"], 3) for p in (151, 211)])
check("control: nine compared bits fewer in each table of the coin leave 2^%.1f" % log2(coin(1.49, 128, 4, 9)), coin(1.49, 128, 4, 9) > 2.0 ** -39)

print("\n5. What a further saving loses, on row 3 and five sizes of an entry: bits at 2^-128 and 2^-192, at the best of the orders 128, 192, 256 and 320")
row, g, few, orders, res = ROW["3"], geometry(ROW["3"], 1081575), (1, 98, 147, 172, 196), (128, 192, 256, 320), {}
for label, k, kw in (("as printed", {}, {}), ("no mean over c", {}, dict(mean=False)), ("t_2 = 58", dict(t2=58), {}), ("t_2 = 56", dict(t2=56), {}), ("t_2 = 64", dict(t2=64), {}), ("t_1 = 46", dict(t1=46), {}), ("t_1 = 43", dict(t1=43), {}),
                     ("s_2 = 1.6", dict(s2="1.6"), {}), ("s_2 = 1.5", dict(s2="1.5"), {}), ("s_1 = 2.4", dict(s1="2.4"), {}), ("s_1 = 2.2", dict(s1="2.2"), {}), ("t_2 = 50", dict(t2=50), {}), ("s_2 = 1.3", dict(s2="1.3"), {})):
    parts = both(row, orders, few, **k)
    res[label] = [min((lost(g, GEO["3"], xi(row, parts, o)[0], xi(row, parts, o, **kw)[2], o, lv), o) for o in orders) for lv in (128, 192)]
    print(f"   {label}: " + ", ".join("%.3g (%d)" % x for x in res[label]), flush=True)
for lv in (9.0, 8.9, 8.7):
    h = geometry(row, 1081575, level=lv)
    print(f"   level {lv} B: pass {h['mean']:.3f} for {g['mean']:.3f}; " + ", ".join("%.3g" % lost(h, GEO["3"], *xi(row, PART["3"], ALPHA)[::2], ALPHA, x) for x in (128, 192)))
check("controls: 50 bits in the narrow table, or a hidden variance of 1.3, lose over five bits", min(res["t_2 = 50"][0][0], res["s_2 = 1.3"][0][0]) > 5)

print("   bits of a nonce (gates in one block, squares, u), and with three and four blocks: " + "; ".join("%s: %d, %d" % (name, *(1280 * (r[5] + 7 + 7 * b + 5 * r[1] - 1) + 1536 * (r[7] + 15 + 14 * b + 6 * r[1] - 10) + 256 * (r[1] + 1) for b in (0, 1))) for name, r in ROW.items()))
print("   with one table for both parts (variance 8, weight 4, rings 18 and 16, t = 59): %d" % (1280 * (74 + 98) + 1536 * (74 + 86) + 256 * 18))

print("\n6. Noise. row; h | wide part Chain(m; a), deviation | narrow part | and the factor")
keys = (HERE / "moulin_cores_keys.py").read_text()
pi = float(mp.pi)
exec("chain = [1, 6]" + keys.split("chain = [1, 6]")[1].split("worst, holds")[0])
w1 = w2 = draws = 0
holds = True
for name, row in ROW.items():
    n2, d1 = row[1], geometry(row, 715)["d1"]
    for h in range(1, 25):
        v1, v2 = (float(row[6]) * d1 * d1 + 32 * 1183 ** 2) / h, (float(row[8]) * (2 * d1 / row[3]) ** 2 + 1200 ** 2) / h
        a, b = fit(2 ** (n2 + 1) * sqrt(v1)), fit(2 ** n2 * sqrt(v2))
        w1, w2, holds, draws = max(w1, a[3]), max(w2, b[3]), holds and a[4] and b[4] and a[0] <= 11 and b[0] <= 10, max(draws, 1280 * (a[0] + 1) + 1536 * (b[0] + 1))
        if name in ("3", "2") and h in (1, 2, 3, 5, 9, 13):
            print(f"   {name}; {h} | ({a[0]}; {a[1]:,}), {a[2] / 2 ** (n2 + 1):.0f} | ({b[0]}; {b[1]:,}), {b[2] / 2 ** n2:.0f}")
one = 1280 * w1 + 1536 * w2
check(f"all chains for h = 1 to 24 meet the conditions of the lemma on samplers; at most {draws:,} draws; one party's noise costs 2^{log2(one):.2f}, and that of 25 over 2^65 attempts 2^{log2(25 * one) + 65:.1f} nat", holds and one < 2.0 ** -88)

print("\n7. Key generation with both parts modulo P")
third, top = (P - 1) // 3, P >> 40
w = next(x for x in (pow(g, third, P) for g in range(2, 99)) if x != 1)
root, kappa = min((w - w * w) % P, (w * w - w) % P), 2816 * log(1 + 2.0 ** -23) + 2 * log(P / (top << 40))
check(f"the exponent of the cube root is {pow(3, -1, third):,}, {root:,} squares to -3, P' = {top} 2^40, and the factor is {exp(kappa):.4f} or {kappa / log(2):.4f} bit",
      (root * root + 3) % P == 0 and comb(25, 12) * (2 ** 26 - 1) + 8 < P)
y1 = 16 * (1280 + 12 * 1536)
check(f"Y_1 <= {y1:,} and Y_2 < 2^{log2(127 * y1 * y1):.1f} lie under P; six candidates of nine bits hold fewer than two under {top} with chance {(1 - top / 512) ** 6 + 6 * top / 512 * (1 - top / 512) ** 5:.0e}", 127 * y1 * y1 < P)
space = {"__file__": str(HERE / "seed_engine_costs.py"), "__name__": "x"}
with contextlib.redirect_stdout(io.StringIO()):
    exec((HERE / "seed_engine_costs.py").read_text().split("class Cores")[0], space)
batch, blocks, values = space["batch"], space["blocks"], space["values"]


def keygen(M, f, wide, narrow, tests, bare=7):
    """kB sent, rounds and GB of streams: wide coefficients are made modulo P and moved, narrow ones are made modulo q.
    Of the places of the key test, bare ones draw neither a source nor a mask. The check ring over P takes six values for an element."""
    two, one, flat = (2 * f + 1) / M, (f + 1) / M, M > 3 * f
    products = 4 * wide + 128 * wide + 127 + tests
    kb = 49 / 8 * ((4 * wide + 128 + tests) * two + (wide + 2) * one) + 23 / 8 * (4 * narrow * two + 1536 * one) + 32 * one
    y, whole = batch(M, f, 1, residues=max(4 * narrow, 1), flat=flat), (values(blocks(products)) + 1) * (not flat) + M * (2 - flat)
    kb += y["sent"] + 37 * ((values(blocks(products)) * two + one) * (not flat) + M - 1)
    stream = comb(M - 1, f) * (49 * 2 ** 49 / P * (4 * wide + 128 + tests - bare + 6 * whole) + 26 * wide + 23 * 4 * narrow) + y["stream"]
    return kb / 1e3, 19 + (len(blocks(products)) + 1) * (not flat), stream / 8e9


x = [keygen(M, f, 1280, 1536, 12 * 26 + 80 + 4 * 96 + 2)[0] for M, f in ((17, 8), (25, 12), (25, 8))]
check("control: the same count gives Serac's printed 68, 69 and 45 kB: %.0f, %.0f, %.0f" % tuple(x), all(abs(u - v) < 1 for u, v in zip(x, (68, 69, 45))))
for M, f, T in ((4, 1, 3), (5, 2, 5), (10, 3, 7), (13, 4, 9), (17, 8, 17), (25, 8, 17), (25, 12, 25)):
    kb, rounds, stream = keygen(M, f, 2816, 0, 6 * 26 + 80 + 4 * 96 + 2)
    print(f"   {M}, {f}: {kb:.0f} kB in {rounds} rounds; streams {stream:.3g} GB")

print("\n8. The chance that an accepted attempt has at most 55 hints, with Moulin's Pick, by the deviation of all noise on w beside c t_0")
sys.path.insert(0, str(HERE.parent / "moulin"))
GAMMA2, Matrix, centre, expand_a, power2round, rotations = (getattr(importlib.import_module("_mldsa"), x) for x in "GAMMA2 Matrix centre expand_a power2round rotations".split())
Offsets, challenge, pick, rd = (getattr(importlib.import_module("_pick"), x) for x in "Offsets challenge pick rd".split())
from scipy.special import erfc
WIDTHS, roots, acc, n = range(15000, 21501, 500), np.exp(2j * np.pi * np.arange(128) / 128)[:, None], np.zeros((2, 14)), 0
within = lambda d, s: (lambda p: (np.fft.fft(np.prod(1 - p + p * roots, axis=1)).real / 128)[:56].sum())((lambda p: p[p > 1e-10])(erfc((GAMMA2 - abs(d)) / s / sqrt(2)) / 2))
for _ in range(32):
    s, A = rng.integers(-4, 5, 2816), expand_a(rng.bytes(32))
    mat, offs = Matrix(A), Offsets(A)
    t0 = power2round((mat.times(s[:1280]) + s[1280:]) % q)[1]
    turns = np.concatenate([rotations(t0[i:i + 256]) for i in range(0, 1536, 256)]).astype(float)
    for i in range(25):
        w, plus, mu = rng.integers(0, q, 1536), mat.times(rng.integers(-4, 5, 1280)) % q, rng.bytes(64)
        w14 = (rd(w) + rd(plus)) % 2 ** 14
        k, w1, _, ch, _ = pick(mu, w14, offs)
        acc[0] += [within(centre(w + plus + offs.product(k) + (turns @ ch).astype(np.int64) - w1 * 2 * GAMMA2, q), x) for x in WIDTHS]
        if i < 3:
            w1, _, ch, _ = challenge(mu, w14)
            acc[1] += [within(centre(w + plus + (turns @ ch).astype(np.int64) - w1 * 2 * GAMMA2, q), x) for x in WIDTHS]
    n += 1
fits, plain = acc[0] / (25 * n), acc[1] / (3 * n)
print("   " + ", ".join(f"{x:,}: {y:.3f}" for x, y in zip(WIDTHS, fits)))
mid = np.interp(18700, WIDTHS, fits), np.interp(18700, WIDTHS, plain)
check("at 18,700 the chances with and with no offset are %.2f and %.2f (96 attempts), within 0.015 and 0.06 of the 0.96 and 0.34 of moulin/rates.out" % mid, abs(mid[0] - 0.96) < 0.015 and abs(mid[1] - 0.34) < 0.06)
sys.exit(1 if bad else 0)
