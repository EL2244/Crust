"""Prices of Frazil with each lever of proofs/frazil-levers.md, for 3 to 13 parties.

Run:  python3 frazil_levers_costs.py              (about two minutes)
      python3 frazil_levers_costs.py --controls   takes two shallow bits from each group; the check on the shared coins must then fail

The model is that of moulin_tables_costs.py with switches, and with none it returns Table 2 of proofs/frazil.md.
An entry gives kB sent by the busiest party for a later signature, at a mean number of rounds after the message.
Switches: D, H, A, Y and I are the five levers, with terms of eight bits under Y. B takes the best cut of 5 to 9 bits, and G a grid in place of the cut.
"""
import sys
from functools import lru_cache
from itertools import product
from _frazil_levers import *
from _frazil_levers import _text
import _centred as CE
from _committees import filter_loss
from _few import _fit
from _shallow import best as shortest, options

B0 = {"__file__": str(HERE / "moulin_tables_costs.py"), "__name__": "base"}
with contextlib.redirect_stdout(io.StringIO()):
    exec((HERE / "moulin_tables_costs.py").read_text().split('\nprint("1. Controls")')[0].replace('"--controls" in sys.argv', "False"), B0)
ring_check, pick, FIT, KIT, primes, EP, SQUARES, ndtr, sqrt = (B0[x] for x in ("ring_check", "pick", "FIT", "KIT", "primes", "EP", "SQUARES", "ndtr", "sqrt"))
checked = lru_cache(None)(ring_check)
ring_check = lambda M, f, slots, rows, n, products: checked(M, f, slots, round(rows, 3), n, round(products, 3))
LESS, bad, Q, RIME = 2 * ("--controls" in sys.argv), [], q, _fit.hint_curve(65)[0]


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


rng, tw = np.random.default_rng(5), np.exp(1j * np.pi * np.arange(256) / 256)
auto = lambda x: np.rint((np.fft.ifft((abs(np.fft.fft(x * tw)) ** 2).sum(-2)) * tw.conj()).real)[:, :128]
G1, G5, G0 = (auto(rng.integers(-4, 5, (20000, n, 256))) for n in (5, 5, 1))


def bound(g, rate=0.99):
    """The least bound on the length of the shift over pairs of caps that this share of keys meets."""
    a, b = g[:, 0], (g[:, 1:] ** 2).sum(1)
    return min(sqrt(49 * x + 2 * sqrt(1250 * np.quantile(b[a <= x], rate / (a <= x).mean()))) for x in np.quantile(a, 1 - (1 - rate) * np.array((0.8, 0.6, 0.4, 0.2, 0.1))))


NU = {(rho, c): bound(G1 + rho * G5 + rho / (4 if c else 1) * G0) for rho in (10, 12) for c in (0, 1)} | {(12, 0): 3140}
NU1, NU2, TYP = bound(G1, 0.995), bound(G5 + G0, 0.995), sqrt(49 * (1280 + 12 * 1536) * 20 / 3)
T3, T4 = mpf(8) / 3, mpf(8)
TAB = {(s, h, deep): (table(52 if deep else 48 - s, v / 3, 3, h), table(64 if deep else 59, v, 4, h)) for s, v in enumerate((T4, mpf("6.8"))) for h, deep in ((0, 0), (0, 1), (1, 1))}
SHARE = dict(k=17 - LESS, g=64, d=5)
small = lambda M, f, on: primes(comb(M, f)) if "M" not in on else (13, 17, 19, 23, 29, 31) if M < 13 else (17, 19, 23, 29, 31, 37)


def leaders(n, w, N, f):
    """Lever L, with no proof: f leaders add the pieces that they hold and enter the carries as inputs, and all add f + 2 numbers. Bits from a panel, bits from one party, and lifted bits."""
    W, inputs, high = w + 1, 0, [0] * 8
    for k in (comb(N - 1 - i, f - i) for i in range(f)):
        over, cols = (k * (2 ** W - 1)).bit_length() - W, [k] * W + [0] * 8
        for c in range(W + over - 1):
            cols[c + 1], inputs = cols[c + 1] + cols[c] // 2, inputs + cols[c] // 2
        high = [x + (i < over) for i, x in enumerate(high)]
    carry = low = 0
    for _ in range(W):
        bits = f + 2 + carry
        carry, low = bits // 2, low + bits // 2 - (bits % 2 == 0)
    need, costs = ((comb(N, f) + 1) * (2 ** W - 1) >> W).bit_length(), []
    for stop in range(1, 5):      # the columns above W are added up to this one, and the bits of the others are lifted one by one
        t, cost, up = [high[0] + carry] + high[1:] + [0], 0, 0
        for c in range(need):
            if t[c] and c < min(stop, need - 1):
                cost, t[c + 1], up = cost + t[c] // 2 + 1 + n - W - c, t[c + 1] + t[c] // 2, up + 1
            elif t[c]:
                cost += (t[c] > 1 or high[c] > 0) + n - W - c if c == need - 1 else high[c] + t[c] * (n - W - c)
                up += 1 if c == need - 1 else t[c]
        costs.append((cost, up))
    return low + W + min(costs)[0], inputs, min(costs)[1]


def carries(w, sets, half):
    """Carries of the adders on one column of pieces, and those of the top step."""
    carry, total = int(not half), 0
    for _ in range(w + 1):
        bits = sets + 1 + carry
        carry = bits // 2
        total += carry - (bits % 2 == 0)
    return total, carry // 2


def lifted(m, w, on, N, f, share):
    """The cheapest way to bring a place into its ring: bits sent, and squares for the check (six as in the base, or the bits that are lifted after adders)."""
    half = "H" in on
    ways = [(lifts(m, w, half), 6)] + [(lifts(m, w, half, N), 1 + carries(w, N, half)[1])] * bool("A" in on and N and f == 1)
    return min(ways + ([(lambda a, b, up: (a + b / share, up))(*leaders(m, w, N, f))] if "L" in on and f < 3 else []), key=lambda x: x[0])


def squares(row, on, N, f=1, share=1):
    """Squares of a nonce that the check covers."""
    n = row["n"]
    return sum(c * lifted(m, w, on, N, f, share)[1] for c, m, w in ((1280, n - ("S" in on), 4), (1280, n - 1, 5), (256, n - 1 + ("C" in on), 5)))


def nonce(row, on, N, f=1, share=1):
    """Bits of the wide part, of the narrow part and of u. share: the parties that send a bit of a kept place, in the mean."""
    n, half = row["n"], "H" in on
    g = [gates(t, **SHARE)[0] if "D" in on else gates(t)[0] for t in TAB[row["row"] == "2s", half, "D" in on or half]]
    lift = lambda m, w: lifted(m, w, on, N, f, share)[0]
    n1 = n - ("S" in on)      # the wide test of a staged form needs 16 bits for the far end of Lemma 6
    return (1280 * (g[0] + lift(n1, 4)) + 256 * (n1 + half) * ("S" in on), 1280 * (g[1] + lift(n - 1, 5)) + 256 * (g[1] + lift(n - 1 + ("C" in on), 5)),
            256 * (n + half) if "S" not in on else 256 * (n - 1 + half))      # a staged test opens the wide u once, with the wide part


def chances(row, M, f, T1, T2, r, two, on, ry=8):
    step, rho, c = row["k"] * Q / 2 ** (row["n"] - 1), row.get("rho", 12), "C" in on
    v, (s1, s2), M0 = row["v"], row["s"], float(np.prod(small(M, f, on), dtype=float))
    d1, v1 = row.get("d1", rho * step / 2), row.get("v1", 4 * v / rho)
    wide = sqrt(d1 ** 2 * (v1 + s1 * T1 / (T1 - f)) + 32 * 1183 ** 2 * T1 / (T1 - f))
    terms = T1 * ("Y" in on)      # each cut term adds an error on one cell
    dev = lambda x: sqrt(x ** 2 * (v + s2 * T2 / (T2 - f)) + 1200 ** 2 * T2 / (T2 - f) + (Q / 2 ** r) ** 2 * T2 / 12)
    def test(B, L, level):
        eta = L * (10.9 * sqrt(comb(M, f) * (2.0 ** -44 + two * SQUARES / M0 ** 2)) + two * 448 / M0)
        return exp(-level * B - eta - two * len(small(M, f, on)) / 2 * L / row.get("p", 1)) * -np.expm1(-L / row["G"]) * row["G"] / L
    nu = NU[rho, c] * (1.09 * TYP / 3140 if "T" in on else 1)
    if "S" in on:
        p1, p2 = test(NU1 / (sqrt(v1) * d1), 2 ** (row["n"] - 1) / (v1 * d1), 9.2), test(NU2 / (sqrt(v) * step), 2 ** (row["n"] - 1) / (v * step), 9.2)
    else:
        p1, p2 = 1, test(nu / (sqrt(v1) * d1), 2 ** row["n"] / (v1 * d1), row["level"])
    inside, scale = 1 - beyond(wide, terms, ry), 1 if "P" in on else 20400 / 18600
    box = inside ** 1280 if not c else inside ** 1024 * (1 - beyond(np.hypot(wide, CE.OFFSET), terms, ry)) ** 256
    if c:
        fit = float(CE.hints(dev(step) * scale, min(dev(2 * step) * scale, 70000)) * box) - 0.005 if dev(step) * scale < 33000 else 0
    elif "P" in on:
        fit = (RIME(dev(step)) - filter_loss(dev(step)) - 0.005) * box if dev(step) < 24000 else 0
    else:
        fit = float(np.interp(dev(step), list(FIT), list(FIT.values()), right=0)) * box
    return p1, p2, fit, sqrt(wide ** 2 + terms * (Q / 2 ** ry) ** 2 / 12), dev(step), sqrt((s1 * d1 ** 2 + 32 * 1183 ** 2) / (T1 - f))


def forms(two, on):
    base = B0["TWO"] if two else B0["THREE"]
    if not set(on) & set("PCS"):
        return base
    out = list(base) if "S" not in on and "C" not in on else []
    for row in base:
        if row["row"] == "2s" or row.get("p") in (61, 211):
            continue
        m = row["k"] // 43
        for k in range(43, 66 if "C" in on else 52, 2):
            if "S" in on:
                out += [dict(row, k=k, d1=x * Q / 2 ** 15, v1=8 / 3) for x in (129, 140, 150, 160)]
            else:
                out += [dict(row, k=k * m, rho=rho, s=(2.6 if rho == 12 else 2.3, 1.7)) for rho in (10, 12)]
    if two and "S" not in on:      # the ring of 17 bits in two rounds, at the variance 6.8
        out += [dict(r, k=k) for r in base if r["row"] == "2s" for k in range(46, 70 if "C" in on else 54, 2)]
    return out


@lru_cache(None)
def rows(M, f, T, slots, N, two, on="", size=36):
    show, out, lanes, E = 1 / slots if slots > 1 else (2 * f + 1) / M, [], T - f, 32 if M + slots > 32 else 33
    size, PRIMES = slots * round(size / slots), small(M, f, on)
    for row in forms(two, on):
        if row["row"] == "2s" and comb(M, f) >= 2 ** 15:
            continue
        n, G = row["n"], row["G"]
        (b1, b2, bu), ring = nonce(row, on, N, f, M * show), squares(row, on, N, f, M * show) + 2816
        gw, gn = (gates(t, **SHARE)[0] - 4 - i if "D" in on else gates(t)[0] - 4 - i for i, t in enumerate(TAB[0, 0, "D" in on]))      # kept places under plain masks
        if "A" in on and f == 1:      # where adders serve, magnitude places and carries stay under plain masks too
            gw += (4 + carries(4, N, "H" in on)[0]) * (lifts(n, 4, "H" in on, N) < lifts(n, 4, "H" in on))
            gn += (5 + carries(5, N, "H" in on)[0]) * (lifts(n - 1, 5, "H" in on, N) < lifts(n - 1, 5, "H" in on))
        kg, kl, kp = KIT[G]
        kit, products, both = kg + kl + 22, 1280 * 65 + 1536 * 84, 1 + ("S" in on)
        for T1 in range(f + 1, min(M, f + 6) + 1):
            for T2 in sorted({f + 1, f + 2, (3 * f + 3) // 2, 2 * f + 1, (M + 2 * f + 1) // 2, M}):
                for r, ry in product((11, 12, 13), (5, 6, 7, 8, 9) if "B" in on else (8,)):
                    p1, p2, fit, wide, narrow, own = chances(row, M, f, T1, T2, r, two, on, ry)
                    if fit < 0.8 or T2 > M:
                        continue
                    test, ybytes = p1 * p2, 160 * ry if "Y" in on else 160 * log2(np.ceil(1.33 * Q / own)) if "G" in on else 3680
                    a = 1 / (test * fit)
                    aw = 1 / (p1 * fit) if "S" in on else a
                    for K in (1, 2, 3, 4, 5, 6):
                        for ahead in (0, 1) if not two else (1,):
                            for index in (0, 1) if "I" in on and not two else (0,):
                                steps = 1 / (1 - (1 - test) ** K) / fit
                                bodies, lists, point = K * steps, 1 / fit, 3680 * (20 / 23 if "Z" in on else 1) / lanes
                                if two:
                                    kits, rounds = a, lists + steps
                                    online = lists * (64 + T * E) + bodies * (len(PRIMES) * (33 * (f + 1) + 1) + point)
                                    tab = (sum(p - 1 for p in PRIMES) + row["p"] - G) * 33 + 2 * (M - 1) * 32
                                    more = kits * ((f + 1) * (tab + 784) + (2 * f + 1) * G * (f + 1) * E)
                                else:
                                    kits, rounds = both * (bodies + ahead * K * lists), (1 + ahead + index) * lists + (2 - ahead) * steps
                                    online = lists * (64 + T * E) + 7 * kits + steps * (f + 1) * EP + bodies * (both * T * E + 8 * index) + (lists if index else bodies) * point      # a tag of eight bytes in place of the point
                                    more = 0
                                one = ring_check(M, f, slots, size * (products + kits / a * kp), 22, size * (ring + kits / a * 40))
                                cn, ck = ring_check(M, f, slots, size * products, n + ("H" in on), size * ring), ring_check(M, f, slots, 256 * kp, 22, 256 * 40)
                                apart = {x: cn[x] + ck[x] * kits / a * size / 256 for x in cn}
                                fx, bits = one if two or one["sent"] < apart["sent"] else apart, aw * b1 + a * (b2 + bu)
                                base = bits * show * (1.01 if slots > 1 else 1) / 8 + kits * kit * show / 8 + a / size * (fx["sent"] + two * EP * (M - 1))
                                move = a * (ybytes * T1 + 192 * r * T2) + more
                                out.append(dict(any=(base + move / M + online) / 1e3, rounds=rounds, down=(bits / 8 + a * (2688 + fx["down"] / size) + kits * (kit / 8 + two * 784) + 100 * bodies + 200 * lists) / 1e3,
                                                profile=(row["row"], row.get("p"), row["k"], row.get("rho"), row.get("d1"), T1, T2, r, ry), cut=ry, nonce=bits / a / 1e3, tries=a, unseen=a * ((1280 * gw + 1536 * gn) * f / M / 8 - 64 * 83 / size) / 1e3, y=a * ybytes * T1 / M / 1e3,
                                                at=f"row {row['row']}, k {row['k']}, rho {row.get('rho', 12)}, panels {T1} and {T2}, {r} digits, widths {wide:.0f} and {narrow:.0f}, test {test:.3f}, format {fit:.3f}; {K} a step{', masks ahead' * (ahead and not two)}{', index first' * index}"))
    keep = {}
    for x in out:      # the cheapest profiles are enough for the search over mixes
        keep.setdefault(x["profile"], []).append(x)
    best = {p for cap in (2.15 if two else 3.1, 2.25 if two else 3.2, 9) for p in sorted(keep, key=lambda p: min([x["any"] for x in keep[p] if x["rounds"] <= cap] or [1e9]))[:150 if "B" in on else 25]}
    return [x for p in keep if p in best for x in keep[p]]


CELLS = (("3 of 3, 1", 3, 1, 3, 1), ("3 of 4, 1", 4, 1, 3, 2), ("4 of 4, 1", 4, 1, 4, 2), ("3 of 5, 1, fixed set or option 1", 5, 1, 3, 2), ("5 of 5, 1", 5, 1, 5, 2), ("5 of 5, 2", 5, 2, 5, 1),
         ("5 of 7, 2", 7, 2, 5, 3), ("7 of 7, 2", 7, 2, 7, 3), ("7 of 7, 3", 7, 3, 7, 1), ("7 of 10, 3", 10, 3, 7, 4), ("10 of 10, 3", 10, 3, 10, 4), ("9 of 9, 4", 9, 4, 9, 1), ("9 of 13, 4", 13, 4, 9, 5), ("13 of 13, 4", 13, 4, 13, 5),
         ("three prepare and sign, key of 4", 3, 1, 3, 1, 4), ("three prepare and sign, key of 5", 3, 1, 3, 1, 5), ("13 of 19, 6", 19, 6, 13, 7), ("17 of 25, 8", 25, 8, 17, 9))
AT = ((1, 2.15), (1, 2.25), (0, 3.1), (0, 3.2), (0, 3.5), (0, 4.2), (0, 5))


def line(cell, on, at=AT, key="any"):
    res = {two: rows(*(cell + cell[1:2])[1:6], two, on.replace("S", "").replace("I", "") if two else on) for two in {t for t, _ in at}}
    return [pick(res[two], r, "any") for two, r in at]


show = lambda xs, key="any": ", ".join("-" if x is None else f"{x[key]:.2f}" for x in xs)
PROVED = "DHAYI"
print("1. Controls: with no lever, Table 2 of the file on Frazil at 2.15 and 3.2 rounds")
for i, want in ((0, (137, 110)), (1, (78, 59)), (5, (137, 109)), (6, (60, 42)), (9, (52, 34)), (11, (141, 110)), (12, (49, 29))):
    x = line(CELLS[i], "", ((1, 2.15), (0, 3.2)))
    check(f"{CELLS[i][0]}: {show(x)}, printed {want}", all(abs(u["any"] - v) <= 0.55 for u, v in zip(x, want)))
check(f"the bound on the shift from 20,000 keys is {bound(G1 + 12 * G5 + 12 * G0):.0f}, printed 3,140", abs(bound(G1 + 12 * G5 + 12 * G0) / 3140 - 1) < 0.006)

print("\n2. Tables. row, half integers | t, leading bits, last magnitude, rows with a split cell (a row lacks one cell at most) | log2 of psi / nu^2 | log2 of |N - 1|, Xi for each c, Xi in the mean | log2 Lambda_D, and for any filling | bits lost at 2^-128 and 2^-192, the most over rows and numbers of seeds")
C["ld"] = ld
for name in ("xi", "coin", "walk", "geometry", "lost"):
    exec("def " + name + _text.split("\ndef " + name)[1].split("\n\n\n")[0], C)
ORDER = 4096
raised = lambda loss, level, lam: loss * (1 - 1 / ORDER) + level / ORDER + 2.0 ** 65 * lam / log(2)
for names in (("3", "2", "2f"), ("2s",)):
    row = C["ROW"][names[0]]
    step = mpf(row[4]) * q / 2 ** row[1]
    geo = [(g, C["coin"](g["L"], *C["ROW"][x][9:11]) + g["hid"]) for x in names for n0 in (3, 715, 31824, 1081575, 5200300)[:5 - 2 * (x == "2s")] for g in [C["geometry"](C["ROW"][x], n0, 151 if x == "2s" else 101)]]
    for half, t1, t2 in ((0, row[5], row[7]), (0, 52, 64), (1, 52, 64), (1, 49, 62)):
        one, two = table(t1, 4 * mpf(row[2]) / 12, 3, half), table(t2, mpf(row[2]), 4, half)
        parts = [(a, {256: b}) for a, b in (ratios(one, row[6], step * 6), ratios(two, row[8], step))]
        (off, _, avg), each, new = C["xi"](row, parts, 256), C["xi"](row, parts, 256, False)[2], t1 == 52
        lam_d, any_d = (20 * overflow(one, order=ORDER, worst=w, **SHARE) + 24 * overflow(two, order=ORDER, worst=w, **SHARE) if new else 0 for w in (0, 1))
        loss = [max(C["lost"](g, eps, off, avg, 256, lv) for g, eps in geo) for lv in (128, 192)]
        loss = [raised(x, lv, lam_d) if new else x for x, lv in zip(loss, (128, 192))]
        cells = "; ".join(f"{t['t']}, {t['lead']}, {t['last']}" + (f", {sum(r[0][0] != r[0][1] for r in shallow(t, SHARE['k'])['rows'].values())}" if new else "") for t in (one, two))
        check(f"{' '.join(names)}, {half} | {cells} | {log2(parts[0][1][256]):.1f}, {log2(parts[1][1][256]):.1f} | {log2(off):.1f}, {log2(each):.1f}, {log2(avg):.2f} | " + (f"{log2(lam_d):.2f}, {log2(any_d):.2f}" if new else "-") + " | %.3f, %.3f" % tuple(loss),
              off < 2.0 ** -52 and each < 2.0 ** -59.4 and avg < 2.0 ** (-62 if new else -61.4) and lam_d < 2.0 ** -71.4 and any_d < 2.0 ** -69.7 and loss[0] < 0.71 and loss[1] < 0.98)
one, two = table(48, T3, 3, 1), table(59, T4, 4, 1)
x = C["xi"](C["ROW"]["3"], [(a, {256: b}) for a, b in (ratios(one, "2.6", 32992), ratios(two, "1.7", 5499))], 256)[2]
check(f"control: on half integers at the printed depths Xi in the mean is 2^{log2(x):.1f}, over the bound 2^-61.4", x > 2.0 ** -61.4)
for name, made, t1, t2 in (("the parent's masses under (H)", 0, 48, 59), ("the deeper masses for half integers with no (H)", 1, 52, 64)):
    one, two = (dict(table(t, v, i, made), half=1 - made) for t, v, i in ((t1, T3, 3), (t2, T4, 4)))
    off, _, x = C["xi"](C["ROW"]["3"], [(a, {256: b}) for a, b in (ratios(one, "2.6", 32992, sizes=(1, 60, 196)), ratios(two, "1.7", 5499, sizes=(1, 60, 196)))], 256)
    var = [float(sum((j + mpf(t["half"]) / 2) ** 2 * m for j, m in enumerate(t["m"])) / 2 ** t["bits"]) for t in (one, two)]
    check(f"control: {name} have the variances {var[0]:.2f} and {var[1]:.2f} for 2.67 and 8, |N - 1| of 2^{log2(off):.0f} and Xi of 2^{log2(x):.0f}", off > 2.0 ** -52 and x > 1)
for half in (0, 1):      # one bit that picks for a whole group makes its places depend on each other: the leading term of the chi-square
    x = 0
    for tab, groups in ((table(52, T3, 3, half), 20), (table(64, T4, 4, half), 24)):
        lean = [mpf(0)] * len(tab["m"])
        for G, r in shallow(tab, 17)["rows"].items():
            lean[r[0][0]] += mpf(2) ** -(G + tab["idx"])
            lean[r[0][1]] -= mpf(2) ** -(G + tab["idx"])
        x += groups * comb(64, 2) * sum(u * u * 2 ** tab["bits"] / m for u, m in zip(lean, tab["m"]) if m) ** 2
    check(f"control: one picking bit for a whole group, on {('whole', 'half')[half]} integers, gives a chi-square near 2^{log2(x):.0f} for a nonce", x > 2.0 ** -20)
stated = lambda mean, lv: C["lost"](dict(p0=0.588, lack=2.0 ** -68.1), 2.0 ** -39.4, 2.0 ** -52, 2.0 ** mean, 256, lv)
print("   at the printed bounds: the parent loses %.3f and %.3f, the levers %.3f and %.3f, and %.3f and %.3f for any filling; the far end rises by %.3f bit" % (
    *(stated(-61.4, lv) for lv in (128, 192)), *(raised(stated(-62, lv), lv, 2.0 ** d) for d in (-71.4, -69.7) for lv in (128, 192)), raised(0, 94, 2.0 ** -71.4)))
print("   the cut: deviation of the error of one term at 5 to 9 bits", [round(q / 2 ** r / sqrt(12)) for r in range(5, 10)], "; steps of a grid for 1 to 5 honest senders on row 3:", [int(np.ceil(1.33 * q / sqrt((2.6 * 32992 ** 2 + 32 * 1183 ** 2) / h))) for h in range(1, 6)])
print("   other groups, wide and narrow: own fair bits, places, deep coins | gates | rounds | log2 of the cost for a nonce | kbit of a nonce with (H)")
for k, g1, g2, d in ((17, 64, 64, 5), (17, 40, 48, 5), (16, 128, 128, 6), (19, 32, 32, 4)):
    a, b = TAB[0, 1, 1]
    x, y = gates(a, k, g1, d), gates(b, k, g2, d)
    print(f"   {k}, {g1} and {g2}, {d} | {x[0]:.1f}, {y[0]:.1f} | {max(x[1], y[1])} | {log2(1280 / g1 * overflow(a, k, g1, d, ORDER) + 1536 / g2 * overflow(b, k, g2, d, ORDER)):.1f} | {(1280 * (x[0] + 75) + 1536 * (y[0] + 81) + 4608) / 1e3:.0f}")
print("   gates on the tables of row 2s, whole and half integers:", [[round(gates(t, **SHARE)[0], 1) for t in TAB[1, h, 1]] for h in (0, 1)], "; with the full index on row 3:", [round(gates(t, short=False, **SHARE)[0], 1) for t in TAB[0, 1, 1]])
print("   bits that bring a place into its ring, wide and narrow: squares", lifts(17, 4), lifts(16, 5), "; on half integers", lifts(17, 4, 1), lifts(16, 5, 1), "; adders for 3 to 7 and 10 sets", [(lifts(17, 4, 1, s), lifts(16, 5, 1, s)) for s in (3, 4, 5, 6, 7, 10)],
      "; on whole integers", [(lifts(17, 4, 0, s), lifts(16, 5, 0, s)) for s in (3, 4, 5)])
print("   kbit of a nonce on row 3, with no adders and for 3, 4 and 5 sets:", {on or "none": [round(sum(nonce(B0["THREE"][0], on, s)) / 1e3) for s in (0, 3, 4, 5)] for on in ("", "D", "DH", "DHA")}, "; (H) alone at t = 49 and 62:", round((1280 * (56 + 75) + 1536 * (77 + 81) + 4608) / 1e3))
quick = [min(x[:2] for x in shortest(options("choice", i, n, i)) if x[1] <= 12) for i, n in ((4, 47), (5, 58), (4, 51), (5, 63))]
print("   short circuits with no sharing, gates and rounds: printed tables", quick[:2], "; deeper tables", quick[2:], "; kbit of a nonce %.0f, and on the deeper tables %.0f with (H) and %.0f without" % ((1280 * (quick[0][0] + 79) + 1536 * (quick[1][0] + 86) + 4352) / 1e3, (1280 * (quick[2][0] + 75) + 1536 * (quick[3][0] + 81) + 4608) / 1e3, (1280 * (quick[2][0] + 79) + 1536 * (quick[3][0] + 86) + 4352) / 1e3))
print("   with one round more, as under the rule for groups of the specification:", min(x[:2] for x in shortest(options("choice", 5, 63, 5)) if x[1] <= 13))
CH = dict(sqrt=sqrt, exp=exp, pi=np.pi, ceil=lambda x: int(np.ceil(x)))
exec("chain = [1, 6]" + (HERE / "moulin_cores_keys.py").read_text().split("chain = [1, 6]")[1].split("worst, holds")[0], CH)
for name, row in C["ROW"].items():
    d2 = row[4] * q / 2 ** row[1]
    got = [(CH["fit"](2 ** (row[1] + 2) * sqrt((float(row[6]) * 36 * d2 * d2 + 32 * 1183 ** 2) / h)), CH["fit"](2 ** (row[1] + 1) * sqrt((float(row[8]) * d2 * d2 + 1200 ** 2) / h))) for h in range(1, 25)]
    one = 1280 * max(a[3] for a, _ in got) + 1536 * max(b[3] for _, b in got)
    check(f"chains of the noise under (H), row {name}: m up to {max(a[0] for a, _ in got)} and {max(b[0] for _, b in got)}, one party's noise costs 2^{log2(one):.2f}", all(a[4] and b[4] for a, b in got) and one < 2.0 ** -88.4)
if LESS:
    sys.exit(len(bad) != 4)

FEW, MAIN = ((1, 2.15), (0, 3.2), (0, 5)), (0, 1, 6, 9, 12)
print("\n3. One lever at a time, at 2.15, 3.2 and 5 rounds:", "; ".join(CELLS[i][0] for i in MAIN))
for on in ("", "D", "DH", "A", "Y", "I"):
    print(f"   {on or 'none'} |", " | ".join(show(line(CELLS[i], on, FEW)) for i in MAIN), flush=True)
print("   on top of the five proved levers: S staged test, M smaller primes, Z responses of 20 bits, T mean over c, P Rime's pick, L leaders, C centred row")
for on in ("", "S", "M", "Z", "T", "P", "L", "C", "CTML"):
    print(f"   {PROVED + on} |", " | ".join(show(line(CELLS[i], PROVED + on, FEW)) for i in MAIN), flush=True)
print("   leaders on other cells:", "; ".join(f"{CELLS[i][0]}: {show(line(CELLS[i], PROVED + 'L', FEW))}" for i in (3, 5, 14, 15)))
print("   the staged test passes with", sorted({round(float(p1 * p2), 2) for r in forms(0, "S") for p1, p2, fit, *_ in [chances(r, 4, 1, 2, 3, 11, 0, "S")] if fit > 0.9}))

print("\n4. All cells at", [r for _, r in AT], "rounds: no lever | five levers | with a centred row | at 2.15, 3.2 and 5: the best cut of 5 to 9 bits, its bits; a grid in place of the cut | received at 3.2: no lever, five levers, with unseen parts")
late, gain, near, cuts = [], [], [], set()
for cell in CELLS:
    a, b, c = [line(cell, on) for on in ("", PROVED, PROVED + "C")]
    late += [["index first" in x["at"] for x in (b[0], b[3], b[6])]]
    cut, grid = line(cell, PROVED + "B", FEW), line(cell, "DHAGI", FEW)
    cuts |= {x["cut"] for x in cut}
    gain, near = gain + [b[i]["any"] - x["any"] for i, x in zip((0, 3, 6), cut)], near + [b[i]["any"] - x["any"] for i, x in zip((0, 3, 6), grid)]
    print(f"   {cell[0]} | {show(a)} | {show(b)} | {show(c)} | {show(cut)}, {[x['cut'] for x in cut]}; {show(grid)} | {a[3]['down']:.0f}, {b[3]['down']:.0f}, {b[3]['down'] - b[3]['unseen']:.0f}"
          f"\n      at 2.15: {b[0]['at']}\n      at 3.2: {b[3]['at']}; {b[3]['tries']:.2f} attempts; centred: {c[3]['at']}\n      at 5: {b[6]['at']}", flush=True)
check("the cells at five rounds send the index first, and those at 2.15 and 3.2 rounds do not", all(x == [False, False, True] for x in late))
check(f"the best cut takes {min(cuts)} to {max(cuts)} bits and saves {min(gain):.2f} to {max(gain):.2f} kB against eight bits, and a grid saves {min(near):.2f} to {max(near):.2f}", min(cuts) > 5 and min(gain) > -0.005 and max(gain) < 0.4 and max(np.abs(near)) < 0.15)
print("   two terms beside a deviation of 93,017, at 8 to 4 bits: share of attempts inside the box", [round((1 - beyond(93017, 2, r)) ** 1280, 3) for r in (8, 7, 6, 5, 4)])

print("\n5. Few sign alone, on deposits: the model of moulin_alone_costs.py, at 3.2, 4.2 and 5 rounds, on the cheaper of its two forms")
text = (HERE / "moulin_alone_costs.py").read_text().split('\nprint("1. Controls")\ncheck(f"a helper')[0]
for on in ("", "DHA", "DHAY"):
    src = text if not on else text.replace('nonce_bits(17, gates) - 1280 * (x != "3")', "BITS[M, x]").replace("2816 * 7 + kits", "RING[M] + kits")
    if "Y" in on:
        src = src.replace("test, fit = chances(row, M, f, T1, T2, r, 0)[:2]", "test, fit, wide = chances(row, M, f, T1, T2, r, 0)[:3]; fit *= ((1 - beyond(wide, T1)) / (1 - beyond(wide))) ** 1280").replace("a * (3680", "a * (1280").replace("a * 3680", "a * 1280")
    AL = {"__file__": str(HERE / "moulin_alone_costs.py"), "beyond": beyond, "RING": {M: squares(dict(n=17), on, M, f) + 2816 for M, f in ((3, 1), (5, 2))}, "BITS": {(M, x): sum(nonce(dict(n=17, row=r), on, M, f)) for M, f in ((3, 1), (5, 2)) for x, r in (("3", "3"), ("3s", "2s"))}}
    exec(src, AL)
    res = [[AL["alone"](M, f, T, slots, four, ["3", "3s"]) for four in (0, 1)] for _, M, f, T, slots in AL["SIZES"][:2]]
    got = [[min(AL["best"](x, r)["top"] for x in both[:1 + (r > 4)]) for r in (3.2, 4.2, 5)] for both in res]
    words = f"{on or 'none'}: 2 of 3 " + ", ".join("%.2f" % x for x in got[0]) + "; 3 of 5 " + ", ".join("%.2f" % x for x in got[1])
    check("control, " + words + ", printed 128 and 122, and 136 and 125, at 3.2 and 5", np.abs(np.array(got)[:, ::2] - ((128, 122), (136, 125))).max() < 0.55) if not on else print("   " + words, flush=True)

print("\n6. Serac by the model of serac_blocks_costs.py, at 3.2, 5, 7, 8 and 9 rounds: as printed | on rows in one block | with (D), (H) and (A), whose tables are not checked")
SB = {"__file__": str(HERE / "serac_blocks_costs.py"), "__name__": "blocks"}
with contextlib.redirect_stdout(io.StringIO()):
    exec((HERE / "serac_blocks_costs.py").read_text().split('\nprint("1. Controls')[0].replace("6 * nonces + 1", "SQ * nonces + 1"), SB)
plain, shared = SB["nonce"], gates(table(61, mpf(9), 4), **SHARE)[0]
print(f"   Serac's table on shared coins takes {shared:.1f} gates, in place of 91, or 76 on rows in one block")
for name, e, alone, sets in (("2 of 3 alone", (3, 1, 2), True, 3), ("3 sign", (3, 1, 3), False, 3), ("3 of 4", (4, 1, 3, 2), False, 4), ("3 of 5 alone", (5, 2, 3), True, 0), ("5 sign", (5, 2, 5), False, 0), ("7 sign", (7, 3, 7), False, 0), ("9 sign", (9, 4, 9), False, 0)):
    out = []
    for bits, SB["SQ"] in ((91 + 92 + 3.4, 6), (76 + 92 + 3.4, 6), (shared + lifts(17, 5, 1, sets) + 3.6, 1 + carries(5, sets, True)[1] if sets else 6)):      # SQ: squares that the check covers for a place
        SB["FIXED"].clear()
        SB["nonce"] = lambda *a, **k: (lambda x: dict(x, show=x["show"] * bits / 186.4))(plain(*a, **k))
        res = SB["sweep"](SB["Slots" if len(e) > 3 else "Seeds"](*e), alone)
        out.append(", ".join("%.0f" % y["kB"] if y else "-" for y in (SB["at"](res, r) for r in (3.2, 5, 7, 8, 9))))
    print(f"   {name} | " + " | ".join(out), flush=True)
sys.exit(1 if bad else 0)
