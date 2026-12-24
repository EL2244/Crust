#!/usr/bin/env python3
"""The levers of proofs/glaze-lasting-levers.md: products of two samples, constants by class, the program one block ahead, hashed tests, larger caps.
Run: python3 lasting_samples_levers.py   (from code/calc/variants; needs numpy, scipy and mpmath; about four minutes)

kB sent; kB received by one party for the first signature of a new set. Controls: with no lever the count returns the printed 236; 687 of the lasting pool,
the fit returns its cut of 57, each class fails a condition at the next cut, and the weights of a lane are tested on crossed units, with a rule that must fail.
Scripts that import this file count crosses from above.
"""
import random

import _lasting_fit as fitter
import _lasting_program as program
import _lasting_samples as sampled
import lasting_samples_prices as before
from lasting_late_prices import *

PROOF = before.LISTED, before.HANDED
# cap on slots, cap on signers, d_max, hashed projections, rows, cut, Gram bound in twentieths, nz, y, pm, g, beta_z, X_0, b_W, bits of an entry of z
FITTED = [
    (4096, 32, 6, 0, 47, 59, 27, (19, 43 * 2**45), (24, 5 * 2**60), (45, 197 * 2**114), (38, 253 * 2**97), 65 * 2**141, 107 * 2**63, 2**111, 74),
    (16384, 32, 4, 0, 57, 60, 24, (18, 75 * 2**42), (23, 39 * 2**57), (44, 43 * 2**116), (38, 183 * 2**96), 143 * 2**144, 145 * 2**64, 2**111, 76),
    (65536, 32, 3, 0, 67, 60, 22, (18, 99 * 2**40), (23, 37 * 2**57), (44, 33 * 2**116), (38, 183 * 2**96), 161 * 2**146, 225 * 2**64, 2**111, 77),
    (4096, 32, 6, 1, 70, 59, 28, (19, 43 * 2**45), (24, 181 * 2**55), (45, 181 * 2**114), (38, 253 * 2**97), 173 * 2**140, 207 * 2**62, 2**111, 74),
    (16384, 32, 4, 1, 85, 60, 25, (18, 75 * 2**42), (23, 5 * 2**60), (44, 165 * 2**114), (38, 183 * 2**96), 3 * 2**150, 35 * 2**66, 2**111, 76),
    (65536, 32, 3, 1, 99, 60, 23, (18, 99 * 2**40), (23, 19 * 2**58), (44, 2**121), (38, 183 * 2**96), 27 * 2**149, 219 * 2**64, 2**111, 77),
]
CLASSES = [dict(fitter.LATE, deg=256, rank=32, carries=True, slots=n, parties=s, dmax=d, L=math.lcm(*range(1, d + 1)), hashed=h, m=m, t=t, gram=(g, 20), nz=nz, y=y, pm=pm, Y=Y, b1=b1, X0=X0, bW=bW, zbits=z)
           for n, s, d, h, m, t, g, nz, y, pm, Y, b1, X0, bW, z in FITTED]
WIDE = dict(engine.ROWS["late 256"], slots=65536, t=56, gram=(22, 20), nz=(18, 185 * 2**42), y=(24, 73 * 2**58), pm=(44, 57 * 2**116), Y=(39, 245 * 2**99), b1=3 * 2**144, X0=133 * 2**62, bW=2**113, zbits=74)
bounds = lambda x: (-193.5 if x["hashed"] else -128.6, 0.003 / (2.5 * x["slots"]), -78)


def coin(n, points, tree, cross):
    """Sources, square masks, crossed pairs of the chain, and rounds of the program."""
    s, q = late.squares(n, points, tree)
    pairs = (up(n, 2) // 2 + n // 2 // 2 if tree else 2) * cross
    return s, q - pairs - cross * (9 if points == 128 else 6), pairs, max(squares.rounds(n, tree=tree) - cross, 3 - cross)


PLACED = False  # this script sets it; scripts that import layout() keep the upper count of crosses


@functools.cache
def crosses(c, pairs, points):
    """The products of two samples on which a unit has two sources, in the layout of specs/glaze-lasting-levers.md."""
    units = [(k, 0, 4 if points == 128 else 3) for k in range(c)] + [(c + k, 0, 3) for k in range(c)] + [(2 * c + z // 2, 2 * (z % 2), 2) for z in range(pairs * c)]
    return len({(at // 256, a + i, a + j) for at, a, n in units for j in range(n) for i in range(j)})


def layout(r, b, g, tree, cross, lanes):
    """Slots, samples, products, opened squares and openings. The upper count gives each four that holds bits 6 crosses, or 4 at 64 points, and each other four 2."""
    s, q, pairs, _ = coin(r.chain, r.comb, tree, cross)
    c = b * r.k
    slots = c * (s + q + 1) + 4 * b + g * lanes * (s + q + 1)
    full = up(2 * c, 256) * cross
    more = up(max(up(c * pairs, 2) - (256 * full - 2 * c), 0), 256) * cross
    samples = max(up(slots, 256), 4 * (full + more))
    crossed = crosses(c, pairs, r.comb) if cross and PLACED else (6 if r.comb == 128 else 4) * full + 2 * more
    return slots, samples, samples + crossed, c * s, c * (q + 1) + g * lanes


def tests(s, groups, lanes, m, hashed):
    """The early test on samples, and one Check."""
    more = (s - 1) * (sampled.sample("Q", 5) + sampled.counters("Q", 5) + 2 * 16.5) * (hashed > 0)
    return costs.add(sampled.upload(s, groups, lanes, m), sampled.early(s), (more, more)), sampled.check(s, lanes)[0]


def run(r, rule=0.99, samples=True, carries=False, cross=False, classes=False, sums=False, ahead=False, hashed=0, lanes=5, trees=(True,), cap=16384, only=None):
    listed, pair = PROOF if samples else (MERGED[0], 0)
    x = price(r, k=r.k, proof=listed + pair, up_call=(r.t - 2) * pair)
    blocks, key, s = x["attempts"] / r.k, (KEY_PROOF + 70) / x["size"], r.signers
    own = 1e3 * x["sent"] - x["attempts"] * (x["coins"][0] + key) - 48 * blocks, 1e3 * x["got"] - x["attempts"] * (x["coins"][1] + key * s) - 48 * s * blocks
    p, f, log, out = 1 - (1 - 1 / mean_block(r.level)) ** r.k, x["passes"], ceil(log2(s)), []
    for tree in trees:
        for g in range(1, 5):
            for b in range(1, 14):
                chance = signs(b, g, p, f)
                slots, c, prods, opened, openings = layout(r, b, g, tree, cross, lanes)
                if 256 * c > cap or only and b > only:
                    break
                if rule and chance < rule or only and b < only:
                    continue
                for row in [y for y in CLASSES if 256 * c <= y["slots"] <= cap and s <= y["parties"] and y["hashed"] == (hashed == 2)] if classes else [dict(engine.ROWS["late 256"] if 256 * c <= 16384 else WIDE, m=70 if hashed == 2 else 48)]:
                    n, bits, m = 256 * c, 132 - row["t"], row["m"]
                    a, q, _, rounds = coin(r.chain, r.comb, tree, cross)
                    paid = (1 + sum((1 - p * f) ** j for j in range(b - 1))) / b if ahead and rounds <= 4 else 1
                    whole = 256 * up(b * (r.k + 4), 256) if sums else 256 * c
                    parts = [(64, 64 * s), (n * bits / 8, (n * bits + whole * log + (n - whole) * log / s) / 8), (m * row["zbits"] / 8, m * (row["zbits"] + log) / 8), (5.5 * openings * paid,) * 2]
                    parts += [((2 - (hashed > 0)) * (192 + 32 * (s - 1)), (2 - (hashed > 0)) * (192 * s + 32 * (s - 1))), costs.listed(s, 48 * b + 96)]
                    if carries:
                        parts += [(32 * prods * (engine.bt(s) - 43) + 5.5 * opened * paid, 5.5 * opened * paid + 32 * prods * log / s)]
                    else:
                        parts += [(32 * prods * engine.bt(s), 5.5 * opened + 5.5 * (256 * prods - opened) / s)]
                    if samples:
                        t, check = tests(s, g, lanes, m, hashed)
                    else:
                        t = [sum(y[i] for y in engine.fields(s, 256, 0, 0, "late 256", 2 * lanes * g) if y[0] in ("corrections", "early test")) for i in (1, 2)]
                        check = engine.check_call(s, lanes, "late 256")[0]
                    each = [5.5 * lanes * (a + q) + check - 16.5 * y * (not samples) for y in (1, r.t - 1)]
                    cost = [u + e / f + w / (chance if rule is None else 1) for u, e, w in zip(own, each, costs.add(*parts, t))]
                    ready = 8 - hashed + rounds
                    mean = repeated(b, g, p, f, ready, 3, 3) if rule is None else ready + 3 * (blocks - 1) + 3 / f
                    out.append((cost, b, g, slots, mean, c, prods, row["t"], m, tree))
                if rule:
                    break
    return min(out, key=lambda y: sum(y[0])) if out else None


def false_carries(x, s, cut, draws=2):
    """Step 6 on integers at degree 256 for honest parties: false carries on squares and crosses."""
    rng, Q, cb, bad = random.Random(7), x["Q"], engine.bt(s) - 43, 0
    wide = lambda w: np.array([int(rng.gauss(0, 2 ** 40) * 2 ** 8) * int(w) // 2 ** 48 for _ in range(256)], object)
    mul = lambda u, v: (lambda c: c[:256] - np.append(c[256:], 0))(np.convolve(u, v))
    phase = lambda: wide(fitter.rows.width(x["nz"])) + np.array([rng.randrange(2 ** cut) - 2 ** (cut - 1) for _ in range(256)], object)
    for _ in range(draws):
        u, v = [phase() for _ in range(s)], [phase() for _ in range(s)]
        for w in (u, v):
            small_ = mul(sum(u), sum(w)) - sum(mul(y, z) for y, z in zip(u, w)) + sum(wide(fitter.rows.width(x["pm"])) for _ in range(s))
            X = [np.array([rng.randrange(Q) for _ in range(256)], object) for _ in range(s - 1)]
            X.append((small_ - sum(X)) % Q)
            bad += int(sum((2 * sum((y << cb) // Q for y in X) + s + 2 ** cb >> cb + 1) != (sum(X) - small_) // Q))
    return bad


def crossed_lane(units, rng, last=True, p=late.P, w=None):
    """Weights on units of sources with all products inside a unit. It returns the factors psi of the squares and the forms, with psi a^2 + g a a' = sum of w (form)^2."""
    out = []
    for size in units:
        g = {(i, j): rng.randrange(p) for i in range(size) for j in range(i + 1, size)}
        w, om, c = w or [rng.choice((1, 7)) for _ in range(size)], [rng.randrange(1, p) for _ in range(size)], {}
        for i in range(size):
            for j in range(i + 1, size):
                c[i, j] = (g[i, j] - 2 * last * sum(w[h] * c[h, i] * c[h, j] for h in range(i))) * pow(2 * w[i] * om[i], -1, p) % p
        psi = [(w[j] * om[j] ** 2 + sum(w[h] * c[h, j] ** 2 for h in range(j))) % p for j in range(size)]
        out.append((g, w, om, c, psi))
        w = None
    return out


def lane_holds(last):
    rng, p, ok = random.Random(2), late.P, True
    for _ in range(200):
        for g, w, om, c, psi in crossed_lane((4, 3, 2, 2), rng, last):
            a = [rng.randrange(p) for _ in w]
            left = sum(x * y * y for x, y in zip(psi, a)) + sum(v * a[i] * a[j] for (i, j), v in g.items())
            right = sum(w[i] * (om[i] * a[i] + sum(c[i, j] * a[j] for j in range(i + 1, len(w)))) ** 2 for i in range(len(w)))
            ok = ok and (left - right) % p == 0
    return ok


def lane_errs(p=13, runs=60000):
    """On a small field: the largest share of draws in which the weights on a fixed error of squares meet a fixed value."""
    rng, worst = random.Random(3), 0
    for e in ((1, 0, 0), (0, 0, 1), (1, 5, 0), (2, 3, 4)):
        seen = [0] * p
        for _ in range(runs // 4):
            seen[sum(x * y for x, y in zip(e, crossed_lane((3,), rng, p=p, w=[1, 7, 1])[0][4])) % p] += 1
        worst = max(worst, max(seen) / (runs // 4))
    return worst


def hint_norm(runs=3000):
    """The squared norm of the hints of all squares and products of four samples at one root, over that of u, for unit x."""
    rng, worst = np.random.default_rng(4), 0
    for i in range(runs):
        u = (rng.normal(size=4) + 1j * rng.normal(size=4)) * rng.random(4) ** (i % 7)
        rows = [[2 * u[j] * (k == j) for k in range(4)] for j in range(4)] + [[u[k] * (e == j) + u[j] * (e == k) for e in range(4)] for j in range(4) for k in range(j + 1, 4)]
        worst = max(worst, np.linalg.norm(np.array(rows), 2) ** 2 / np.linalg.norm(u) ** 2)
    return worst


def crossed_coin(n, points, tree, opened, known, now=None):
    """The coin of _lasting_program.py with each product of two sources read from a cross ("pr", i, j). It gives the forms by number, and the units."""
    P, H, mix, forms, count = late.P, program.HALF, program.mix, {}, [0]
    f = [H * program.inv(late.root(x)) % P for x in opened]
    bit = lambda i: {("s", i): f[i], None: H}
    cross = lambda i, j: {None: H * H % P, ("s", i): f[i] * H % P, ("s", j): f[j] * H % P, ("pr", i, j): f[i] * f[j] % P}

    def times(x, y, xx, yy):
        j, count[0] = count[0], count[0] + 1
        g = mix((1, x), (1, y), (-1, {("m", j): 1}))
        if g is None:
            return None
        forms[j] = g
        if now:
            now(j, g)
        return mix((H, {("m", j): 2 * known[j], ("sq", j): 1, None: known[j] ** 2}), (-H, xx), (-H, yy)) if j in known else None

    both, units = lambda x, y: times(x, y, x, y), []

    def prefixes(at, size):
        out = [bit(at + i) for i in range(size)]
        for i in range(1, size if tree else 2, 2):
            out[i] = cross(at + i - 1, at + i)
            units.append((at + i - 1, at + i))
        for d in range(1, (size - 1).bit_length()) if tree else ():
            out = [both(out[(i >> d << d) - 1], x) if i >> d & 1 else x for i, x in enumerate(out)]
        for i in range(size if tree else 2, size):
            out[i] = both(out[i - 1], out[i])
        return out

    def monomials(at, size):
        m = {0: {None: 1}, **{1 << i: bit(at + i) for i in range(size)}, **{1 << i | 1 << j: cross(at + i, at + j) for j in range(size) for i in range(j)}}
        units.append(tuple(range(at, at + size)))
        for s, (x, y) in {7: (3, 4), 11: (3, 8), 13: (5, 8), 14: (6, 8), 15: (5, 10)}.items():
            if s < 1 << size:
                m[s] = both(m[x], m[y])
        return m

    lo, hi = prefixes(0, up(n, 2)), prefixes(up(n, 2), n // 2)
    g = [i * program.LN2 for i in range(len(hi))] + [program.FAR - len(lo) * program.LN2]
    upper = lambda e: mix(*[(pow(g[i + 1], e, P) - pow(g[i], e, P), x) for i, x in enumerate(hi)])
    chain = mix(*[(program.LN2, x) for x in lo], (1, times(lo[-1], upper(1), lo[-1], upper(2))))
    low, top = monomials(n, 3), monomials(n + 3, 4 if points == 128 else 3)
    F = lambda e, i: mix(*[(c, top[s]) for s, c in enumerate(program.FORMS[points][e - 1][i])])
    total = mix((1, chain), (1, F(1, 0)), *[(1, times(low[i], F(1, i), low[i], F(2, i))) for i in range(1, 8)], (-1, {("u",): 1}))
    if total is not None:
        forms[count[0]] = total
        if now:
            now(count[0], total)
    return forms, units


def played_coin(n, points, tree, pair, rng, lie=None):
    """One coin in the clear. It gives whether u + Ehat = E, the masks, the rounds, and the gap of one lane less the weighted errors."""
    P, (s, q, _, _) = late.P, coin(n, points, tree, True)
    bits = [1 if i < pair[0] else 0 if i == pair[0] else rng.randrange(2) for i in range(n)] + [pair[1] >> i & 1 for i in range(s - n)]
    a = [(lambda x: x if b else P - x)(rng.randrange(1, P // 2)) for b in bits]
    v = {**{("m", j): rng.randrange(P) for j in range(q)}, ("u",): rng.randrange(P)}
    at = lambda f: sum(c * (1 if x is None else a[x[1]] if x[0] == "s" else a[x[1]] * a[x[2]] if x[0] == "pr" else v["m", x[1]] ** 2 if x[0] == "sq" else v[x]) for x, c in f.items()) % P
    opened, known, true = [x * x * (4 if lie == ("square", i) else 1) % P for i, x in enumerate(a)], {}, {}

    def now(j, f):
        true[j] = at(f)
        known[j] = (true[j] + (lie == j)) % P
    forms, units = crossed_coin(n, points, tree, opened, known, now)
    seen, rounds = {}, 0
    while len(seen) <= q:
        seen.update({j: known[j] for j in crossed_coin(n, points, tree, opened, seen)[0]})
        rounds += 1
    psi = [rng.randrange(P) for _ in range(q + 1)]
    factor = lambda x: sum(w * forms[j].get(x, 0) for j, w in enumerate(psi)) % P
    if sum(not late.residue(factor(("sq", j))) for j in range(q)) > q // 2:
        psi = [7 * w % P for w in psi]
    g = [factor(("sq", j)) for j in range(q)]
    fill = q // 2 - sum(not late.residue(x) for x in g)
    w, om, c, on = [7 if i < fill else 1 for i in range(s)], [rng.randrange(1, P) for _ in range(s)], {}, []
    mates = lambda j: next((u for u in units if j in u), (j,))
    for j in range(s):
        for i in mates(j):
            if i < j:
                c[i, j] = (factor(("pr", i, j)) - 2 * sum(w[h] * c[h, i] * c[h, j] for h in mates(j) if h < i)) * pow(2 * w[i] * om[i], -1, P) % P
        on.append((w[j] * om[j] ** 2 + sum(w[h] * c[h, j] ** 2 for h in mates(j) if h < j)) % P)
    squares_ = sum(w[i] * (om[i] * a[i] + sum(c[i, j] * a[j] for j in mates(i) if j > i)) ** 2 for i in range(s)) + sum(x * v["m", j] ** 2 for j, x in enumerate(g))
    linear = sum(x * (known[j] - at({y: z for y, z in forms[j].items() if y is None or y[0] not in ("sq", "pr")})) for j, x in enumerate(psi)) + sum(x * y for x, y in zip(on, opened))
    errors = sum(x * (known[j] - true[j]) for j, x in enumerate(psi)) + sum(x * (y - z * z) for x, y, z in zip(on, opened, a))
    return (v["u",] + known[q]) % P == program.value(n, points, *pair), len(forms) - 1, rounds - 1, (linear - squares_) % P, errors % P, 0 <= fill <= s


cell = lambda x: "none" if x is None else "%.0f; %.0f (%.1f)" % (x[0][0] / 1e3, x[0][1] / 1e3, x[4])
about = lambda x: "" if x is None else "%d blocks, %d groups, %d slots, %d samples, %d products, cut %d, %d rows%s" % (*x[1:4], *x[5:9], "" if x[9] else ", no tree")


if __name__ == "__main__":
    PLACED = True
    base, again = run(by[142], samples=False), fitter.fit(16384, 32, 6, 48, -132.6, 6e-10, False, (17, 32))
    ok = cell(base) == "236; 687 (16.9)" and again["t"] == 57 and all(cell(run(by[no])) == show(before.least(no)) for no in (142, 147, 214))
    print("controls: no lever and the hash-based proof %s (printed 236; 687 (16.9)); on samples %s, as lasting_samples_prices.py gives %s; the fit at the printed cap, rows and Decode returns the cut %d (printed 57)" % (cell(base), cell(run(by[142])), show(before.least(142)), again["t"]))
    print("1. Classes: cap, signers, d_max, L, rows, hashed | cut, bits of a slot | log2 error of the test | chance of a false coefficient | conditions that fail | at the next cut")
    for x in CLASSES:
        bad, nxt = fitter.failed(x, *bounds(x)), fitter.failed(dict(x, t=x["t"] + 1), *bounds(x))
        ok = ok and not bad and bool(nxt)
        print("%d, %d, %d, %d, %d, %d | %d, %d | %.1f | %.0e | %s | %s" % (x["slots"], x["parties"], x["dmax"], x["L"], x["m"], x["hashed"], x["t"], 132 - x["t"], fitter.early(x),
              max(fitter.slip(x, s) for s in range(5, x["parties"] + 1)), bad or "none", nxt[0] if nxt else "none"))
    played_ = [false_carries(x, s, x["t"]) for x in CLASSES[:3] for s in (17, 32)], false_carries(CLASSES[2], 32, 62)
    ok = ok and not any(played_[0]) and played_[1] > 0
    print("   step 6 on integers, false carries of 1,024 in classes A, B, C at 17 and 32 signers: %s; control, class C at the cut 62 and 32 signers: %d" % played_)
    print("   a smaller L at 4,096 slots: the cut %d at d_max 4 with 57 rows, and %d at d_max 2 with 83" % tuple(fitter.fit(4096, 32, d, m, -128.6, 0.003 / 10240)["t"] for d, m in ((4, 57), (2, 83))))
    wide = [[y[0] for y in fitter.rows.figures("", z) if not y[3]] for z in (WIDE, dict(engine.ROWS["late 256"], slots=65536))]
    ok = ok and not wide[0] and bool(wide[1])
    print("   the lasting pool as printed, at a cap of 65,536 and the cut 56: conditions that fail: %s; control, its printed constants at this cap: %s" % (wide[0] or "none", wide[1][0]))
    rng = np.random.default_rng(6)
    gram = [max(np.linalg.eigvalsh((lambda G: G @ G.T)(np.rint(rng.normal(0, 128, (x["m"], x["slots"])))))[-1] for _ in range(40 if x["slots"] == 4096 else 6)) / (x["slots"] * 128 ** 2) for x in CLASSES]
    room = min(131 - float(y[1]) for x in CLASSES + [WIDE, engine.ROWS["late 256"]] for y in fitter.rows.figures("", x) if "claim times" in y[0])
    ok = ok and all(g < x["gram"][0] / 20 - 0.02 for g, x in zip(gram, CLASSES)) and room > 7
    print("   largest eigenvalue of G G^T over n s^2 on samples: %s; least room of a lane under Q / 2: %.1f bits; the largest move by a carry of a sum: 2^%.1f" % (", ".join("%.3f" % g for g in gram), room, log2(31 * 10239)))
    more = 1.5 * 65536 * (46 * 2 ** -104.04 + 45 * 2 ** -104.62)
    worst = max(2.0 ** float(y[1]) for x in CLASSES + [engine.ROWS["late 256"], WIDE] for y in fitter.rows.figures("", x) if "iota" in y[0])
    ok = ok and worst + more < 2.0 ** -78
    print("   log2 of iota at the worst class, with the masks of crosses: %.2f" % log2(worst + more))
    holds, loose, errs, norm = lane_holds(True), lane_holds(False), lane_errs(), hint_norm()
    ok = ok and holds and not loose and 1.5 / 12 < errs < 2 / 12 + 0.015 and norm <= 4 + 1e-9
    print("2. Crosses: the forms of a lane give its weights: %s; control, with no recursion: %s; on 13 elements a lane errs with %.3f (bound %.3f); squared norm of the hints over that of u %.3f (bound 4)" % (holds, loose, errs, 2 / 12, norm))
    print("   chain, comb | sources, masks, crossed pairs of the chain, rounds: tree; tree and crosses; crosses with no tree | half of the masks under the sources")
    for n, c in ((8, 128), (11, 128), (13, 128), (16, 64), (18, 64), (22, 64)):
        print("   %d, %d | %s; %s; %s | %s" % (n, c, coin(n, c, True, False), coin(n, c, True, True), coin(n, c, False, True), all(coin(n, c, t, True)[1] // 2 <= coin(n, c, t, True)[0] for t in (0, 1))))
    rng = random.Random(5)
    for n, c, t in ((8, 128, 1), (13, 128, 1), (13, 128, 0), (22, 64, 1), (22, 64, 0)):
        runs = [played_coin(n, c, t, (k_, j), rng) for k_ in range(n + 1) for j in range(k_ % 4, c, 4)]
        lies = [played_coin(n, c, t, (3, 5), rng, x) for x in list(range(coin(n, c, t, True)[1] + 1)) + [("square", i) for i in range(n + 6)]]
        good = all(x[0] and x[1:3] == coin(n, c, t, True)[1::2] and x[3] == 0 and x[5] for x in runs) and all(x[3] == x[4] != 0 for x in lies)
        ok = ok and good
        print("   in the clear, chain %d, comb %d, tree %d: %d coins are true with %d masks in %d rounds and leave no gap, and %d false openings leave the weighted error: %s" % (n, c, t, len(runs), *runs[0][1:3], len(lies), good))
    steps = [("samples", {}), ("products by carries", dict(carries=True)), ("crosses", dict(cross=True)), ("classes", dict(classes=True)), ("carries of sums", dict(sums=True)),
             ("one block ahead", dict(ahead=True)), ("hashed weights", dict(hashed=1)), ("hashed projections", dict(hashed=2))]
    print("3. The levers one after another, chance 0.99: lever | rows 142, 143, 147, 145, 141, 211, 214 | pool on row 142 | row 142, pools repeated")
    k = {}
    for name, new in steps:
        k.update(new)
        print("%s | %s | %s | %s" % (name, " | ".join(cell(run(by[no], **k)) for no in (142, 143, 147, 145, 141, 211, 214)), about(run(by[142], **k)), cell(run(by[142], rule=None, **k))))
    print("   crosses with the printed products: %s" % cell(run(by[142], cross=True)))
    four_ = dict(samples=False, carries=True, cross=True, sums=True, ahead=True)
    print("   carries, crosses, sums and one block ahead on the lasting pool as printed, with the plain proof: %s" % " | ".join(cell(run(by[no], **four_)) for no in (142, 143, 147, 145, 141, 211, 214)))
    every = dict(carries=True, cross=True, classes=True, sums=True, ahead=True, hashed=1)
    four = run(by[142], lanes=4, **every)
    print("   classes alone save %.1f; %.1f kB, and four lanes %.1f; %.1f" % (*[(u - v) / 1e3 for u, v in zip(run(by[142], carries=True, cross=True)[0], run(by[142], carries=True, cross=True, classes=True)[0])],
          *[(u - v) / 1e3 for u, v in zip(run(by[142], **every)[0], four[0])]))
    from _unit_times import TIME
    print("4. Four lanes: %s; bits of work for 2^-193.5: %.1f on the first view, %.1f on the second at nine verifiers; core-seconds at the timed call of SHAKE256 (_unit_times.py): %.1f" % (
        cell(four), 193.5 + 4 * log2(2 / (late.P - 1)), 193.5 - 4 * log2(late.P) + log2(9), TIME["shake-shake256-call"] * (2 ** 22 + 2 ** 22)))
    print("5. Pools of b blocks that repeat, row 142, all levers with hashed weights: %s" % "; ".join("%d: %s" % (b, cell(run(by[142], rule=None, only=b, **every))) for b in (1, 2, 3, 4, 5)))
    print("6. ML-DSA-65: row, attempts in a block, cap | chance 0.99 | pools repeated, least bytes | with the tree, of one, two and three blocks | samples with no lever, tree: 0.99; repeated | the lasting pool as printed, repeated: least bytes; with the tree")
    for no, kb, cap in ((212, 79, 16384), (212, 79, 65536), (213, 306, 16384), (213, 306, 65536), (213, 250, 16384), (213, 250, 65536), (213, 125, 16384), (213, 125, 65536)):
        r, both_ = by[no]._replace(k=kb), dict(trees=(True, False), cap=cap)
        x = run(r, rule=None, **every, **both_)
        print("%d, %d, %d | %s | %s, %s | %s | %s | %s | %s; %s | %s | %s" % (no, kb, cap, cell(run(r, **every, **both_)), cell(x), about(x), *[cell(run(r, rule=None, only=b, cap=cap, **every)) for b in (1, 2, 3)],
              cell(run(r, cap=cap)), cell(run(r, rule=None, cap=cap)), cell(run(r, rule=None, samples=False, **both_)), cell(run(r, rule=None, samples=False, cap=cap))))
    for no in (212, 213):
        x = on_squares(no)
        r, (own, p, f, _, _), again = by[no], signing(no, False, False), []
        for b, t in ((b, t) for b in range(1, 9) for t in (True, False)):
            flags, _, y = squares.best(4 * up(b * r.k, 4), r.chain, r.comb, small.weights(r.signers), tree=t)
            whole = costs.add(small.session(r.signers, y), costs.listed(r.signers, 48 * b + KEY_PROOF + 70))
            again.append(([u + w / signs(b, b, p, f) for u, w in zip(own, whole)], b, repeated(b, b, p, f, 15 + squares.rounds(r.chain, flags, t), 3, 2), [u + w for u, w in zip(own, whole)], signs(b, b, p, f)))
        y, z_ = min(again), min(w for w in again if w[4] >= 0.99)
        print("   with or without the tree, at 0.99: %.2f; %.2f MB; the set-up on samples is repaid against the repeated pools after %d new sets of a party" % (
            *[w / 1e6 for w in min(w[3] for w in again if w[4] >= 0.99)], ceil(sampled.total(setup.Form(degree=256, rank=32, bits=132, **dict(setup.LATE, **({} if no == 213 else dict(parties=19, signers=13)))))[0] / (y[0][0] - run(r, rule=None, only=1, cap=65536, **every)[0][0]))))
        print("   the pool of squares on row %d: %.1f; %.1f MB (%.1f), or %.1f; %.1f (%.1f) in pools of %d blocks that repeat; signing alone %.0f; %.0f kB" % (
            no, x[0][0] / 1e6, x[0][1] / 1e6, x[1], y[0][0] / 1e6, y[0][1] / 1e6, y[2], y[1], *[z / 1e3 for z in signing(no, False, True)[0]]))
    sys.exit(0 if ok else 1)
