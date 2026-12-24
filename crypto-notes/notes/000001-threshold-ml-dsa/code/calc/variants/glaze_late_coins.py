#!/usr/bin/env python3
"""The figures of the late coins on the joined form. Part 1 draws the messages of a proof first and solves the coins of its block for a witness,
on the four layouts, with field values only, random weights in the relation and challenges drawn ahead. Part 2 counts the strings behind a dither. Part 3 prices tries, trials and masks, and sums the stops. Each part has controls that fail.
Run: python3 glaze_late_coins.py   (from code/calc/variants; needs numpy, scipy and mpmath; about two minutes)
"""
import random
from math import comb, exp, log2, pi, sqrt

import mpmath as mp

import glaze_joined_rows as joined

P, WIDTH, LOG_N = 16476570255361, 17, 14
failed = []
inv = lambda x: pow(x % P, P - 2, P)


def check(ok, text):
    print(("ok    " if ok else "FAIL  ") + text)
    failed.extend([] if ok else [text])


def weights(nodes, x):
    """Lagrange weights of the nodes at x."""
    out = []
    for i, a in enumerate(nodes):
        top = bottom = 1
        for j, b in enumerate(nodes):
            if i != j:
                top, bottom = top * (x - b) % P, bottom * (a - b) % P
        if bottom == 0:
            raise ZeroDivisionError
        out.append(top * inv(bottom) % P)
    return out


dot = lambda a, b: sum(x * y for x, y in zip(a, b)) % P
value = lambda c, x: sum(y * pow(x, i, P) for i, y in enumerate(c)) % P


def coefficients(nodes):
    """The matrix that turns values at the nodes into coefficients, by columns."""
    whole = [1]
    for a in nodes:
        whole = [(u - a * v) % P for u, v in zip([0] + whole, whole + [0])]
    out = []
    for a in nodes:
        q, carry = [0] * len(nodes), 0
        for i in range(len(nodes), 0, -1):
            carry = (whole[i] + carry * a) % P
            q[i - 1] = carry
        s = inv(value(q, a))
        out.append([x * s % P for x in q])
    return lambda v: [sum(v[j] * out[j][i] for j in range(len(v))) % P for i in range(len(nodes))]


def times(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] = (out[i + j] + x * y) % P
    return out


class Block:
    """The commitment and the proof as the crate forms them, on a relation with random weights."""

    def __init__(s, rows, layers, points, sums, positions, tests, kinds, rng):
        s.rows, s.layers, s.lp, s.rho, s.q, s.eta, s.kinds, s.rng = rows, layers, points, sums, positions, tests, kinds, rng
        s.layer, s.deg = WIDTH + points, 2 * (WIDTH + points - 1) + WIDTH - 1
        s.nu = 1 + rows + 4 * sums
        s.nc, s.down = -(-s.nu // layers), 4 * WIDTH + points - s.deg - 1
        s.nr, s.small = layers * s.layer, lambda n: list(range(1, n + 1))
        s.row, s.places, s.lvcs = coefficients(s.small(s.layer)), coefficients(s.small(WIDTH)), coefficients(s.small(s.nc + s.q))
        r = s.draw = lambda n: [rng.randrange(P) for _ in range(n)]
        s.lin, s.quad = [r(rows * WIDTH) for _ in range(sums)], [r(rows * WIDTH) for _ in range(sums)]
        s.gamma = [r(s.nr) for _ in range(tests)]
        s.points = [rng.randrange(2 ** 20, P) for _ in range(points)]
        w = pow(7, (P - 1) >> LOG_N, P)
        s.at = [pow(7, 1000003, P) * pow(w, p, P) % P for p in rng.sample(range(2 ** LOG_N), positions)]

    def targets(s, w):
        """At a bit place the linear weight falls on the bit, and u^2 = u adds nothing."""
        return [sum(l * x + (q * x * x if k != "b" else 0) for l, q, x, k in zip(s.lin[t], s.quad[t], w, s.kinds)) % P for t in range(s.rho)]

    def known(s, t, sent, rows):
        """The polynomial of combination t less its mask, and what the sent bits take from the target."""
        lin = [(l * (1 - 2 * d) - q) % P if k == "b" else l for l, q, d, k in zip(s.lin[t], s.quad[t], sent, s.kinds)]
        acc = [0] * (s.deg + 1)
        for r in range(s.rows):
            cut = slice(r * WIDTH, (r + 1) * WIDTH)
            for part in (times(s.places(lin[cut]), rows[r]), times(s.places(s.quad[t][cut]), times(rows[r], rows[r]))):
                acc = [(a + b) % P for a, b in zip(acc, part + [0] * (s.deg + 1 - len(part)))]
        return acc, sum(l * d for l, d, k in zip(s.lin[t], sent, s.kinds) if k == "b") % P

    def witness_rows(s, committed, sent):
        off = [d if k == "m" else 0 for d, k in zip(sent, s.kinds)]
        return [[(a + b) % P for a, b in zip(committed[r], s.row(off[r * WIDTH:(r + 1) * WIDTH] + [0] * s.lp))] for r in range(s.rows)]

    def matrix(s, c, committed, masks):
        cols = [c["blind"]] + committed
        for m, x in zip(masks, c["split"]):
            four = [m[i * WIDTH:(i + 1) * WIDTH] + [0] * s.lp for i in range(3)] + [[0] * s.down + m[3 * WIDTH:]]
            for j in range(1, 4):
                for i in range(s.lp):
                    four[j - 1][WIDTH + i] = (four[j - 1][WIDTH + i] + x[j - 1][i]) % P
                    four[j][i + (s.down if j == 3 else 0)] = (four[j][i + (s.down if j == 3 else 0)] - x[j - 1][i]) % P
            cols += four
        return cols + [[0] * s.layer] * (s.layers * s.nc - s.nu)

    def prove(s, c, w):
        """The prover's messages and the opened leaves, from the coins."""
        sent = [0 if k == "p" else (x - u) % P if k == "m" else x ^ u for x, u, k in zip(w, c["held"], s.kinds)]
        committed = [s.row(c["held"][r * WIDTH:(r + 1) * WIDTH] + c["extra"][r]) for r in range(s.rows)]
        masks = [[(m[0] - sum(value(m, x) for x in s.small(WIDTH)) * inv(WIDTH)) % P] + m[1:] for m in c["mask"]]
        cols, rows = s.matrix(c, committed, masks), s.witness_rows(committed, sent)
        polys = [s.lvcs([cols[i // s.layer * s.nc + g][i % s.layer] for g in range(s.nc)] + c["more"][i]) for i in range(s.nr)]
        test = [[(m + sum(g * p[j] for g, p in zip(gam, polys))) % P for j, m in enumerate(mask)] for gam, mask in zip(s.gamma, c["test"])]
        q = [[(a + b) % P for a, b in zip(s.known(t, sent, rows)[0], masks[t])][1:] for t in range(s.rho)]
        v = [[value(cols[g], e) for g in range(s.nu)] for e in s.points]
        bar = [[[value([c["more"][k * s.layer + r][t] for r in range(s.layer)], e) for t in range(s.q)] for k in range(s.layers)] for e in s.points]
        return dict(test=test, sent=sent, q=q, v=v, bar=bar, leaves=[[value(p, x) for p in polys + c["test"]] for x in s.at])

    def simulate(s, targets):
        """Uniform messages, and the values that the verifier derives from them. It reads no witness."""
        m = dict(test=[s.draw(s.nc + s.q) for _ in range(s.eta)], sent=[0 if k == "p" or k == "s" else s.draw(1)[0] if k == "m" else s.rng.randrange(2) for k in s.kinds],
                 q=[s.draw(s.deg) for _ in range(s.rho)], v=[s.draw(s.nu) for _ in s.points],
                 bar=[[s.draw(s.q) for _ in range(s.layers)] for _ in s.points], leaves=[])
        off, nodes = [d if k == "m" else 0 for d, k in zip(m["sent"], s.kinds)], s.small(s.nc + s.q)
        for i, e in enumerate(s.points):
            wide, narrow = weights(s.small(s.layer), e), weights(s.small(WIDTH), e)
            rows = [(m["v"][i][1 + r] + dot(off[r * WIDTH:(r + 1) * WIDTH], wide)) % P for r in range(s.rows)]
            for t in range(s.rho):
                lin = [(l * (1 - 2 * d) - q) % P if k == "b" else l for l, q, d, k in zip(s.lin[t], s.quad[t], m["sent"], s.kinds)]
                goal = targets[t] - sum(l * d for l, d, k in zip(s.lin[t], m["sent"], s.kinds) if k == "b")
                whole = [(goal - sum(value([0] + m["q"][t], x) for x in s.small(WIDTH))) * inv(WIDTH) % P] + m["q"][t]
                left = sum(dot(lin[r * WIDTH:], narrow) * rows[r] + dot(s.quad[t][r * WIDTH:], narrow) * rows[r] ** 2 for r in range(s.rows))
                at, step = 1 + s.rows + 4 * t, pow(e, WIDTH, P)
                rest = (m["v"][i][at + 1] + m["v"][i][at + 2] * step) * step + m["v"][i][at + 3] * step ** 3 * inv(pow(e, s.down, P))
                m["v"][i][at] = (value(whole, e) - left - rest) % P
        low = coefficients(s.points)
        for x in s.at:
            w, leaf = weights(nodes, x), []
            for k in range(s.layers):
                top = s.draw(WIDTH)
                line = lambda i: (m["v"][i] + [0] * s.layers)[k * s.nc:(k + 1) * s.nc] + m["bar"][i][k]
                leaf += top + low([(dot(w, line(i)) - value(top, e)) * inv(pow(e, WIDTH, P)) % P for i, e in enumerate(s.points)])
            m["leaves"].append(leaf + [(value(t, x) - dot(g, leaf)) % P for t, g in zip(m["test"], s.gamma)])
        return m

    def solve(s, m, w):
        """Coins that give these messages on this witness, and how many field values stayed free."""
        c, free, low = {}, 0, coefficients(s.points)
        c["held"] = [x if k == "p" or k == "s" else (x - d) % P if k == "m" else x ^ d for x, d, k in zip(w, m["sent"], s.kinds)]
        free += s.kinds.count("s")
        onto = [weights(s.small(WIDTH) + s.points, x) for x in range(WIDTH + 1, s.layer + 1)]
        c["extra"] = [[dot(o, c["held"][r * WIDTH:(r + 1) * WIDTH] + [v[1 + r] for v in m["v"]]) for o in onto] for r in range(s.rows)]
        top = s.draw(WIDTH)
        c["blind"] = low([(v[0] - value([0] * s.lp + top, e)) % P for v, e in zip(m["v"], s.points)]) + top
        committed = [s.row(c["held"][r * WIDTH:(r + 1) * WIDTH] + c["extra"][r]) for r in range(s.rows)]
        rows = s.witness_rows(committed, m["sent"])
        c["mask"] = [s.draw(1) + [(a - b) % P for a, b in zip(m["q"][t], s.known(t, m["sent"], rows)[0][1:])] for t in range(s.rho)]
        free += WIDTH + s.rho
        masks = [[(x[0] - sum(value(x, y) for y in s.small(WIDTH)) * inv(WIDTH)) % P] + x[1:] for x in c["mask"]]
        c["split"] = []
        for t, x in enumerate(masks):
            at, part = 1 + s.rows + 4 * t, lambda j, e: value(x[j * WIDTH:(j + 1) * WIDTH if j < 3 else None], e)
            third = [(part(3, e) - v[at + 3] * inv(pow(e, s.down, P))) % P for v, e in zip(m["v"], s.points)]
            second = [(part(2, e) + pow(e, WIDTH, P) * y - v[at + 2]) % P for v, e, y in zip(m["v"], s.points, third)]
            first = [(part(1, e) + pow(e, WIDTH, P) * y - v[at + 1]) % P for v, e, y in zip(m["v"], s.points, second)]
            c["split"].append([low(first), low(second), low(third)])
        cols, c["more"] = s.matrix(c, committed, masks), [None] * s.nr
        onto = [weights(s.small(s.nc) + s.at, x) for x in range(s.nc + 1, s.nc + s.q + 1)]
        for k in range(s.layers):
            for r in range(WIDTH):
                i = k * s.layer + r
                c["more"][i] = [dot(o, [cols[k * s.nc + g][r] for g in range(s.nc)] + [leaf[i] for leaf in m["leaves"]]) for o in onto]
            last = [low([(b[k][t] - value([c["more"][k * s.layer + r][t] for r in range(WIDTH)], e)) * inv(pow(e, WIDTH, P)) % P for b, e in zip(m["bar"], s.points)]) for t in range(s.q)]
            for j in range(s.lp):
                c["more"][k * s.layer + WIDTH + j] = [y[j] for y in last]
        polys = [s.lvcs([cols[i // s.layer * s.nc + g][i % s.layer] for g in range(s.nc)] + c["more"][i]) for i in range(s.nr)]
        c["test"] = [[(a - sum(g * p[j] for g, p in zip(gam, polys))) % P for j, a in enumerate(t)] for gam, t in zip(s.gamma, m["test"])]
        return c, free

    def counts(s):
        coins = s.kinds.count("m") + s.kinds.count("s") + s.layer + s.rows * s.lp + s.rho * (s.deg + 1 + 3 * s.lp) + s.nr * s.q + s.eta * (s.nc + s.q)
        sent = s.kinds.count("m") + s.eta * (s.nc + s.q) + s.rho * s.deg + s.lp * (s.nu - s.rho + s.layers * s.q) + s.q * s.layers * WIDTH
        return coins, sent


def witness(b, rng):
    return [rng.randrange(2) if k in "bk" else rng.randrange(P) for k in b.kinds]


def normal_count(lo, hi):
    """Strings of 191 bits, kept ones only, whose exact normal value lies in [lo, hi), for 0 < lo."""
    tail = lambda z: mp.erfc(z / mp.sqrt(2)) / 2 * mp.mpf(2) ** 192
    return max(mp.mpf(0), tail(lo) - max(tail(hi), mp.mpf(2) ** 96))


if __name__ == "__main__":
    print("1. Messages first, then the coins of the block: field values among the coins, among the messages, and left free")
    rng, apart = random.Random(1), random.Random(2)
    for name, rows, layers, lp, rho, q, eta, y in (("a block at 192", 49, 2, 5, 5, 21, 17, 70), ("the key block at 192", 76, 3, 5, 5, 21, 17, 0),
                                                   ("a block at 228", 49, 2, 6, 6, 26, 19, 82), ("the key block at 228", 76, 3, 6, 6, 26, 19, 0)):
        kinds = "p" * 132 + "m" * (400 + y) + "b" * 215 if y else "p" * 1290
        b = Block(rows, layers, lp, rho, q, eta, kinds + "s" * (rows * WIDTH - len(kinds)), rng)
        for t in range(rho):  # no constraint reads a spare place
            b.lin[t] = [0 if k == "s" else x for x, k in zip(b.lin[t], b.kinds)]
            b.quad[t] = [0 if k == "s" else x for x, k in zip(b.quad[t], b.kinds)]
        w = witness(b, rng)
        m = b.simulate(b.targets(w))
        c, free = b.solve(m, w)
        coins, sent = b.counts()
        false = w[:200] + [(w[200] + 1) % P] + w[201:]
        first, b.points = b.points, [apart.randrange(2 ** 20, P) for _ in range(lp)]
        other = b.simulate(b.targets(w))
        second, b.points = b.points, first
        missed, state = b.prove(b.solve(m, false)[0], false) != m, rng.getstate()
        spare = [apart.randrange(P) if k == "s" else x for x, k in zip(w, b.kinds)]
        again = b.solve(m, spare)[0]
        b.points = second
        twice = b.solve(other, w)[0]
        holds, b.points = b.prove(twice, w) == other, first
        rng.setstate(state)
        fixed = lambda x: x["extra"][:len(kinds) // WIDTH]  # the random values of the rows with no spare place
        check(b.prove(c, w) == m == b.prove(again, spare) and again["blind"] != c["blind"] and coins - sent == free and missed and holds and fixed(again) == fixed(c) != fixed(twice),
              "%s: %d, %d, %d; the prover returns all messages, derived values and opened leaves, for two draws of the free values; controls, a false witness misses, and a second proof"
              " at other points needs other random values of rows, which no free value moves" % (name, coins, sent, free))
    b.points[0] = 3
    try:
        b.solve(m, w)
        singular = False
    except ZeroDivisionError:
        singular = True
    check(singular, "control, a point among the places leaves the random values of a row unsolved")

    print("2. The strings behind a dither")
    mp.mp.prec = 400
    unit = mp.log(2) / (3 * mp.mpf(2) ** 37) * 2 ** 14
    err = mp.mpf(2) ** -78 + unit * mp.mpf(2) ** -56
    cut = mp.findroot(lambda z: mp.log(mp.erfc(z / mp.sqrt(2)) / 2) + 96 * mp.log(2), 11.2)
    share = lambda lo, hi: normal_count(lo + err, hi - err) / normal_count(lo - err, hi + err)
    inside = min(share(z, z + unit) for z in (mp.mpf("0.001"), 1, 6, cut - unit))
    short = normal_count(cut - 4.001 * err, cut + 1)
    check(inside > 1 - 2.0 ** -50 and share(cut - 3.001 * err, cut + unit) > 0.5 > share(cut - 2 * err, cut + unit) and short < 2 ** 24 and 2 * short / 2 ** 192 < 2.0 ** -167,
          "a cell spans 2^%.2f, the program errs by 2^%.2f, the cut lies at %.3f; inside it a try fails with chance 2^%.1f; a share under one half needs a cell that ends within"
          " 3.001 errors of the cut, which holds 2^%.1f strings and has chance 2^%.1f; control, at 2 errors the share is %.2f"
          % (mp.log(unit, 2), mp.log(err, 2), cut, mp.log(1 - inside, 2), mp.log(short, 2), mp.log(2 * short, 2) - 192, share(cut - 2 * err, cut + unit)))

    print("3. Prices at order 2^14, and stops")
    env, a0 = joined.centred.S[3], 2 ** 14
    table, p0, worst = [env["floors"][abs(y)] for y in range(-224, 225)], mp.exp(mp.mpf(-7) / 16), 0
    for f in [-2 ** 63, -1, 0, 2 ** 63 - 1] + [rng.randrange(-2 ** 63, 2 ** 63) for _ in range(60)]:
        kept = sum(t * (env["chebyshev"](env["KEEP"], (2 * y * f - env["fmul"](f, f)) << 40) >> 48) for y, t in zip(range(-224, 225), table))
        worst = max(worst, abs(mp.mpf(kept) / mp.mpf(2) ** 192 / p0 - 1))
    delta, lack = env["delta_keep"], float(env["missing"])
    loop = lambda d: (a0 - 0.5) / (a0 - 1) * 1.001 * (a0 * d * d / float(1 - p0) + 2 * lack / float(p0))
    check(worst < delta and loop(delta) < env["d_round"] < loop(4 * delta), "a try of the rounding is kept within 2^%.2f of exp(-7/16) (seen 2^%.2f); value and count of tries cost 2^%.2f, under the 2^%.2f"
          " allowed for rounding; control, a coin of 62 bits 2^%.2f" % (log2(delta), mp.log(worst, 2), log2(loop(delta)), log2(env["d_round"]), log2(loop(4 * delta))))
    for level, m, big, digest in ((192, 70, 6.5, 384), (228, 82, 7.5, 512)):
        x = joined.test(m, 32, 60, big, 6)
        one = 2.0 ** -95 * 1.0001 + env["d_round"] + env["shifts"](0, x["sigma"] * 2.0 ** -78 + 2.0 ** -64)[1] + env["D_CONV"]
        trial, mass = m * one + 2.0 ** -88, -m * log2(x["sigma"] * sqrt(2 * pi))
        dz = 2.0 ** x["clip"] / (big - x["kept"]) + trial
        check(trial <= 2.0 ** -87.2 and mass + 2 + 92 < -1500 and 2 * big / x["kept"] < 17.2, "level %d: programs of a trial 2^%.2f, clip 2^%.2f, d_z 2^%.2f, 2 M / p_b %.2f, their product 2^%.2f; a value of y has mass 2^%.0f"
              % (level, log2(trial), x["clip"], log2(dz), 2 * big / x["kept"], log2(dz * 2 * big / x["kept"]), mass))
    mask = lambda bits: 2 ** 13 * ((2 ** 20 - 3) / 2.0 ** bits) ** 2 / 4 * 1.001
    label = comb(25, 2) * 1792 * 2.0 ** -107
    check(mask(80) < 2.0 ** -107 < mask(64) and label < 2.0 ** -87.9, "a mask of 80 bits modulo p' costs 2^%.1f a value, and a label at most 2^%.2f at 25 signers; control, 64 bits 2^%.1f" % (log2(mask(80)), log2(label), log2(mask(64))))
    most = lambda salt: max(2.0 ** -256, 2.0 ** (80 - salt), 2.0 ** (80 - 512), float(mp.mpf(P) ** -17))
    check(most(512) == 2.0 ** -256 and most(256) > 2.0 ** -192, "beside the toss a query meets a hidden string with chance 2^%.0f at counts of 2^80; control, radius salts of 32 bytes 2^%.0f" % (log2(most(512)), log2(most(256))))
    lb = lambda n, k: float(mp.log(mp.binomial(n, k), 2))
    for level, d0, lp, q, eta, short, goal in ((192, (55, 53), 5, 21, 17, joined.test(70, 32, 60, 6.5, 6)["error"], -192.7), (228, (62, 59), 6, 26, 19, joined.test(82, 32, 60, 7.5, 6)["error"], -229.7)):
        rows = lambda d, q: [lb(2 ** 14, d + 2) - eta * log2(P), -lp * log2(P), -8 + lb(48 + 2 * lp, lp) - lb(P - 2 ** 20, lp), -14 + lb(d, q) - lb(2 ** 14, q)]
        total = lambda x: log2(sum(2.0 ** e for e in x))
        check(max(total(rows(d0[0], q) + [short]), total(rows(d0[1], q))) < goal < total(rows(d0[0] - 1, q - 1)), "level %d, a false proof per query: a block %s, sum %.2f; the key block %.2f; control, one position fewer %.1f"
              % (level, " ".join("%.1f" % e for e in rows(d0[0], q) + [short]), total(rows(d0[0], q) + [short]), total(rows(d0[1], q)), total(rows(d0[0] - 1, q - 1))))
    s1, s2 = max((sqrt(r.variances[0] / r.variances[1]), r.no) for r in joined.ROWS + joined.NARROWER)
    check(256 / s1 ** 2 * 0.999 > 6.45 ** 2 / (2 * pi), "n_0 given the nonce has covariance above %.1f (row %d, where sigma_1 / sigma_2 = %.2f), over the %.1f of smoothing" % (256 / s1 ** 2 * 0.999, s2, s1, 6.45 ** 2 / (2 * pi)))
    print("FAILED: %d" % len(failed) if failed else "all checks hold")
