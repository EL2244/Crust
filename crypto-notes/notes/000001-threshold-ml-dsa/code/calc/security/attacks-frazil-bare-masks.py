"""Frazil in three rounds with no pad on Mask: what two coins show of the key (proofs/frazil.md, Table 4).

Run:  python3 attacks-frazil-bare-masks.py   (about three minutes on four cores)

Left out: the pad on the term of Mask. Among four holders one cheats. A bare term fixes T(c) + r with the point of the cheater, so two coins on one attempt and kit show T(c) - T(c').
This difference splits into <cc* - c'c'*, Gamma>, which has no term in Gamma_0, and <c - c', u>.
Part 1: the two honest signers hear different coins. The list then ends, and <c - c', u> has the variance v1 <dd*, Gamma> for d = c - c', so its spread estimates Gamma_0. Part 2 measures the error of this estimate.
Part 3: the true list runs to a release, and the honest holder outside it masks the same items alone, on a false coin and on an approval of its own. So <c - c', u> shows on a released nonce,
which is a noisy linear equation on the key. Part 4 solves these by least squares.
Parts 1 and 3 run on the parties of ../variants/_moulin_tables_points.py, with three signers, panels of three and ideal batches. Parts 2 and 4 run on values, by _frazil_values.py. The controls of parts 1 and 3 keep the pad, less what the cheater knows of it, and that of part 4 has uniform values.
"""
from _frazil_values import *

globals().update({k: v for k, v in vars(importlib.import_module("_moulin_tables_points")).items() if not k.startswith("_") and k != "weight"})
bad, KEY = [], Key(np.random.default_rng(82))


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


class Bare(Party):
    def term(s, L, use, i, wire, count=0, m=0):
        return np.zeros(count, np.int64) if use == "mask" and "pad of Mask" in s.W.drop else super().term(L, use, i, wire, count, m)


def heard(W, c, R, j, kappa):
    """Holder j masks the 16 positions on this coin. Gives the picks, and the numbers that its terms and the points of holder 1 fix."""
    C, me, sent = W.C, W.p[1], W.p[j].step(R["coin"], kappa, 16)["mask"]
    picks = {i: KEY.pick(R["mu"], c.held[a]["w"], H(kappa, R["d1"], i)) for i, (a, _) in enumerate(R["pos"])}
    shared = lambda i: 0 if "pad of Mask" in W.drop else int(res(me.pair[j], (("mask", H(R["d1"], kappa, 16), i, 0), 1, j), 1, C.P)[0])
    point = [(x + shared(i)) * pow(lagrange(j, R["S"], C.P), -1, C.P) for i, x in enumerate(sent)]
    own = [me.number(dict(pos=R["pos"], pick=picks), i, C.P) for i in range(16)]
    return picks, [(lagrange(j, (1, j), C.P) * x + lagrange(1, (1, j), C.P) * y) % C.P for x, y in zip(point, own)]


def parts(W, R, one, two):
    """For each position the attempt, the differences of challenges and of weights, and what the difference of the numbers reads as."""
    C, me, m, out = W.C, W.p[1], 2 ** W.C.n, []
    error = lambda x: m * scaled(x, m, C.P, m // 2 + 0 * x).astype(object) - C.P * x.astype(object)
    for i, (a, _) in enumerate(R["pos"]):
        d, gap = one[0][i][3] - two[0][i][3], (one[1][i] - two[1][i]) % C.P
        known = error(me.items[a]["eu"]) + sum(error(res(k, ("r", a), 256, m)) for k in me.seeds.values())
        y = int(m * gap - d.astype(object) @ known) % C.P
        left = lambda k: abs((y + k * C.P + m * C.g // 2) % (m * C.g) - m * C.g // 2)
        G = round((y + min(range(-24, 24), key=left) * C.P) / (m * C.g))
        out.append((a, d, one[0][i][4] - two[0][i][4], G, (round((gap - C.g * G) % C.P * m / C.P) + m // 2) % m - m // 2))
    return out


def group(seed, drop):
    W = World(3, 4, 1, 3, {1}, seed, drop, KEY)
    for p in W.p.values():
        p.__class__ = Bare
        p.approved |= {b"m%d" % i for i in range(8)}
    return W, Coordinator(W)


def conj(d): return np.concatenate([d[:1], -d[:0:-1]])
def judge(W, seen): return [U == d @ KEY.u(W.truth[a]["x"]) for a, d, _, _, U in seen]


def lists(drop):
    """Eight lists. Gives the right values of both kinds, the right entries of Gamma after its first, and the estimate of Gamma_0."""
    (W, c), seen = group(5, drop), []
    for n in range(8):
        R = c.start((1, 2, 3), b"m%d" % n, c.prepare(16))
        seen += parts(W, R, heard(W, c, R, 2, R["kappa"]), heard(W, c, R, 3, [R["kappa"][0] ^ 1, R["kappa"][1]]))
    gam = np.rint(np.linalg.lstsq(np.array([x[2][1:] for x in seen], float), np.array([x[3] for x in seen], float), rcond=None)[0])
    auto = np.array([times(d, conj(d))[:128] for _, d, *_ in seen])
    first = sum(x[4] ** 2 / W.C.var - 2 * w[1:] @ gam for x, w in zip(seen, auto)) / auto[:, 0].sum()
    return (sum(G == w @ KEY.gam for _, _, w, G, _ in seen), sum(judge(W, seen)), int((gam == KEY.gam[1:]).sum())), first / KEY.gam[0] - 1


def absent(drop):
    """Four lists that run to a release. Gives the right values <c - c', u> on all positions and on the released nonces."""
    (W, c), every, hits = group(11, drop), 0, 0
    for n in range(4):
        pos = c.prepare(16)
        alone, R = c.start((1, 2, 4), b"m%d" % n, pos, only=(4,)), c.start((1, 2, 3), b"m%d" % n, pos)
        c.step(R, 16), c.step(R, 0)
        hit = next(i for i in range(16) if c.open(R, i))
        right = judge(W, parts(W, R, ({i: c.pick(R, i) for i in range(16)}, R["D"]), heard(W, c, alone, 4, [1, 7])))
        every, hits = every + sum(right), hits + right[hit]
    return every, hits


@njit
def equations(s, shown, key, tab, coin, test, sizes, dev, rows, right):
    """One equation for each release: <c - c', u> against the estimate of the nonce."""
    level, G, primes, inv, last, low, k0 = test
    x, nu, other, at, sign, auto = np.zeros(2816, np.int16), np.zeros(2816, np.int16), np.zeros(2816, np.int16), np.zeros(98, np.int64), np.zeros(98, np.int32), np.zeros(128, np.int64)
    e, guess, wide, n, tried = np.zeros(2816), np.zeros(2816), np.zeros((11, 768)), 0, 0
    while n < len(right):
        tried += 1
        nonce(s, tab[0], tab[1], x)
        admitted(s, at[:49], sign[:49], auto)
        turn(at[:49], sign[:49], key, nu, False)
        o, lo, hi = kit(s, coin[0], coin[1], coin[2], coin[3], G)
        if bit(o, hi, index(number(x, nu) / sizes[0] + weight(nu) / sizes[1] + (o - lo) / 2.0 ** 22, level, G, primes, inv, last), low, G, k0):
            admitted(s, at[49:], sign[49:], auto)
            sign[49:] *= -1
            turn(at, sign, key, other, False)
            released(s, x, nu, dev[tried % len(dev)], sizes[2:], e, guess)
            unroll(guess, wide)
            turn(at, sign, wide, rows[n, :2816], True)
            c = np.zeros(256)
            c[at[:49]] = sign[:49]
            rows[n, 2816], right[n] = (c[at] * sign).sum(), number(x, other) if shown else (unit(s) - .5) * sizes[0]
            n += 1


def batch(a):
    shown, i, count = a
    C, rows, right = Consts(3, 1, 2, 3, 4, 11), np.zeros((count, 2817)), np.zeros(count)
    equations(state("absent", shown, i), shown, unrolled(KEY.s, np.int16), tables(C), coins(C), test(C), np.array([2.0 ** C.n, 2.0 * C.k1 * Q, C.d1, C.d2, *C.vars]), deviations(C, 4, 1), rows, right)
    return count, rows.T @ rows, rows.T @ right


@njit
def estimates(s, stops, key, tab, gam, var):
    """The estimate of Gamma_0 after each number of positions in stops, given the other entries of Gamma."""
    x, nu, at, sign, auto = np.zeros(2816, np.int16), np.zeros(2816, np.int16), np.zeros(98, np.int64), np.zeros(98, np.int32), np.zeros(128, np.int64)
    out, top, size, k = np.zeros(len(stops)), 0.0, 0, 0
    for n in range(1, stops[-1] + 1):
        admitted(s, at[:49], sign[:49], auto)
        admitted(s, at[49:], sign[49:], auto)
        sign[49:] *= -1
        turn(at, sign, key, nu, False)
        nonce(s, tab[0], tab[1], x)
        top += number(x, nu) ** 2 / var
        size += 98
        for i in range(98):
            for j in range(i):
                d = abs(at[i] - at[j])
                if d == 0:
                    size += 2 * sign[i] * sign[j]
                elif d != 128:
                    top -= 2 * sign[i] * sign[j] * (gam[d] if d < 128 else -gam[256 - d])
        if n == stops[k]:
            out[k], k = top / size, k + 1
    return out


STOPS, ROW = np.array([2 ** 7, 2 ** 9, 2 ** 11, 2 ** 13, 2 ** 15]), Consts(3, 1, 3, 3, 4)
def job(i): return estimates(state("spread", i), STOPS, unrolled(KEY.s, np.int16), tables(ROW), KEY.gam, ROW.var)


def prior():
    """The deviation of Gamma_0 over keys that pass the key test."""
    rng, out = np.random.default_rng(4), []
    while len(out) < 4000:
        s = rng.integers(-4, 5, 2816)
        gam = (star(s[:1280], s[:1280]) + WG * star(s[1280:], s[1280:]))[:128]
        out += [gam[0]] if gam[0] <= CAPS[0] and (gam[1:] ** 2).sum() <= CAPS[1] else []
    return np.std(out)


estimates(state(0), STOPS[:1], unrolled(KEY.s, np.int16), tables(ROW), KEY.gam, ROW.var), batch((True, 0, 1))
(a, off), (b, _) = spread(lists, [("pad of Mask",), ()])
print("1. Eight lists of 16 on two coins: the play | with the pad")
check(f"values <cc* - c'c'*, Gamma> that are right, of 128: {a[0]} | {b[0]}", a[0] == 128 and b[0] == 0)
check(f"entries Gamma_1 to Gamma_127 that are right: {a[2]} | {b[2]}", a[2] == 127 and b[2] == 0)
check(f"values <c - c', u> that are right, of 128: {a[1]} | {b[1]}; their spread misses Gamma_0 = {KEY.gam[0]} by {abs(off):.0%}", a[1] == 128 and b[1] == 0 and abs(off) < 0.4)
print("2. The error of this estimate over 96 runs on values, against Gamma_0 times the root of 2/n for n positions, with two honest signers")
errors = np.sqrt(((np.array(spread(job, range(96))) - KEY.gam[0]) ** 2).mean(0))
for n, e in zip(STOPS, errors):
    rule = KEY.gam[0] * sqrt(2 / n)
    check(f"{n // 16} lists: {round(e, -2):.0f} against {round(rule, -2):.0f}", 0.8 < e / rule < 1.25)
wide = prior()
lists_for = lambda e: 2 * (KEY.gam[0] / e) ** 2 / 16
print(f"     Over keys Gamma_0 has the deviation {round(wide, -2):.0f}, which this error reaches after about {round(lists_for(wide), -2):.0f} lists. By the spread alone an error of 1/4 takes about 2^{log2(lists_for(.25)):.0f} lists.")
a, b = spread(absent, [("pad of Mask",), ()])
print("3. An honest holder outside the signer set masks the same items on a false coin: the play | with the pad")
check(f"values <c - c', u> that are right, of 64: {a[0]} | {b[0]}; on the four released nonces: {a[1]} | {b[1]}", a == (64, 4) and b == (0, 0))
print("4. Least squares on values, 3 of 4 with panels of two and three: releases; wrong ones among the best 1,280 coefficients of s2; whether the key signs")
got = least_squares(KEY, batch, [(True, i, 4096) for i in range(32)], (8, 16, 24, 32))
for n, wrong, forged in got:
    print(f"     {n}; {wrong}; {forged}")
_, wrong, forged = least_squares(KEY, batch, [(False, i, 4096) for i in range(32)], (32,))[0]
check(f"the key signs after 2^17 releases: {got[-1][2]} | with uniform values in their place: {forged}, over 1,000 wrong: {wrong > 1000}", got[-1][2] and got[0][1] > 20 and wrong > 1000 and not forged)
sys.exit(1 if bad else 0)
