#!/usr/bin/env python3
"""More plays on the relation of a score on samples (proofs/glaze-lasting-samples.md, Table 5 and section 9), and the price of the searches that lasting_samples_relation.py grants.
Run: python3 lasting_samples_grants.py   (from code/calc/variants; needs numpy, scipy and mpmath; one to two minutes)

Row 142 at full size, with dealt tags and weights from a generator. Each play is refused under all rules and passes with one rule dropped.
A vector over the denominator d passes a row of the test once in d, so granted rows stand for d^59 hash calls. Searches over kappa and a stand for challenges and tosses:
about 2^17 attempts for ninths, 2^14 for sixths, 2^10 for quarters, 8 for halves and 2^24 for 27ths, by the count of residues that must fit.
"""
from lasting_samples_relation import *


def parts(r, rng, d, wraps, gamma=1):
    """a and the roots over the denominator d and kappa over d gamma, with each cut moved by a multiple of P / (d^2 gamma) from its list and then inside the ranges of spec. The searches stand for challenges and tosses."""
    st, b, e, m = scene(r, rng), r.derived[2], d * gamma, d * d * gamma
    fine = lambda n: ((n % 4 == 1) | (d % 2 == 1)) & ((n % 3 > 0) | (d % 3 > 0))  # such a number less a multiple of d^2 is often a sum of two squares
    while True:
        kappa = e * st["kappa"] + rng.integers(-(e // 2), e // 2 + 1, (2000, 128))
        u, norm = kappa @ st["turn"].T, 2 * (kappa * kappa).sum(1) - kappa[:, 0] ** 2
        hit = np.flatnonzero(((u * u).sum(1) % (e * e) == 0) & ((u * u).sum(1) <= e * e * b * b) & (norm % gamma ** 2 == 0) & (np.isin(norm % 4, (2, 3)) | (d % 2 == 1)))
        if len(hit):
            break
    kappa, u, norm = kappa[hit[0]], u[hit[0]], int(norm[hit[0]])
    key = np.append(u, e * math.isqrt(b * b - int((u * u).sum()) // (e * e))).astype(object)
    v, inverse = [key @ st[o].astype(object) for o in ("o1", "o2")], pow(P, -1, m)
    while True:
        a = d * (st["a"] * 4090 // 4096) + rng.integers(-(d + 1) // 2, d // 2 + 1, (4000, 257))
        k = [(-(a @ np.array(x % m, np.int64)) * inverse + m // 2) % m - m // 2 for x in v]
        true = a @ (16 * v[0] + v[1]).astype(float) / m / 2 ** 20
        hit = np.flatnonzero(np.isin(k[0], wraps[0]) & np.isin(k[1], wraps[1]) & fine(d * d * NORM ** 2 - (a * a).sum(1)) & (true * (k[0] + k[1]) <= 0))
        if len(hit):
            break
    a, rest = a[hit[0]], d * d * (b * b // r.fmt.tau) - norm // gamma ** 2
    third = next(t for t in range(math.isqrt(rest) - 300, 0, -1) if fine(rest - t * t))
    (pair, left), (roots, gap) = two_squares(rest - third * third, 31, d), two_squares(d * d * NORM ** 2 - int((a * a).sum()), 63, d)
    return dict(st, a=gamma * a, kappa=kappa, true=true[hit[0]]), dict(d=e, cheat=True, gap=([gamma * t for t in roots], gap), kgap=([gamma * t for t in [third] + pair], left))


def rows_of(rng, scale, loss, grant):
    """The matrix of the test with this factor on the columns of kappa. With grant, rows are drawn again until loss times their product with the vector is short."""
    def make(y, w):
        vec, out = np.array(w["a"] + w["kappa"] + w["g"], object), []
        while len(out) < ROWS_G:
            g = np.rint(S_G * rng.standard_normal((64, 391))).astype(np.int64)
            g[:, 257:385] *= scale
            out += [x for x, t in zip(g, centred(loss * (g.astype(object) @ vec))) if not grant or abs(t) < SIGMA]
        return np.array(out[:ROWS_G])
    return make


def reach(st, to):
    """A false product of bits 0 and 1 of j that puts the radius in shell to, as values of the witness, or None. The ends and the mark of the top shells are affine in this product."""
    j, top = st["j"][0], [int((t + st["shift"][0]) % 32 == 31) for t in range(32)]
    slope = lambda t: t[j & 28] - t[j & 28 | 1] - t[j & 28 | 2] + t[j | 3]
    (lo, dl), (hi, dh) = ((t[0][j] + top[j] * t[1][st["j"][1]], slope(t[0]) + slope(top) * t[1][st["j"][1]]) for t in (tables(*st["shift"], e) for e in (LO, HI)))
    for rad in range((LO[to] + HI[to]) // 2, HI[to] + 1, 7) if dl else ():
        low = np.arange(4 ** 7)
        low = low[dh * (rad - lo - low) % dl == 0]
        room = hi - rad + dh * (rad - lo - low) // dl
        root = np.sqrt(np.maximum(room, 0)).astype(np.int64)
        hit = np.flatnonzero((room >= 0) & (room - root * root < 256) & (root < 50000))
        if len(hit):
            x, bits = int(rad - lo - low[hit[0]]) * pow(dl, -1, P) % P, [t >> i & 1 for t in st["j"] for i in range(5)]
            return dict(r=rad, lo=rad - int(low[hit[0]]), last=([int(root[hit[0]])], int(room[hit[0]] - root[hit[0]] ** 2)), top=(top[j] + slope(top) * x) % P, cheat=True,
                        joins=[(bits[0] * bits[1] + x) % P, bits[5] * bits[6], bits[7] * bits[8]])


mp.mp.dps = 80
r, rng = next(r for r in ALL if r.no == 142), np.random.default_rng(5)
st, k = long_key(r, rng)
w, x = witness(st, rng, **k)
length = sqrt(sum(t * t for t in centred(w["a"] + w["kappa"] + w["g"])))
calls = lambda x: -mp.log(mp.gammainc(ROWS_G / 2, 0, (REACH * SIGMA / S_G / x) ** 2 * ROWS_G / 2, regularized=True), 2)
print("granted rows stand for 2^%.1f hash calls on ninths, where each row fits once in nine, and for 2^%.1f on the key vector of 90 b, whose tested vector has length %.0f; a kappa of this norm with no constant term would take 2^%.1f"
      % (ROWS_G * log2(9), calls(length), length, calls(length / sqrt(2))))
for text, d, wraps, onto, ease in (("sixths, the first cut; twelve digits on n_a", 6, ([-1, 1], [0]), False, lambda st: (wide(st, "na", 12), ())),
                                   ("sixths, the second cut; ten digits on n_b", 6, ([0], [-1, 1]), False, lambda st: (wide(st, "nb", 10), ())),
                                   ("quarters, the second cut into e_a; the range of its digits", 4, ([0], [-1, 1]), True, lambda st: (st, ("digits of ea",)))):
    st, k = parts(r, rng, d, wraps)
    got = []
    for now, drop in ((st, ()), ease(st)):
        w, x = witness(now, rng, matrix=rows_of(rng, 1, 1, True), onto=onto, **k)
        got.append(accepted(w, now, rng, drop))
    check(got == [False, True] and abs(x["n1"] - st["true"]) > 400000, "%s: refused, and passes without, on rows worth 2^%.1f hash calls (n_1 = %d, true %.0f)" % (text, ROWS_G * log2(d), x["n1"], st["true"]))
for text, d, gamma, wraps in (("kappa in halves with its true score, no granted row", 1, 2, ([0], [0])), ("kappa in 27ths and a in ninths, the first cut moved by P / 243, rows granted as for ninths", 9, 3, ([-1, 1], [0]))):
    st, k = parts(r, rng, d, wraps, gamma)
    got = []
    for scale, loss in ((1, gamma), (gamma, 1)):
        w, x = witness(st, rng, matrix=rows_of(rng, scale, loss, d > 1), **k)
        got.append(accepted(w, st, rng))
    check(got == [False, True] and (st["kappa"] % gamma).any() and (abs(x["n1"] - st["true"]) > 10 ** 6) == (d > 1), "%s: refused, and passes with the factor %d on kappa in the test (n_1 = %d, true %.0f)" % (text, gamma, x["n1"], st["true"]))
can = np.array([[[bool(reach(dict(j=[j, 3], shift=[s, 9]), to)) for to in range(63)] for s in range(0, 32, 5)] for j in range(32)]).reshape(-1, 63)
good, seen = True, []
while len(seen) < 6:
    st = scene(r, rng)
    far = [to for to in (62, 0) if to != shell(st) and reach(st, to)]
    for to in far[:1]:
        w, x = witness(st, rng, **reach(st, to))
        good, seen = good and not accepted(w, st, rng) and accepted(w, st, rng, ["joins"]), seen + ["%d to %d" % (shell(st), to)]
check(good, "one product with no equation, chosen after the shifts, no grant: refused, and passes without, from shell %s" % ", ".join(seen))
print("over 224 pairs of index and shift it reaches %.0f of the 63 shells in the mean, the lowest from %.2f of the pairs and the highest from %.2f" % (can.sum(1).mean(), can[:, 0].mean(), can[:, 62].mean()))
sys.exit(1 if failed else 0)

