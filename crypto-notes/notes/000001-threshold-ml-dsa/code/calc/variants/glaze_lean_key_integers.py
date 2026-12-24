#!/usr/bin/env python3
"""Lemma N6 of proofs/glaze-centred.md on the two scales of proofs/glaze-lean.md, section 3: the figures through which its proof reads a scale, and runs of the
integer program KeyCheck against real numbers of 50 digits.
Run: python3 glaze_lean_key_integers.py   (from code/calc/variants; needs numpy and mpmath; under a minute on four cores)

KeyCheck is the function key_check of specs/reference/glaze_centred.py, with the scale, the ranges of kappa and D_0 put in.
1. The bounds follow the proof in proofs/glaze-centred.md, row by row, on the 50 listed rows and the two that move.
2. Eight rests on each listed row: six normal ones at the key's widths, scaled so that tau Gamma_0 takes 0.55 to 0.8 of B^2,
   which straddles the bound of step 2, and two with three entries alone, whose Gamma nearly vanishes at some roots. The error of target must lie
   under its bound from part 1. Controls: a lift that is 2 short falls under the target, and cosines of 24 bits exceed that bound.
"""
import inspect
from math import lcm
from multiprocessing import Pool

import mpmath as mp
import numpy as np

from _glaze_lean_rows import RESERVE, ROWS, SCALES, OWN_ROWS, CENTRED_ROWS, derived, ref

short = lambda r: (r.fmt, r.signers, r.dev1, r.dev2, r.dev0, r.b, r.level, r.chain, r.block, r.bits)
widths = lambda r: [ref.less(v) for v in ref.variances(short(r))]  # first part, second part, its polynomial 0
grid = lambda r: lcm(*range(1, r.n - r.t + 2))
real_scale = lambda r, sc: mp.mpf(6 * sc.d) / (derived(r, sc)[0] * mp.log(2))


def omega2(r):
    v1, v2, _ = widths(r)
    return max(mp.mpf(1200 ** 2) * v2[1] / v2[0], mp.mpf(32 * ref.FM[r.fmt][7] ** 2) * v1[1] / v1[0])


def program(sc, d0, lift, bits):
    text = inspect.getsource(ref.at) + inspect.getsource(ref.key_check)
    for old, new in (("702 * r[5]", "%d * r[5]" % sc.per), ("9**6 * 6", "%d * 6" % sc.d), ("2**72 // 10**6", "%d * 2**64 // 10**6" % d0 ** 2),
                     ("max(-364, min(364, v))", "max(-%d, min(%d, v))" % (sc.cut, sc.cut)), ("+= 1 - (min", "+= %d - (min" % lift),
                     ("abs(ka[0]) > 29524", "not %d <= ka[0] <= %d" % (sc.low, sc.high))):
        assert text.count(old) == 1, old
        text = text.replace(old, new)
    env = dict(vars(ref), COS=[c >> 48 - bits << 48 - bits for c in ref.COS])
    exec(text, env)
    return env["key_check"]


def bounds(r, sc, table):
    """S, the error of the values of kappa, the errors of step 2 in units of 2^-64, the largest words, the whole error of the lift, and that of target."""
    tau, spread, c = (ref.FM[r.fmt][i] for i in (2, 6, 7))
    (v1, v2, v0), (m0, s, b, half), u, real = widths(r), derived(r, sc), mp.mpf(2) ** -64, real_scale(r, sc)
    inv = 2 ** 128 // (2 ** 64 - max(1200 ** 2 * v2[1] * 2 ** 64 // v2[0], 32 * c * c * v1[1] * 2 ** 64 // v1[0]))
    step2 = 3 * tau + mp.mpf(spread) / 100 * (1 + 3 * mp.sqrt(254)) + 1 + max(2 * half - (b / real) ** 2 / u, 0)
    side = mp.sqrt(254) * (mp.mpf(200 * half) / spread + 1) * u  # 2 sum |G_t| after (K4), by Cauchy-Schwarz
    top = max(2 * half * u / tau, side) + mp.sqrt(254) * u
    at_root = 765 * u + side * table * mp.mpf(2) ** -48
    under = (at_root + u) * inv * u + (top + at_root) * abs(inv * u - 1 / (1 - omega2(r))) + u / 2
    root = mp.sqrt(max((top + at_root) * inv * u + u, mp.mpf(2) ** -20))
    target = real * (2 ** 9 * under + u) + root * (abs(s * u - real) + mp.mpf(2) ** -44) + mp.mpf(2) ** -32
    values = 254 * sc.cut * table * mp.mpf(2) ** -48
    words = (2 ** 42 * 256 * 8 * 2 ** 64 * max(v1[1], v2[1], v0[1]), 254 * (mp.mpf(2 * half) / tau) ** 2, (top + at_root) * inv / u, root ** 2 / u ** 2,
             (s >> 20) * root / u, 128 * (real * root + 1) * 2 ** 80 * (1 + table / 2 ** 48), spread ** 2 * 256 * (max(sc.high, -sc.low) ** 2 + 254 * sc.cut ** 2) ** 2)
    return real, values, step2, words[0], max(words[1:]), target + values, target


def run(job):
    """The verdict, the error of target, the least of kappa less its real target over the roots, and whether the rest meets (K4) over the reals."""
    no, points, seed, name, lift, bits = job
    r, sc, rng = ROWS[no], SCALES[name], np.random.default_rng(1000 * no + seed)
    k, l, tau, spread = (ref.FM[r.fmt][i] for i in (0, 1, 2, 6))
    (v1, v2, v0), (_, _, b, half), d, mp.mp.dps = widths(r), derived(r, sc), grid(r), 50
    x = rng.normal(size=(l + k, 256)) * np.array([r.w1 / 1000] * l + [r.w2 / 1000] * k)[:, None]
    if seed % 4 == 3:
        x[:] = 0
        x[0, 0] = x[0, 1 + seed % 7] = 1
        x[l, 0] = 0.01
    var = [v1] * l + [v0] + [v2] * (k - 1)
    mean = sum((p ** 2).sum() * v[1] / v[0] for p, v in zip(x, var))
    x = np.rint(x * d * (rng.uniform(*((0.55, 0.8) if seed % 4 != 3 else (0.02, 0.2))) * 2 * half / 2 ** 64 / tau / mean) ** 0.5).astype(int).tolist()
    show = {}
    kappa, verdict = program(sc, RESERVE[points], lift, bits)(short(r), x, True, d, show)
    own = [ref.mul(p, ref.adjoint(p)) for p in x]
    gamma = [sum(mp.mpf(a[t]) * v[1] / v[0] for a, v in zip(own, var)) / d ** 2 for t in range(128)]
    real = real_scale(r, sc)
    holds = (b / real) ** 2 - (mp.mpf(RESERVE[points]) / 1000) ** 2 - tau * gamma[0] >= mp.mpf(spread) / 100 * mp.sqrt(2 * sum(g * g for g in gamma[1:]))
    if kappa is None:
        return verdict, None, None, holds
    cos = [mp.cospi(mp.mpf(i) / 256) for i in range(512)]
    at = lambda p: [p[0] + 2 * mp.fsum(p[t] * cos[t * (2 * z + 1) % 512] for t in range(1, 128)) for z in range(128)]
    due = [real * max(mp.sqrt(max(g, 0) / (1 - omega2(r))), mp.mpf(2) ** -10) for g in at(gamma)]
    return verdict, float(max(abs(a - mp.mpf(t) / 2 ** 32) for a, t in zip(due, show["target"]))), float(min(a - t for a, t in zip(at(kappa), due))), holds


if __name__ == "__main__":
    mp.mp.dps = 80
    table = max(abs(ref.COS[i] - mp.cospi(mp.mpf(i) / 256) * 2 ** 48) for i in range(512))
    lg = lambda x: float(mp.log(x, 2))
    print("1. The table of cosines errs by at most %.3f units. Largest values over %d rows:" % (table, len(ROWS)))
    print("   scale | log2 S | log2 error of the values of kappa | errors of step 2, of 4,096 units | log2 words: step 1; steps 2 to 6 | log2 of all that the lift loses; of the error of target")
    found, wide = {}, SCALES["two cuts"]._replace(d=16 * SCALES["two cuts"].d)
    for name, sc in [*SCALES.items(), ("control, sixteen times two cuts", wide)]:
        found[name] = x = [max(v) for v in zip(*(bounds(r, sc, table) for r in ROWS.values()))]
        print("   %s | %.3f | %.2f | %.1f | %.2f; %.2f | %.2f; %.2f" % (name, lg(x[0]), lg(x[1]), x[2], lg(x[3]), lg(x[4]), lg(x[5]), lg(x[6])))
    fits = lambda x: x[2] < 2 ** 12 and max(x[3:5]) < 2 ** 126 and x[5] < 2.0 ** -23
    ok = all(fits(found[name]) for name in SCALES) and not fits(x)
    print("   row | m_0; b on one cut | on two cuts | omega B")
    for no, _ in OWN_ROWS + CENTRED_ROWS:
        print("   %d | %d; %d | %d; %d | %.4f" % (no % 200, *derived(ROWS[no], SCALES["one cut"])[:3:2], *derived(ROWS[no], SCALES["two cuts"])[:3:2], mp.sqrt(omega2(ROWS[no])) * ROWS[no].b / 10 ** 4))
    print("2. scale | rests | pass step 2; pass all | step 2 as over the reals | log2 largest error of target | least margin of kappa over its target: after step 2; after all | under the target")
    with Pool(4) as pool:
        for title, lift, bits, seeds in (("", 1, 48, 8), ("control, a lift that is 2 short, ", -1, 48, 2), ("control, cosines of 24 bits, ", 1, 24, 2)):
            for name in ("one cut", "two cuts"):
                out = pool.map(run, [(no, points, s, name, lift, bits) for no, points in OWN_ROWS + CENTRED_ROWS for s in range(seeds)], 1)
                second, whole = [x for x in out if x[0] != "K4"], [x for x in out if x[0] == "pass"]
                agree, low = sum((x[0] != "K4") == x[3] for x in out), sum(x[2] < 0 for x in second)
                print("   %s%s | %d | %d; %d | %d | %.2f | %.5f; %.5f | %d" % (title, name, len(out), len(second), len(whole), agree, np.log2(max(x[1] for x in second)),
                                                                               min(x[2] for x in second), min(x[2] for x in whole), low))
                close = max(x[1] for x in second) <= found[name][6]
                ok = ok and all(x[3] for x in second) and close == (bits == 48) and (low == len(second) > 0 if lift < 1 else bits < 48 or min(x[2] for x in second) >= 1 - 2.0 ** -23)
    print("all bounds and controls hold" if ok else "A BOUND OR A CONTROL FAILS")
