#!/usr/bin/env python3
"""The keys of the rows in _glaze_sized.py: instances, the step from the grid, draws, Lemma F, and the classes on small groups. Controls must fail.
Run: python3 glaze_sized_keys.py   (from code/calc/variants; needs numpy, scipy and mpmath; about four minutes on two cores)
"""
from multiprocessing import Pool
from pathlib import Path

import group_keys_key as gk
from _glaze_narrower import SIGMA0, Levelled, classes, plain_map
from _glaze_sized import *
from _group_keys import BITS, GRID
from _group_keys import W as NOISE
from glaze_joined_rows import centred, check, failed

PRICED = (5.14, 1.70)
rise = lambda x, digits=1: math.ceil(x * 10 ** digits) / 10 ** digits
steps = lambda r: [[r.m ** 2 * NOISE * 4 ** GRID] + [r.key.steps(z, w / 1000) for z in r.key.alpha] for w in r.rho]


def pieces(job):
    """A class on replicated pieces: the deviations of its instance, Lambda_grid, the error of the map, the draws of a deal and of five rounds, and Lambda_0."""
    fmt, rho, t, n = job
    key, sizes, m = centred.load("glaze_key.py"), (256 * fmt.l, 256 * fmt.k), n - t + 1
    key["KEYS"]["x"] = (rho, sizes)
    if n == t:
        return dict(sigma0=[w / 1000 for w in rho], grid=0.0, err=0.0, draws=key["sampler"]([(Fraction(1), 1)], "x", True)[1], made=-999, lam=-999)
    if fmt == F65:
        x = key["grid_step"](t, n, "x")
        out = dict(sigma0=x["sigma0"], grid=x["grid"] if x["good"] else 9.0, err=x["err"])
    else:
        sigma0 = SIGMA0 if rho == LESS else (0.9995, 0.6622)
        new = [Levelled(plain_map(w / 1000, s, *classes(t, n))) for w, s in zip(rho, sigma0)]
        both, rate = lambda f: sum(k * f(y) for k, y in zip(sizes, new)), min(y.rate for y in new)
        out = dict(sigma0=sigma0, grid=min(both(lambda y: y.product), max(both(lambda y: y.series), 0) + 1e-12),
                   err=3840 * ((sum(c for _, c in classes(t, n)[1]) + 2) * gk.gt.DRAW / rate + (1 - rate) ** 4096))
    (alpha, noise), centre = keys.read(keys.ROWS[t, n]), keys.recentred(t, n)
    vectors = [(alpha, 1)] + [(v, comb(m, g + 1)) for g, v in enumerate(noise)]
    made = key["sampler"](vectors + ([(keys.ALPHA_0 / m, m)] if centre else []), "x", True)[1]
    lam = float(np.logaddexp2(*(log2(2.0001 * (m - 1) * k) + key["log2_vartheta"](float(keys.ALPHA_0 / m * Fraction(w, 1000) ** 2) / 2) for k, w in zip(sizes, rho)))) if centre else -999
    return dict(out, draws=key["sampler"](vectors + ([(keys.ALPHA_0, 1)] if centre else []), "x", True)[1], lam=lam,
                made=log2(2.0 ** made + comb(m, 2) * (sizes[1] + centre * sum(sizes)) * 2.0 ** -105.1))


if __name__ == "__main__":
    grouped, kinds = [r for r in ROWS if r.h], sorted({(r.fmt, r.rho, r.t, r.n) for r in ROWS if not r.h})
    wanted = sorted({v for r in grouped for p in steps(r) for v in p})
    with Pool(int(os.environ.get("WORKERS", 2))) as workers:
        made, bits = dict(zip(kinds, workers.map(pieces, kinds, 1))), dict(zip(wanted, workers.map(gk.divergence, wanted, 1)))
    print("1. Keys on replicated pieces: class | deviations of the instance; at continuous errors | log2: Lambda_grid; error of the map; draws of a deal; of five rounds; Lambda_0")
    for (fmt, rho, t, n), x in made.items():
        ends = [sqrt(s * s - (n > t) * 2.0 ** -10) for s in x["sigma0"]]
        check(x["grid"] <= 2.0 ** -11 and x["err"] <= 2.0 ** -307 and x["draws"] <= -73.9 and x["made"] <= -73.9 and x["lam"] < (-15 if rho == LESS else -53) and (rho != TILT or min(a - b for a, b in zip(ends, PRICED)) >= 0),
              "%s (%g, %g), %d of %d | %.4f, %.4f; %.4f, %.4f | %s" % (fmt.name, rho[0] / 1e3, rho[1] / 1e3, t, n, *x["sigma0"], *ends, "; ".join(
                  "%.1f" % rise(y) if y > -900 else "none" for y in (log2(x["grid"] or 1e-300), log2(x["err"] or 1e-300), x["draws"], x["made"], x["lam"]))))
    lay, thin = centred.L, pieces((F65, (5140, 1700), 7, 10))["sigma0"]
    mass_1 = lay["largest_mass"](PRICED[0] ** 2) * (1 + 2.0 ** -40) ** 2
    check(lay["seen_mass"](PRICED[0] ** 2) <= mass_1 <= 1 / 9 < lay["seen_mass"](9.0) and thin[1] < PRICED[1] and 5 * 256 * log2(mass_1) / 5 < -900,
          "Lemma F: at a first width of 5.14 the largest mass is %.4f, under 1/9, and a polynomial of a share is zero with chance 2^%.0f; controls: a width of 3 has %.3f, and a key at (5.14, 1.70) ends at %.4f, %.4f at 7 of 10"
          % (mass_1, 256 * log2(mass_1), lay["seen_mass"](9.0), *thin))
    print("2. Keys on small groups; each line also tests (1) of that file exactly. row | budget by part; control, variances less 2% | least variance of a copy in squared steps | variance of a rest by part; floor"
          " | inner copies | log2: draws; a weighted sum; Lambda_emb | deviation of the key")
    for r in grouped:
        k, (c1, c2) = r.key, r.sizes
        w, counts, unit = k.weights(r.signers), [r.m] + [comb(r.m, z) * k.omega[z] for z in k.alpha], 2 ** BITS * r.scale * math.lcm(*k.kappa.values())
        budget, (ts, terms) = [float(k.budget(a / 1000)) for a in r.rho], k.terms(r.signers)
        draws = sum(c * (c1 * 2.0 ** bits[p] + c2 * 2.0 ** bits[q] + 2.0 ** -118.1) for c, p, q in zip(counts, *steps(r)))
        top = max(sum(c * abs(w[p]) * unit * gk.most(k.steps(p[0], a / 1000)) for p, c, _ in terms) for a in r.rho)
        embed = (c1 + c2) * (sum(counts[1:]) + 2 * r.m) * 2.001 * gk.theta(4)
        true = [sum(c * w[p] ** 2 * k.steps(p[0], a / 1000) for p, c, _ in terms) / 4 ** GRID / Fraction(a, 1000) ** 2 for a in r.rho]
        exact = all(t * sum(w[p] * col[a] for p, _, col in terms) == 1 for a, t in enumerate(ts))
        check(exact and max(budget) <= 1 < float(k.budget()) / 0.98 and all((y * unit).denominator == 1 for y in w.values()) and r.scale <= 2520 and draws <= 2.0 ** -71.5 and top < 2 ** 63
              and min(map(min, steps(r))) > 4 and embed < 2.0 ** -89 and max(true) < 1.0002 * r.rest and int(1000 * r.rest) <= 1000 * min(true) and 2 <= r.h <= min(5, r.m),
              "%d %s | %.5f; %.5f; %.3f | %d | %.4f; %.4f; %d | %d | %.1f; %.1f; %.1f | %.0f; %.0f" % (r.no, r.name, *budget, float(k.budget()) / 0.98, min(min(y[1:]) for y in steps(r)), *true, int(1000 * r.rest),
              sum(counts[1:]), rise(log2(draws)), rise(log2(top)), rise(log2(embed)), *(sqrt(r.n * (float(k.alpha[1]) * (a / 1000) ** 2 / r.m ** 2 + NOISE + 1 / 12)) for a in r.rho)))
    tilted = [k[2:] for k in kinds if k[1] == TILT and k[3] > k[2]]
    tilted and print("3. Key generation at (5.141, 1.702), by the programs of glaze_keygen_joined.py. T of N | budget at the integers; at 0.999 | log2: largest value, sum of a level, Y, scaled share; u_0 over 2^18;"
          " the factor of Lemma F less one; Lambda_grid at the integers; a rest that is too short")
    kg, key = {"__file__": __file__}, centred.load("glaze_key.py")
    exec(Path(__file__).with_name("glaze_keygen_joined.py").read_text().split('\nprint("1. key')[0], kg)
    for t, n in tilted:
        kg["FLOORS"][t, n] = sizes = {r.signers: int(1000 * r.rest) for r in ROWS if (r.rho, r.t, r.n, r.h) == (TILT, t, n, 0)}
        m, v, centre = n - t + 1, kg["variances"](t, n, TILT), kg["recentred"](t, n)
        top = [kg["most"](max(x)) for x in v[:m]]
        level, share = max(top[a] * comb(n - 1, a) for a in range(m)), top[m - 1] * comb(n - 1, m - 1) * math.lcm(*range(1, m + 1))
        y = max(kg["spread"](t, n, s, kg["weights"](t, n, s), lambda a, x: abs(x) * top[a]) for s in sizes)
        tail = max(log2(512 * c) - (2 ** 18 / sqrt((comb(n, m) * v[m - 1][p] + n * v[m][p]) / 2 ** 16)) ** 2 / 2 / LN2 for p, c in enumerate((5, 6))) + 1 if centre else -999
        first = kg["step"](v[m][0] / 2 ** 16, m) if centre else 0
        b, c, was = kg["budget"](t, n, TILT), kg["budget"](t, n, TILT, Fraction(999, 1000)), made[F65, TILT, t, n]
        noises = lambda p: [(1, v[g][p] / 2 ** 16, comb(m, g + 1)) for g in range(m - 1)] + ([(1, v[m][p] / 2 ** 16, m)] if centre else [])
        star = lambda p: 1 / (2 ** 16 / v[m - 1][p] + sum(k / x for _, x, k in noises(p)[:m - 1]) + (1 / (m * noises(p)[-1][1]) if centre else 0))
        one = lambda p: noises(p)[:m - 1] + ([(1, m * noises(p)[-1][1], 1)] if centre else [])
        least = max((1 / (float(b) * min(x / (w / 1000) ** 2 for p, w in enumerate(TILT) for _, x, _ in one(p)))) ** 2, 2.0 ** -10)
        grid = sum(256 * k * key["gt"].Map(v[m - 1][p] / 2 ** 16, one(p), sqrt((star(p) - was["sigma0"][p] ** 2) / least)).printed for p, k in enumerate((5, 6)))
        short = max(kg["short"](t, n, s, TILT, p, 256 * k, 0.5) for s in sizes for p, k in enumerate((5, 6)))
        check(b < Fraction(9996, 10000) < 1 < c and max(top) < 2 ** 13 and level < 2 ** 29 and y < 2 ** 54 and share < 2 ** 41 and tail < -22 and first < 2.0 ** -72 and abs(log2(grid / was["grid"])) < 0.5 and short < -170,
              "%d of %d, sizes %s | %.5f; %.5f | %.1f, %.1f, %.1f, %.1f; %.0f; %.0f; %.1f; %.1f" % (t, n, sorted(sizes), b, c, log2(max(top)), log2(level), log2(y), log2(share), max(tail, -999), log2(max(first, 2.0 ** -999)), log2(grid), short))
    print("all conditions and controls hold" if not failed else "A CONDITION OR A CONTROL FAILS")
