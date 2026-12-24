"""Measures p_c, the rate at which honest responses combine, on keys whose t0 is long. It serves open_names.py.

Command: python3 long_keys.py            (reads _long_keys.txt and repeats a slice of it, about two minutes)
         python3 long_keys.py --all      (writes _long_keys.txt, about two core-hours)
A key at the level x has |t0|^2 at x deviations above its mean, or up to 0.01 deviation more. Its t is uniform under this condition,
and the last column of the matrix is solved from t and the pieces, so the matrix is uniform under the same condition. It is no
output of ExpandA, so no stock verifier runs, and Combine makes the verifier's tests. The key check is not run, since p_c reads no share.
An attempt follows the definition of p_c: T images of fresh nonces, Steer on their opened sum, and the ideal weight on the sum of
the responses. Nonces are rounded normal variables, and integers also for clear Rime, whose halves cancel in the sum.
p_c is taken from the model of open_rates.py (normal noise about the centre that Steer leaves), and a count of Combine checks it.
The value taken is the mean at 7.3 deviations, less three errors and an allowance for keys of one norm, which takes
one ratio of their spread to the slope on all rows (_long.py).
On the same picks it also measures the mean bound on a failure of Spread, as open_rates.py does.
"""
import json
import re
import sys
from math import comb, log, log2, sqrt
from multiprocessing import Pool

import numpy as np
from scipy.optimize import brentq
from scipy.special import ndtr

from _keycheck import TWIST, draw
from _long import DATA, LEVELS, TOP, allowance, between, error, keys, mean, parse, slope, stored, taken
from _mldsa import Q, ZETAS, centred, mat_vec, ntt, power2round, sample_in_ball, times
from _open import open_rows
from _steer import Key, admissible, combine, steer
from _variant_rows import TEXT
from fractions_rows import lengthened
from open_rates import CELL, PS, chance, spread

LOW = np.arange(-4095, 4097)
MASS = (1023 + (LOW == 0)) / Q  # the low part of a uniform value mod q
SQUARE = LOW.astype(float) ** 2
MEAN = MASS @ SQUARE
DEV = sqrt((MASS @ SQUARE**2 - MEAN**2) / PS.n2)  # the deviation of |t0|^2 / 1536
KEYS, ATTEMPTS = {0: 16, TOP / 2: 16, TOP: 32}, {0: 512, TOP / 2: 512, TOP: 1024}  # half as many attempts on clear Rime's rows


def tilt(level):
    """The law of a coefficient, tilted so that its mean square lies at this level; the tilt; the logarithm of its moment."""
    law = lambda k: MASS * np.exp(k * SQUARE / MEAN)
    k = brentq(lambda k: law(k) @ SQUARE / law(k).sum() - MEAN - level * DEV, -1, 2, xtol=1e-14)
    return law(k) / law(k).sum(), k / MEAN, np.log(law(k).sum())


def tail(level):
    """The chance that a uniform t has |t0|^2 above this level: Chernoff's bound and the saddle-point estimate of Lugannani and Rice."""
    law, k, moment = tilt(level)
    at = MEAN + level * DEV
    rate = PS.n2 * (k * at - moment)
    w, u = sqrt(2 * rate), k * sqrt(PS.n2 * (law @ SQUARE**2 - at**2))
    return np.exp(-rate), ndtr(-w) + np.exp(-rate) / sqrt(2 * np.pi) * (1 / u - 1 / w)


def long_key(s, level, rng):
    law, least = tilt(level)[0], PS.n2 * (MEAN + level * DEV)
    while True:
        t0 = rng.choice(LOW, (512, PS.n2), p=law)
        fit = np.flatnonzero(abs((t0**2).sum(axis=1) - least - 0.005 * PS.n2 * DEV) <= 0.005 * PS.n2 * DEV)
        if len(fit):
            break
    t0 = t0[fit[0]]
    t1 = rng.integers(0, 1023 + (t0 == 0)) + (t0 < 0)
    ahat, t = rng.integers(0, Q, (PS.k, PS.l, 256)), t1 * 2**13 + t0
    ahat[:, -1] = 0
    rest = ((t - s[PS.n1:] - mat_vec(ahat, s[:PS.n1], ZETAS)) % Q).reshape(PS.k, 256)
    inverse = np.array([pow(int(x), -1, Q) for x in ntt(s[PS.n1 - 256:PS.n1] % Q, ZETAS)])
    ahat[:, -1] = [ntt(x, ZETAS) * inverse % Q for x in rest]
    assert all((a == b).all() for a, b in zip(power2round((mat_vec(ahat, s[:PS.n1], ZETAS) + s[PS.n1:]) % Q), (t1, t0)))
    return ahat, t1, t0


def forms():
    """Form, T, N, variances of a piece, V of each rank, hid, and the row of the open form."""
    clear = [map(int, line.split()) for line in re.search(r'CLEAR_65 = """\n(.*?)"""', TEXT, re.S).group(1).splitlines()]
    return ([("open", r.t, r.n, (r.vp[0] / 256, r.vp[1] / 256), [x.v for x in r.ranks], r.hidden, r) for r in open_rows()]
            + [("clear", t, n, None, [v] * t, hid, None) for t, n, _, _, v, hid, *_ in clear])


def jobs():
    return [(f, x, number, ATTEMPTS[x] // (1 + (f[0] == "clear"))) for f in forms() for x in LEVELS for number in range(KEYS[x])]


def sessions(row, power, ones, rng):
    """The mean bound of Lemma N5 over 400 sessions on these picks, at the worst rank."""
    bound = 0.0
    for rank in sorted(set(row.ranks), key=row.ranks.index):
        sums = 0.0
        for _ in range(400):
            said = [power[j] for j in rng.choice(len(power), row.k, replace=False) if power[j] is not None and rng.random() < np.exp(-rank.ell / (64 * rank.v))]
            sums += spread(np.array(said), ones * len(said), rank)[0] if said else 0
        bound = max(bound, sums / 400)
    return bound


def no_key(job):
    """The same mean on uniform challenges that pass the filter, which shows its scatter where no key acts."""
    row, number = job
    rng = np.random.default_rng([2, row.t, row.n, number])
    found = [c for c in (sample_in_ball(PS, rng.bytes(48)) for _ in range(1200)) if admissible(PS, c)][:1024]
    ones = max(np.linalg.norm(times(c, np.ones(256, np.int64))) for c in found)
    return sessions(row, [abs(np.fft.ifft(c * TWIST)[:128] * 256) ** 2 for c in found], ones, rng)


def run(job):
    (form, t, n, dist, vs, hid, row), level, number, attempts = job
    rng = np.random.default_rng([form == "open", t, n, round(100 * level), number])
    s = draw(PS, dist, comb(n, t - 1), rng).sum(axis=0).ravel()
    ahat, t1, t0 = long_key(s, level, rng)
    key, total = Key(PS, ahat, t0, hid), sum(vs)
    sigma = np.array([np.repeat([sqrt(32 * v), sqrt(v)], [PS.n1, PS.n2]) for v in vs])
    hidden, wide = sqrt(total + t * (CELL if row else (Q / 1024) ** 2 / 12)), sqrt(32 * total)
    wider = sqrt(hidden**2 + lengthened(PS, vs[0])) if (form, t, n) == ("clear", 3, 5) else 0  # two cheaters search their common seed
    out, power, ones = np.zeros((attempts, 4)), [], 0
    for j in range(attempts):
        y = np.rint(rng.standard_normal(sigma.shape) * sigma).astype(np.int64)
        images = [(mat_vec(ahat, x[:PS.n1], ZETAS) + x[PS.n1:]) % Q for x in y]
        if row:
            big = (sum(x >> 13 for x in images) * 2**13 + 2**12 * t) % Q
        else:
            big = ((2 * (sum((x + (x >> 10)) >> 13 for x in images) % 1024) + t) * Q >> 11) % Q
        pick = steer(key, rng.bytes(64), big)
        power.append(pick and abs(np.fft.ifft(pick[3] * TWIST)[:128] * 256) ** 2)
        if pick is None:
            continue
        shift, w1, ctilde, c = pick
        ones = max(ones, np.linalg.norm(times(c, np.ones(256, np.int64))))
        y, v = y.sum(axis=0), times(c, s)
        weight = np.exp(-np.sum((y * v + v * v / 2) / (sigma**2).sum(axis=0)))
        fails = combine(PS, ahat, t1, w1, ctilde, c, (shift + (y + v)[:PS.n1]) % Q) is None
        centre = centred(big + mat_vec(ahat, shift, ZETAS) + times(c, t0) - 2 * PS.gamma2 * w1).astype(float)
        blind = centre - times(c, t0)  # control: a model that forgets c t0
        out[j] = [chance(centre, hidden, shift.astype(float), wide), 1 - weight * fails, wider and chance(centre, wider, shift.astype(float), wide),
                  chance(blind, hidden, shift.astype(float), wide) if j % 16 == 0 else 0]
    bound = sessions(row, power, ones, rng) if row else 0.0
    gap = out[:, 1] - out[:, 0]
    return (f"{form} {t} {n} {level:.2f} {number} {attempts} {(t0**2).sum()} {out[:, 0].mean():.6f} {out[:, 0].std(ddof=1):.6f} "
            f"{gap.mean():.6f} {gap.std(ddof=1):.6f} {out[:, 2].mean():.6f} {out[::16, 3].mean():.6f} {bound:.4e}")


def show():
    ok, typical = True, {(m["t"], m["n"]): m for m in json.load(open(DATA.parent / "_open_rates.json"))}
    bound, estimate = tail(TOP)
    print(f"|t0|^2 / 1536: mean {MEAN:.0f}, deviation {DEV:.0f}, at {TOP} deviations {MEAN + TOP * DEV:.0f}; "
          f"log2 of the chance to lie above: estimate {log2(estimate):.1f}, Chernoff bound {log2(bound):.1f}, normal tail {log2(ndtr(-TOP)):.1f}")
    print("form, T of N | p_c at 0, 3.65 and 7.3 deviations | fall for each deviation, lower and upper half | at 7.3: attempts, error, count less model, "
          "least of 32 keys, allowance | taken | cut | below a key of mean norm | control, c t0 left out")
    pooled, rows = [], [f[:3] for f in forms()]
    for r in rows:
        gap = [(mean(r, "gap", x), sqrt(sum(v["gap_deviation"] ** 2 / v["attempts"] for v in keys(r, x))) / len(keys(r, x))) for x in LEVELS]
        pooled += gap
        print("%s, %d of %d | " % r + " ".join(f"{mean(r, 'model', x):.4f}" for x in LEVELS)
              + f" | {(mean(r, 'model', 0) - mean(r, 'model', TOP / 2)) / (TOP / 2):.4f} {slope(r):.4f} | {sum(v['attempts'] for v in keys(r)):.0f}, "
              f"{error(r, 'model'):.4f}, {gap[2][0]:+.4f} +- {gap[2][1]:.4f}, {min(v['model'] for v in keys(r)):.4f}, {allowance(r):.4f} | {taken(r):.3f} | "
              f"{mean(r, 'model') - taken(r):.4f} | {mean(r, 'model', 0) - taken(r):.3f} | {mean(r, 'blind'):.3f}")
        ok &= all(abs(g) < 3.5 * e for g, e in gap) and abs(mean(r, "model") + gap[2][0] - mean(r, "blind")) > 10 * gap[2][1]
        ok &= all(0 <= v["norm"] / PS.n2 - MEAN - x * DEV <= 0.01 * DEV for x in LEVELS for v in keys(r, x))
        if r[0] == "open":  # keys of mean norm agree with the keys from ExpandA of open_rates.py
            ok &= abs(mean(r, "model", 0) - typical[r[1:]]["model"]) < 3.5 * sqrt(error(r, "model", 0) ** 2 + typical[r[1:]]["key_error"] ** 2)
    weight = sum(e**-2 for _, e in pooled)
    print(f"count less model over all rows and levels: {sum(g * e**-2 for g, e in pooled) / weight:+.5f} +- {weight**-0.5:.5f}")
    print(f"between keys of one norm p_c deviates by at most {between():.2f} of its fall for one deviation of the norm (upper 95% bound, for one ratio on all 20 rows)")
    print("each row by its own 32 keys, this bound and the value that it would give:", "; ".join(f"{between(r):.2f}, {taken(r, True):.3f}" for r in rows))
    print("Spread, log2 of the mean bound of Lemma N5, worst rank: T of N | at 0, 3.65 and 7.3 deviations | errors | largest of 64 keys, on 400 sessions each")
    for r in rows[:10]:
        print("%d of %d | " % r[1:] + " ".join(f"{log2(mean(r, 'spread', x)):.1f}" for x in LEVELS) + " | " + " ".join(f"{error(r, 'spread', x) / mean(r, 'spread', x) / log(2):.2f}" for x in LEVELS)
              + f" | {log2(max(v['spread'] for x in LEVELS for v in keys(r, x))):.1f}")
    return ok


if __name__ == "__main__":
    if sys.argv[1:2] == ["--all"]:
        with Pool(int(sys.argv[2]) if sys.argv[2:] else None) as pool, open(DATA, "w") as out:
            print("# python3 long_keys.py --all\n# form T N level key | attempts, |t0|^2, model (mean, deviation), count less model (mean, deviation), "
                  "model under the search, control, Spread", file=out)
            for line in pool.imap(run, jobs()):
                print(line, file=out, flush=True)
    ok = show()
    part = [j for j in jobs() if j[2] == 0 and (j[0][:3], j[1]) in ((("open", 2, 3), TOP), (("open", 4, 5), TOP), (("clear", 3, 5), TOP), (("open", 3, 5), 0))]
    with Pool(4) as pool:
        for name, again in map(parse, pool.map(run, part, 1)):
            same = all(abs(x - stored()[name][k]) <= (1e-3 * x if k == "spread" else 2e-6) for k, x in again.items())
            print(f"again: {name[0]}, {name[1]} of {name[2]}, level {name[3]}, key {name[4]}: p_c {again['model']:.4f}, {'as stored' if same else 'DIFFERENT'}")
            ok &= same
        for row in open_rows()[:4]:
            free, real = (np.array(x) for x in (pool.map(no_key, [(row, i) for i in range(64)]), [v["spread"] for x in LEVELS for v in keys(("open", 2, row.n), x)]))
            print(f"Spread with no key, 2 of {row.n}: mean {log2(free.mean()):.1f}, largest of 64 {log2(free.max()):.1f}; "
                  f"deviation over mean {free.std() / free.mean():.2f}, on the keys {real.std() / real.mean():.2f}")
            ok &= abs(log2(real.mean() / free.mean())) < 0.1
    print("pass" if ok else "FAIL")
    sys.exit(not ok)
