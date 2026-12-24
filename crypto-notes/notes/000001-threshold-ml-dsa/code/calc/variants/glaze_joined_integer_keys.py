#!/usr/bin/env python3
"""The bound of Lemma X on a failed key on integer pieces and noises, for rows 221 to 225 (proofs/glaze-joined.md, Corollary A3).
Run: python3 glaze_joined_integer_keys.py   (from code/calc/variants; needs numpy, scipy, numba and mpmath; about ten minutes on four cores)

By Lemma X (b) the coefficients of a scaled rest are independent. Each is a rounded sum of exact discrete Gaussians, at the variances
rounded to 2^-16 and under integer weights: those of ShareAndRest in specs/glaze-keygen.md for a generated key, from glaze_keygen.py, and
for a dealt key those of specs/rime-wider.md, section 11, which also read u_0, from _glaze_key_check.py.
1. The masses of one coefficient, from its characteristic function at 2^21 frequencies, beside those of a rounded normal value of the
   listed variance. Past 7 deviations the two are taken as equal.
2. Importance sampling on 480,000 rests a row. The values at the roots are drawn from a fitted mixture of tilts, the coefficients are
   rounded, and each draw is weighed by the exact ratio of densities times the ratio of the masses of part 1. The check is needs() of
   _glaze_joined.py, in floating point. On the 48 draws nearest the bound its verdict is compared with the integer program KeyCheck of
   specs/reference/glaze_joined.py. The test on short rests, under 2^-162, is left out.
3. With no weights: 6,000 whole keys at 7 of 10, each piece and noise an integer draw, with all 840 rests.
Controls: 1% more variance raises each bound by half or more, and at 0.7 times the widths the integers move the bound.
"""
from multiprocessing import Pool

from scipy import fft

import _glaze_key_check as kc
from _glaze_joined import *

kg = {}
exec(open(os.path.join(HERE, "glaze_keygen.py")).read().split("ALL = {")[0], kg)
sys.path.append(os.path.join(HERE, "..", "..", "..", "specs", "reference"))
reference = import_module("glaze_joined")
PART, REACH, TILTS, DRAWS, KEYS, LEVELS = np.array([0] * 7 + [1] * 8), 7, 40, 480000, 6000, (1, 0.99, 0.97)
divisors = lambda r: np.array([float(r.variances[x]) for x in [0] * 7 + [2] + [1] * 7])  # polynomial 7 is the centred row


def classes(r, form, gain=1.0):
    """For each part, the list of (count of draws, variance, weight in units of 2^-30) in a scaled rest."""
    t, n, s, m, d = r.t, r.n, r.signers, r.m, r.scale
    widths = [round(gain * w) for w in r.widths]
    v = kg["variances"](t, n, widths, Fraction(101, 100) if form == "wider" else 1)
    if form != "dealt" or not keys.recentred(t, n):
        terms = [(comb(n - s, j) * comb(s - 1, a - j), v[a], x) for a, row in enumerate(kg["table"](t, n, s, kg["weights"](t, n, s))) for j, x in enumerate(row)]
    else:
        beta = kc.weights(r, True)
        centre, own = d * beta[0, 0], [m * x for x in v[m]]
        terms = [(comb(s - 1, k - 1) * comb(n - s, m - k), v[m - 1], x + centre) for k, x in kc.left(r, beta).items()]
        terms += [(comb(s - 1, a) * comb(n - s, g - 1 - a), v[g - 1], d * b) for (g, a), b in beta.items() if g]
        terms += [(comb(n - 1, m), v[m - 1], centre), (1, own, centre)]
    return [[(c, x[p] / 2 ** 16, w) for c, x, w in terms if c] for p in (0, 1)]


listed = lambda terms: sqrt(sum(c * v * (w / 2 ** 30) ** 2 for c, v, w in terms))


def masses(terms, top, count=2 ** 21):
    """The masses on -top..top of the nearest integer to the sum. Its characteristic function at a multiple of 2 pi / size sums that of
    the real sum times sin(x / 2) / (x / 2) over all x with this residue modulo 2 pi."""
    size = 2 ** ceil(log2(6 * top))
    j, logs, k = np.arange(count, dtype=np.uint64), np.zeros(count), 2 * math.pi * np.array([-3, -2, -1, 1, 2, 3])[:, None]
    for c, v, w in sorted(terms, key=lambda x: -x[0] * x[1]):
        u = ((j * np.uint64(w % 2 ** 64)) % np.uint64(size << 30) / (size << 30) + 0.5) % 1 * 2 * math.pi - math.pi
        logs = logs + c * (-v * u * u / 2 + np.log1p(np.exp(-v * k * (k + 2 * u) / 2).sum(0)) - math.log1p(np.exp(-v * k * k / 2).sum()))
        j, logs = j[logs > -90], logs[logs > -90]
    j = j.astype(np.int64)
    value = np.exp(logs) * np.sinc(j / size) * np.where(j > 0, 2, 1)
    return fft.fft(np.bincount(j % size, value, size)).real[np.arange(-top, top + 1)] / size


def tables(job):
    """The listed deviation of each part, the log-ratios of the masses for each form, and the figures of part 1."""
    r, gain = job
    forms = {x: classes(r, x, gain) for x in ("made", "dealt", "wider")}
    sd, ratio, shown = [listed(x) for x in forms["made"]], {}, []
    for p in (0, 1):
        top = int(REACH * sd[p])
        x = np.abs(np.arange(-top, top + 1))
        normal = ndtr((0.5 - x) / sd[p]) - ndtr((-0.5 - x) / sd[p])
        found = {name: masses(terms[p], top) for name, terms in forms.items()}
        ratio.update({(name, p): np.concatenate([[0], np.log(y / normal), [0]]) for name, y in found.items()})
        most = lambda y, z: np.abs(np.log(y / z))[x < 6 * sd[p]].max()
        shown.append((found["made"] @ x ** 2 / (normal @ x ** 2) - 1, most(found["made"], normal), most(found["dealt"], normal), most(masses(forms["made"][p], top, 2 ** 20), found["made"])))
    return sd, ratio, shown


def gammas(x, r, gain=1.0):
    z = fft.ifft((x[..., :128] + 1j * x[..., 128:]) * kc.TWIST, norm="forward")
    return ((z.real ** 2 + z.imag ** 2) / (divisors(r) * (gain * r.scale) ** 2)[:, None]).sum(-2)


def mixture(r, gain, sd):
    """For each polynomial the mean of its term of Gamma at a root; the tilts exp(a Gamma), their log-norms, and shares fitted by
    cross-entropy on the rests nearest the bound."""
    w = 256 * np.array(sd)[PART] ** 2 / (divisors(r) * (gain * r.scale) ** 2)
    a, rng = np.linspace(-6, 0.88, TILTS) / w.max(), np.random.default_rng(r.no)
    norm, share, high = np.log1p(-np.outer(a, w)).sum(1), np.exp(-8 * (a * w.max()) ** 2), a * w.max() > 0.3
    for _ in range(16):
        share /= share.sum()
        pick = a[rng.choice(TILTS, (4000, 128), p=share)]
        g = sum(x * rng.standard_gamma(c, pick.shape) / (1 - pick * x) for x, c in zip(*np.unique(w, return_counts=True)))
        value = needs(g * (1 + 1 / (12 * min(sd) ** 2)), r) / r.big_b ** 2
        base = np.exp(g[value >= min(np.quantile(value, 0.9), 1)][..., None] * a + norm)
        weight, best = np.exp(-np.log(base @ share).sum(1)), share
        for _ in range(8):
            best = np.einsum("i,ijk->k", weight / weight.sum(), base * best / (base @ best)[..., None]) / 128
        share = 0.998 * (0.6 * best + 0.4 * share) + 0.002 * high / high.sum()
    return w, a, norm, share / share.sum()


def sample(job):
    """Log-weights under the normal and the three integer forms, the score over B^2, and the verdicts of both checks near the bound."""
    r, gain, (sd, ratio, _), (w, a, norm, share), seed, count = job
    rng, out, near, top = np.random.default_rng([r.no, seed]), [], [], [(len(ratio["made", p]) - 1) // 2 for p in (0, 1)]
    for _ in range(count // 2000):
        size = np.sqrt(128 / (1 - a[rng.choice(TILTS, (2000, 1, 128), p=share)] * w[:, None])) * np.array(sd)[PART][:, None]
        c = (rng.standard_normal(size.shape) + 1j * rng.standard_normal(size.shape)) * size
        g = ((c.real ** 2 + c.imag ** 2) / (divisors(r) * (gain * r.scale) ** 2)[:, None]).sum(1)
        base = -np.log(np.exp(g[..., None] * a + norm) @ share).sum(1)
        u = fft.fft(c) / 128 * kc.TWIST.conj()
        x = np.rint(np.concatenate([u.real, u.imag], -1)).astype(np.int64)
        at = [np.clip(x[:, PART == p], -top[p], top[p]) + top[p] for p in (0, 1)]
        score = needs(gammas(x, r, gain), r) / r.big_b ** 2
        out.append([base] + [base + sum(ratio[name, p][at[p]].sum((1, 2)) for p in (0, 1)) for name in ("made", "dealt", "wider")] + [score])
        near = sorted(near + [(abs(score[i] - 1), score[i] > 1, x[i]) for i in np.argsort(np.abs(score - 1))[:12]], key=lambda y: y[0])[:12]
    row = reference.Row(r.no)
    return np.concatenate(out, 1), [(y[0], y[1], reference.key_check(row, y[2], r.scale) is None) for y in near * (gain == 1)]


def whole(job):
    """For each key: its failed rests at each level, and the mean squares of a coefficient in both parts."""
    r, seed, count = job
    key, rng, v, out = kc.Key(r, False), np.random.default_rng([r.no, seed, 1]), kg["variances"](r.t, r.n, r.widths), []
    key.beta = dict(zip(kg["kinds"](r.t, r.n, r.signers), kg["weights"](r.t, r.n, r.signers)))
    key.diff = kc.differences(r, key.beta)
    for _ in range(count):
        values = np.vstack([np.hstack([kc.gaussian(rng, v[g][p] / 2 ** 16, comb(r.n, g + 1)) for p in PART]) for g in range(r.m)])
        x = np.vstack([key.rests(i, values, np.zeros(3840, np.int64)) for i in range(r.n)]).reshape(-1, 15, 256)
        score = needs(gammas(x, r), r) / r.big_b ** 2
        out.append([(score > f * f).sum() for f in LEVELS] + [(x[:, PART == p] ** 2).mean() for p in (0, 1)])
    return out


failed = []


def check(ok, text):
    print(("ok    " if ok else "FAIL  ") + text)
    failed.extend([] if ok else [text])


if __name__ == "__main__":
    small = next(r for r in NARROWER if r.t == 7)
    cases = [(r, 1.0) for r in NARROWER] + [(small, 0.7)]
    with Pool(4) as workers:
        found = workers.map(tables, cases, 1)
        fitted = workers.starmap(mixture, [(*x, y[0]) for x, y in zip(cases, found)], 1)
        drawn = workers.map(sample, [(*x, y, z, seed, DRAWS // 4) for x, y, z in zip(cases, found, fitted) for seed in range(4)], 1)
        made = np.concatenate(workers.map(whole, [(small, seed, KEYS // 4) for seed in range(4)], 1))
    name = lambda r, gain: "%d %s" % (r.no, r.name) if gain == 1 else "control, %d at %.1f times the widths" % (r.no, gain)
    print("1. row | scale; listed deviations of a scaled coefficient | in both parts: true variance over the listed one, less 1 | largest log-ratio of masses within 6 deviations,"
          " generated | dealt | largest change at half the frequencies")
    size = lambda x: "%.0e" % x if abs(x) > 1e-6 else "under 1e-6"
    for (r, gain), (sd, _, shown) in zip(cases, found):
        check(max(x[3] for x in shown) < 1e-6 and (max(x[1] for x in shown) < 1e-5) == (gain == 1),
              "%s | %d; %.2f, %.2f | %s" % (name(r, gain), r.scale, *sd, " | ".join(", ".join(size(x[j]) for x in shown) for j in range(4))))
    print("2. row | rests | bound on a failed key: generated; dealt; normal on the same draws | glaze_joined_rows.out | generated, at 0.99 B; at 0.97 B | control, 1% more variance"
          " | draws nearest the bound: failed, equal verdicts, of; largest distance of the score over B^2 from 1")
    stored, bound = open(os.path.join(HERE, "glaze_joined_rows.out")).read(), {}
    for i, (r, gain) in enumerate(cases):
        x, near = np.concatenate([y[0] for y in drawn[4 * i:4 * i + 4]], 1), [z for y in drawn[4 * i:4 * i + 4] for z in y[1]]
        terms = lambda j, f=1: r.rests * np.exp(x[j]) * (x[4] > f * f)
        error = lambda y: y.std() / sqrt(len(y))
        both = lambda j, f=1: (terms(j, f).mean(), error(terms(j, f)))
        normal, generated, dealt, wider = (terms(j).mean() for j in range(4))
        bound[r.no, gain] = [both(1, f) for f in LEVELS], max(generated, dealt)
        if gain == 1:
            old, apart = map(float, re.search(r"%d %s.* (\S+) \+- (\S+);" % (r.no, r.name), stored).groups())
            check(abs(generated / normal - 1) < 1e-3 and abs(dealt / normal - 1) < 1e-2 and abs(generated - old) < 3 * math.hypot(apart, error(terms(1))) and wider > 1.5 * generated and all(y[1] == y[2] for y in near),
                  "%s | %d | %.5f +- %.5f; %.5f +- %.5f; %.5f +- %.5f | %.4f +- %.4f | %.4f +- %.4f; %.2f +- %.2f | %.4f +- %.4f | %d, %d, %d; %.0e"
                  % (name(r, gain), r.rests, *both(1), *both(2), *both(0), old, apart, *both(1, 0.99), *both(1, 0.97), *both(3),
                     sum(y[1] for y in near), sum(y[1] == y[2] for y in near), len(near), max(y[0] for y in near)))
        else:
            gap = terms(1) - terms(0)
            check(abs(gap.mean()) > 10 * error(gap), "%s | %d | %.5f +- %.5f on integers, %.5f +- %.5f normal on the same draws; difference %.6f +- %.6f" % (name(r, gain), r.rests, *both(1), *both(0), gap.mean(), error(gap)))
    pair, spread = bound[221, 1][1] + bound[225, 1][1], math.hypot(bound[221, 1][0][0][1], bound[225, 1][0][0][1])
    check(-log2(1 - pair - 3 * spread) < 0.03, "a list of 221 with 225 fails with chance at most %.4f +- %.4f, so log2 R is at most %.4f bit, and %.4f at three errors more" % (pair, spread, -log2(1 - pair), -log2(1 - pair - 3 * spread)))
    print("3. level of B | failed rests in %d whole keys of row %d | per key; error | part 2 | keys with a failed rest" % (len(made), small.no))
    for j, (f, (mean, apart)) in enumerate(zip(LEVELS, bound[small.no, 1][0])):
        y = made[:, j]
        check(abs(y.mean() - mean) < 3 * math.hypot(y.std() / sqrt(len(y)), apart), "%.2f | %d | %.4f; %.4f | %.4f | %d" % (f, y.sum(), y.mean(), y.std() / sqrt(len(y)), mean, (y > 0).sum()))
    due = [x * x + 1 / 12 for x in found[cases.index((small, 1.0))][0]]
    check(all(abs(made[:, 3 + p].mean() / due[p] - 1) < 1e-3 for p in (0, 1)), "mean squares of a scaled coefficient %.2f and %.2f, for %.2f and %.2f" % (*made[:, 3:].mean(0), *due))
    print("all conditions and controls hold" if not failed else "A CONDITION OR A CONTROL FAILS")
