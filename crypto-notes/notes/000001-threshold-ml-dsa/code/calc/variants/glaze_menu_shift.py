#!/usr/bin/env python3
"""What rests at the edge of the key check cost in passes of the format (proofs/glaze-menu.md, section 3, on false lists).
Run: python3 glaze_menu_shift.py   (from code/calc/variants; needs numpy, scipy, mpmath and numba; about three minutes on four cores)

The summed response is centred on c times the key less the rests. Each of T' honest rests has a length of B deviations of one nonce at most, so they move it by sqrt(T') B deviations of the sum at most,
or 1% more beside the narrower nonce of a host. A list can line up with the key, so the script adds the mean length of c s, and gives each move the sum of both lengths in one of seven placements.
An attempt takes uniform cells, a uniform t0 and the true steering with its hashes. The chance that hints and box pass is then computed for normal noise at the deviations of the row, with and without the move.
A list is fixed before t0 and before the nonces, so the move is c times a vector that is drawn apart from them. Both signs count alike, since c with t0 scores as -c with -t0.
All attempts weigh the same, where a call takes the passing attempt of least score.
Controls: the pass with no move meets the rate of the row, and moves that read t0 or the nonces, which a list cannot do, cost 0.5% or more, where the others stay under 0.1%.
"""
from multiprocessing import Pool

from scipy.special import ndtr

import _glaze_menu_steer_measure as measure
import _glaze_menu_steer_rule as rule
from _glaze_menu_join import LISTED, STEPS, Q, made, np, sqrt, steer
from _group_keys import W as NOISE
from glaze_joined_rows import check, failed

ROWS = {"and sums": made(0, *STEPS[0][1:6], **STEPS[0][6]), **{x[0]: made(*x) for x in LISTED if x[1] != "K"}}
rests = lambda r: r.signers * r.big_b * sqrt(r.variances[0] + 256) / r.dev1
key = lambda r: [25 * (float(r.key.alpha[1]) * (a / 9000) ** 2 + NOISE + 1 / 12) for a in r.rho]  # the variances of the key, as in _glaze_menu_checks.py
length = lambda r: rests(r) + sqrt(256 * r.fmt.tau * (r.fmt.l * key(r)[0] / r.dev1 ** 2 + key(r)[1] * ((r.fmt.k - 1) / r.dev2 ** 2 + 1 / r.dev0 ** 2)))
RUN, KEYS, EACH = ("and sums", 451), 16, 25
PLACES = ("all polynomials", "column 0", "one plain row", "the centred row", "one coefficient of the vector, on a plain row", "one place of column 0", "one place of a plain row")
CONTROLS = ("along c t0", "toward the nearest edges")


def passes(r, ps, u, v):
    top = 2 ** 19 - 196
    box = np.prod(ndtr((top - u) / r.dev1) - ndtr((-top - u) / r.dev1))
    return box * (1 - measure.fails(v, np.array([r.dev2]), np.array([r.dev0]), ps.omega)[0, 0])


def moves(ps, c, ct0, v, dev, rng):
    """Directions in units of the deviations, on the first part and then on the second, whose row 0 is the centred one."""
    n1, out = ps.n1, np.zeros((len(PLACES) + len(CONTROLS), ps.n1 + ps.n2))
    times = lambda count: measure.times(c, np.rint(1e6 * rng.standard_normal(256 * count)).astype(np.int64))
    out[0], out[1, :256], out[2, n1 + 256:n1 + 512], out[3, n1:n1 + 256] = times(ps.l + ps.k), times(1), times(1), times(1)
    out[4, n1 + 256:n1 + 512] = rule.turn(c, rng.integers(512))
    out[5, rng.integers(256)] = out[6, n1 + 256 + rng.integers(256)] = 1
    out[7, n1:] = ct0 / dev[n1:]
    out[8, n1:] = np.sign(v) * np.exp(-((261888 - np.abs(v)) / dev[n1:]) ** 2 / 2)
    return out / np.linalg.norm(out, axis=1, keepdims=True)


def job(x):
    name, seed = x
    r, ps, rng = ROWS[name], rule.ML.SETS[65], np.random.default_rng(seed)
    t0 = rng.integers(-4095, 4097, ps.n2)
    if r.opt.rule[0] == "wide":
        (count, vectors), m = steer.SHAPES[r.opt.rule[1]], r.opt.rule[2]
        pick = rule.Wide(ps, t0, r.dev2, r.signers, rule.stored()[:vectors], counts=(count, m, rule.TOP))
    else:
        pick = rule.Rule(ps, t0, r.dev2, r.signers)
    dev, out = np.repeat([r.dev1] * ps.l + [r.dev0] + [r.dev2] * (ps.k - 1), 256), []
    for _ in range(EACH):
        cells = rng.integers(0, 2048, ps.n2)
        _, ct, u, w1 = pick.steer(rng.bytes(64), cells)
        hi, lo = rule.ML.decompose(ps, (4092 * cells + 2046 * r.signers + rule.ML.mat_vec(pick.ahat, u % Q, rule.ML.ZETAS)) % Q)
        c = rule.ball(np.frombuffer(rule.hashlib.shake_256(ct).digest(408), np.uint8).astype(np.int64), ps.tau)
        ct0 = measure.times(c, t0)
        v = lo - 523776 * ((w1 - hi + 8) % 16 - 8) + ct0
        at = lambda a: passes(r, ps, u + a[:ps.n1], v + a[ps.n1:])
        ways = length(r) * dev * moves(ps, c, ct0, v, dev, rng)
        out.append([at(0 * dev)] + [(at(a) + at(-a)) / 2 for a in ways[:len(PLACES)]] + [at(a) for a in ways[len(PLACES):]])
    return out


if __name__ == "__main__":
    print("1. The longest move on the rows with sums, in deviations, by the rests and with c s: " + "; ".join("%s %.3f, %.3f" % (n, rests(r), length(r)) for n, r in ROWS.items()))
    with Pool(4) as workers:
        runs = {n: np.concatenate(workers.map(job, [(n, 100 * i + s) for s in range(KEYS)], 1)) for i, n in enumerate(RUN)}
    for n, x in runs.items():
        r, count = ROWS[n], len(x)
        mean, error, model = x[:, 0].mean(), x[:, 0].std(ddof=1) / sqrt(count), r.rate[0] * np.prod(r.rate[2])
        print("2. row %s, deviations %d; %d; %d, a move of %.3f, %d attempts on %d keys" % (n, r.dev1, r.dev2, r.dev0, length(r), count, KEYS))
        check(abs(mean - model) < 3 * error + 0.01, "control: with no move the format passes with %.3f (error %.3f), for %.3f by the rate of the row" % (mean, error, model))
        for j, name in enumerate(PLACES + CONTROLS, 1):
            d = x[:, 0] - x[:, j]
            loss, spread = 100 * d.mean() / mean, 100 * d.std(ddof=1) / sqrt(count) / mean
            check(loss + 3 * spread < 0.1 if name in PLACES else loss - 3 * spread > 0.5, "%s%s: %.3f%% of the passes (error %.4f)" % ("control, " * (name in CONTROLS), name, loss, spread))
    print("all conditions and controls hold" if not failed else "A CONDITION OR A CONTROL FAILS")
    raise SystemExit(1 if failed else 0)
