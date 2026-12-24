"""The fits of the cap of Glaze's key check that the models of cost read: _capped_joint_glaze.py, atlas/joint-test-majority.py, capped_joint.py and
the scripts that price Glaze on stock pieces.

Run: python3 key_check_cap.py   (about five minutes)

By (K4) of specs/glaze.md a rest passes if mean + (44.76 / 49) sd of its weighed spectrum lies under the cap, here in units of the expected mean.
A rest with Gaussian coefficients has independent gamma variables at the 128 pairs of roots. The five polynomials of the first part carry a share of the
weighed energy and the six of the second part carry the rest. Beside a centred row one of the six has a smaller weight. Each fit is a parabola in the normal
quantile through seven quantiles, from 0.5 to 2e-5, of 1.5 million rests. Deeper tails extend it, and pingo_cap.py tests this down to 1e-10.
The four shapes of the first table are rough constants of the models, and no row has them. So the second table fits again at the shapes of Glaze's rows
(glaze_format.py and specs/glaze-centred.md), where the cap is higher. The models multiply B^2 by a slack of 1.005, and
glaze_key_check.py gives the chance that a key fails at the B of each row. The third draws 200,000 rests that are one stock piece, uniform on -4 to 4, and reads
the cap at the tail 0.02 / T for T rests. With one width in both parts the first part carries 0.01 to 0.06 of the energy, at total deviations of 100,000 to
140,000 and 20,000 to 27,000 and up to 25 signers.
"""
import re
import sys
from multiprocessing import Pool
from pathlib import Path

import numpy as np
from scipy.special import ndtri

import _capped_joint_glaze as GL
from glaze_format import FINER65, ROWS65

HERE, TAILS, SHOWN, checks = Path(__file__).resolve().parent, np.array([.5, .2, .05, 1e-2, 1e-3, 1e-4, 2e-5]), np.array([1e-2, 1e-3, 1e-4, 1e-6, 1e-9]), []
MODELS, ROWS = ((.42, None), (.45, .4), (.08, None), (.08, .4)), ((.33, None), (.36, None), (.39, None), (.5, .2), (.5, .3))
statistic = lambda g: g.mean(1) + 44.76 / 49 * g.std(1)
at = lambda co, tails: np.polyval(co, -ndtri(tails))


def check(name, holds):
    checks.append(bool(holds))
    print("ok  " if holds else "FAIL", name, flush=True)


def fit(share, weight=None, seed=2):
    rng, out, shape = np.random.default_rng(seed), [], (250000, 128)
    for _ in range(6):
        g = rng.gamma(5, 1, shape) * share / 5
        g += rng.gamma(6, 1, shape) * (1 - share) / 6 if weight is None else (rng.gamma(5, 1, shape) + weight * rng.gamma(1, 1, shape)) * (1 - share) / (5 + weight)
        out.append(statistic(g))
    return np.polyfit(-ndtri(TAILS), np.quantile(np.concatenate(out), 1 - TAILS), 2)


def shape(signers, first, five, row, bits):
    """(share of the first part, weight of the first row) for keys of widths (7.2, 1.475) at these total deviations."""
    v, v0 = (x * x / signers - (8380417 / 2 ** bits) ** 2 / 12 for x in (five, row))
    one, two = 1280 * 7.2 ** 2 * signers / first ** 2, 256 * 1.475 ** 2 * (5 / v + 1 / v0)
    return one / (one + two), v / v0


def typed(names):
    """All triples of the form of a fit in these scripts."""
    form = r"\((0?\.00\d+), ?(0?\.0\d+), ?(1\.\d+)\)"
    return [np.array(x, float) for name in names for x in re.findall(form, (HERE / name).read_text())]


if __name__ == "__main__":
    with Pool(4) as pool:
        *found, other = pool.starmap(fit, MODELS + ROWS + ((.42, None, 3),))
    fits = dict(zip(MODELS + ROWS, found))
    print("share of the first part; weight of a centred row | coefficients | cap at the tails 1e-2, 1e-3, 1e-4, 1e-6, 1e-9")
    for key in MODELS:
        print("%.2f; %s | %.8f %.7f %.7f | " % (key[0], key[1] or "none", *fits[key]) + " ".join("%.3f" % x for x in at(fits[key], SHOWN)))
    check("Glaze's model holds the first two fits", all(np.abs(fits[key] - GL.FIT[i]).max() < 1e-7 for i, key in enumerate(MODELS[:2])))
    known = lambda co: any(np.abs(co - fits[key]).max() < 1e-7 for key in MODELS)
    held = typed(("../atlas/joint-test-majority.py", "pingo_cap.py", "capped_joint.py", "capped_level.py", "term_rivals.py", "_rime_capped_rivals.py"))
    check("each fit that the other scripts hold is one of the four", len(held) > 2 and all(map(known, held)))
    check("control: another seed returns other digits, within 0.005 of the cap at 1e-4", not known(other) and abs(at(other - fits[MODELS[0]], 1e-4)) < .005)

    plain = [shape(r[2], r[3], r[4], r[4], bits)[0] for rows, bits in ((ROWS65, 10), (FINER65, 11)) for r in rows]
    cells = [[x.strip().replace(",", "") for x in line.split("|")[1:-1]] for line in (HERE.parents[2] / "specs/glaze-centred.md").read_text().splitlines()]
    centred = np.array([shape(*map(int, c[3:7]), 11) for c in cells if len(c) == 12 and c[0].isdigit() and int(c[0]) <= 21])
    print("shapes of the rows on ML-DSA-65: share %.3f to %.3f on %d rows with no centred row; share %.2f to %.2f and weight %.2f to %.2f on %d centred rows"
          % (min(plain), max(plain), len(plain), centred[:, 0].min(), centred[:, 0].max(), centred[:, 1].min(), centred[:, 1].max(), len(centred)))
    print("share; weight | cap at the same tails | the model's fit less this cap")
    for key in ROWS:
        print("%.2f; %s | " % (key[0], key[1] or "none") + " ".join("%.3f" % x for x in at(fits[key], SHOWN)) + " | " + " ".join("%+.3f" % x for x in at(fits[MODELS[bool(key[1])]] - fits[key], SHOWN)))
    under = [at(fits[MODELS[0]] - fits[key], SHOWN) for key in ROWS[1:3]]
    check("at the shares 0.36 and 0.39 the first fit lies %.3f to %.3f under the cap" % (-np.max(under), -np.min(under)), np.min(under) > -.02)

    rng, twist, parts = np.random.default_rng(3), np.exp(1j * np.pi * np.arange(256) / 256), []
    for _ in range(20):
        f = np.abs(np.fft.fft(rng.integers(-4, 5, (10000, 11, 256)) * twist)[:, :, 1:129]) ** 2 / (256 * 20 / 3)
        parts.append(np.stack([f[:, :5].mean(1), f[:, 5:10].sum(1), f[:, 10]], 1).astype(np.float32))
    first, five, last = np.concatenate(parts).transpose(1, 0, 2)
    tails = .02 / np.array([3, 5, 9, 13, 17, 25])
    sampled = lambda share, weight: np.quantile(statistic(share * first + (1 - share) * (five + weight * last) / (5 + weight)), 1 - tails)
    print("one stock piece: share; weight | cap for 3, 5, 9, 13, 17 and 25 rests | the third or fourth fit less this cap")
    over = {}
    for weight, key in ((1, MODELS[2]), (.4, MODELS[3]), (.2, MODELS[3])):
        for share in (.01, .03, .06):
            cap = sampled(share, weight)
            over[weight, share] = at(fits[key], tails) - cap
            print("%.2f; %.1f | " % (share, weight) + " ".join("%.3f" % x for x in cap) + " | " + " ".join("%+.3f" % x for x in over[weight, share]))
    above = np.concatenate([x for (weight, _), x in over.items() if weight == 1])
    check("with no centred row the third fit lies %.3f to %.3f above the cap of one stock piece" % (above.min(), above.max()), above.min() > 0)
    short = at(fits[MODELS[0]], tails) - sampled(.03, 1)
    check("control: the first fit lies %.2f to %.2f under it" % (-short.max(), -short.min()), short.max() < -.05)
    print("%d of %d checks hold" % (sum(checks), len(checks)))
    sys.exit(0 if all(checks) else 1)
