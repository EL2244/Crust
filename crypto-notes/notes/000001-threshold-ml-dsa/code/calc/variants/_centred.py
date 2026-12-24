"""The pass of the format on a centred row of ML-DSA-65, as measured under the rule of specs/glaze-centred.md (proofs/glaze-centred.md, Table 5).
It reads code/glaze/centred/runs/grid.txt, with three keys and 3,000 attempts per point. centred_runs.py tests the constants below against the runs."""
from pathlib import Path

import numpy as np
from scipy.interpolate import RegularGridInterpolator
from scipy.special import ndtr, ndtri

# the chance that the hints pass, by the total deviation of five rows (22,000 to 33,000) and of the centred row (30,000 to 70,000)
RUNS = Path(__file__).resolve().parents[2] / "glaze/centred/runs"
report = lambda name: [x.split() for x in (RUNS / name).read_text().splitlines() if x[:1].isdigit()]
_passes = {tuple(map(int, x[3:6])): float(x[6]) for x in report("grid.txt") if x[:3] == ["65", "centred", "4096"]}
RATE = [[round(sum(_passes[key, five, row] for key in (1, 2, 3)) / 3, 4) for row in range(30000, 70001, 10000)] for five in range(22000, 33001, 1000)]
_probit = RegularGridInterpolator((np.arange(22000., 33001, 1000), np.arange(30000., 70001, 10000)), ndtri(RATE), bounds_error=False, fill_value=None)
OFFSET = 41400      # the offset on the first polynomial of z, as a deviation that returns the measured pass of the box there
inside = lambda s: 1 - 2 * ndtr(-524092 / s)
hints = lambda five, row: ndtr(_probit(np.broadcast_arrays(five, row)))[()]
even = lambda five: ndtr(np.interp(five, range(22000, 33001, 1000), [ndtri(sum(_passes[key, x, x] for key in (1, 2, 3)) / 3) for x in range(22000, 33001, 1000)]))      # the row as wide as the others
box = lambda first: inside(first) ** 1024 * inside(np.hypot(first, OFFSET)) ** 256
# For openings in stages: hints() of _rime_capped.py on five rows at WIDER times their deviations and 4,096 offsets, with spent(row)
# more hints. In one stage this returns the measured gain in width over a plain row (reject_term_bytes.py checks it). 57,000 is the measured rest of the centred row.
# spent() is under the measured 0.7 to 1.3 hints, and WIDER takes up the rest.
WIDER = 1.04
spent = lambda row: round(float(512 * ndtr(-261888 / np.hypot(57000, row))), 2)


def raised(cap, load, wide):
    """The cap of a key check at three widths, from its cap at two. load: the share of the first part; wide: the variance of five rows over that of the
    centred row. The power is fitted to samples of keys, and centred_pass.py tests the B that it gives."""
    spread = lambda w: load ** 2 / 5 + (1 - load) ** 2 * (5 + w * w) / (5 + w) ** 2
    return 1 + (cap - 1) * (spread(wide) / spread(1)) ** 0.57


def pads(active, variance, key, cap, rounding, slack, margin, least=0.0):
    """Rows (B, chance that the format passes, three total deviations) of a padded test on a grid of widths. cap: the cap at two widths, by the load.
    B meets both conditions of Glaze's key check: the reserve for smoothing, and a pad of deviation at least 'least'."""
    first, five, row = (x.ravel() for x in np.meshgrid(np.arange(95000, 145001, 2500), np.arange(22000, 33001, 500), (40000, 50000, 60000)))
    v1, v2, v0 = first ** 2 / active, five ** 2 / active - rounding, row ** 2 / active - rounding
    keep = v2 >= 2 * 1200 ** 2
    first, five, row, v1, v2, v0 = (x[keep] for x in (first, five, row, v1, v2, v0))
    one, two = 1280 * key[0] ** 2 / v1, 256 * key[1] ** 2 * (5 / v2 + 1 / v0)
    load, knots = one / (one + two), np.linspace(0, 1, 101)
    squared = 49 * variance * raised(np.interp(load, knots, [cap(x) for x in knots]), load, v2 / v0) * (one + two)
    b = np.sqrt(np.maximum(squared * slack / (1 - np.maximum(1200 ** 2 / v2, 32 * 1183 ** 2 / v1)), squared + least ** 2))
    return list(zip(b.tolist(), (hints(five, row) * box(first) - margin).tolist(), first.tolist(), five.tolist(), row.tolist()))
