"""Pingo's cost model in the three formats of FIPS 204, and the price of reading a Gaussian key as a stock key plus noise."""
import _pingo
import _wider_check as Wd
from _few import SETS, _fit, at_rounds, session, z_rate
from _pingo import *
from _shared_lack import beyond, high, low, totals

# nearer_caps.py: the cap of the key check at the tails 10^-1 to 10^-10, by the load on the first part
CAP = {65: CAPS,
       87: {0.03: (1.370, 1.421, 1.458, 1.489, 1.517, 1.543, 1.566, 1.588, 1.609, 1.630), 0.1: (1.346, 1.391, 1.425, 1.455, 1.481, 1.505, 1.526, 1.546, 1.567, 1.586),
            0.2: (1.315, 1.357, 1.390, 1.416, 1.439, 1.461, 1.480, 1.498, 1.515, 1.532), 0.35: (1.283, 1.319, 1.345, 1.368, 1.389, 1.408, 1.425, 1.442, 1.457, 1.472),
            0.5: (1.276, 1.311, 1.338, 1.360, 1.379, 1.397, 1.413, 1.428, 1.443, 1.456)},
       44: {0.1: (1.483, 1.559, 1.615, 1.660, 1.703, 1.742, 1.777, 1.814, 1.846, 1.877), 0.2: (1.440, 1.505, 1.553, 1.594, 1.632, 1.668, 1.701, 1.731, 1.761, 1.790),
            0.35: (1.392, 1.446, 1.487, 1.523, 1.556, 1.587, 1.613, 1.639, 1.663, 1.686), 0.5: (1.374, 1.426, 1.466, 1.500, 1.527, 1.554, 1.579, 1.601, 1.623, 1.644)}}
SMOOTH = {65: (32 * 1183**2, 1200**2), 87: (32 * 941**2, 960**2), 44: (4 * 930**2, 950**2)}
GRIDS = {65: (range(95000, 140001, 2500), range(18000, 27001, 250)), 87: (range(95000, 140001, 2500), range(17000, 26001, 250)), 44: (range(22000, 38001, 750), range(12000, 19501, 250))}
CURVE = {n: _fit.hint_curve(n)[0] for n in SETS}


def cap_of(name, load, tail):
    loads = sorted(CAP[name])
    return float(np.interp(load, loads, [np.interp(-np.log10(tail), range(1, 11), CAP[name][x]) for x in loads]))


def variances(active, first, second, bits_): return first**2 // active, second**2 // active - ceil(4.0**(23 - bits_) / 12)


def reserve(name, v1, v2): return max(SMOOTH[name][1] / v2, SMOOTH[name][0] / v1, 1 / 99 if name != 65 else 0)


def pad_in(name, active, rests, variance, key, first, second, bits_, slack=1.002):
    """(B, chance that the format passes), for 98% of keys passing the check on this many rests."""
    ps, (v1, v2) = SETS[name], variances(active, first, second, bits_)
    if v2 < 2 * SMOOTH[name][1] or v1 > 6.2**2 * v2:
        return None
    one, two = ps.n1 * variance * key[0]**2 / v1, ps.n2 * variance * key[1]**2 / v2
    squared = ps.tau * cap_of(name, one / (one + two), 0.02 / rests) * (one + two)
    return sqrt(squared * slack / (1 - reserve(name, v1, v2))), CURVE[name](second) * z_rate(ps, first) - _fit.MARGIN


def adder_w(active, width):
    total, carries = 0, 0
    for _ in range(width - 1):
        carries = (active + carries) // 2
        total += carries
    return total


def seeds_schedules(name, signers, f, active, top, passes, n, bits_, load=None, checks=1.0, windows=None, pool=1000):
    """The schedules of _pingo.py in the format 'name': (rounds, sent, K, received, with f readers, after the message, attempts used).
    Rounds and the bytes sent after the message hold on a ready pool, with spare commitments ready."""
    ps, width = SETS[name], 13
    cells, response, share = ps.n2 * bits_ / 8, ps.n1 * 23 / 8, load or active / signers
    coin = (2 * (11 + 46 + 4) + (n - 1) + adder_w(active, width) + width) / 8
    count = pool * (206 + n - 1 + adder_w(active, width) + width - 1)
    levels = next(l for l in range(1, 20) if 8**l > count)
    values = 2 * -(-(count + 1) // 8**(levels - 1)) - 2 + 14 * (levels - 1) + 1
    kappa, sets = 128 * bits(14, signers, f, _pingo.width(signers, f, active)) / 8, windows or (6 if load else 1 if active == signers else signers)  # windows: active sets in a pool
    own = sets * share / checks  # each member of each active set sends one masked kappa
    pool_up, pool_down = 64 + 32 * values + 32 * (signers - 1) + own * kappa, 32 * signers + 32 * values + 32 + (sets * active - own) * kappa + 32 * (f + 1)
    body = sum(proof_bytes(signers, f, active))
    p, out, c = exp(-top) * -expm1(-WINDOW), [], checks
    for K in map(int, np.unique(np.geomspace(1, 5 / p + 4, 40).astype(int))):
        proof = body + 32 + 64 * ceil(log2(K))
        up = (share * (cells + 2) + c * (coin + pool_up / pool), share * (proof + response) + c * 32 * (f + 1), share * 176 + (c - share) * (f + 1) * 32)
        down = (share * cells + c * (coin + pool_down / pool), (c * active - share) * proof + c * (2 * active + 50), active * (128 * c + share * 48) + 70 * c)
        few = f * share * proof + (c * active - share - f * share) * 512 + c * (2 * active + 50)
        for blocks, want in ((1, 1), (2, 1), (2, 2), (3, 2), (3, 3), (4, 2), (4, 3), (4, 4)):
            run = lambda per, call, fixed: session(blocks, 1 - (1 - p)**K, passes, (K * per + fixed) / 1000, call / 1000, 0, 2, 2, want)
            out.append((*run(*up), K, run(*down)[1], run(down[0], few, down[2])[1], run(share * 2, up[1], up[2] - share * 128)[1], run(1000, 0, 0)[1]))
    return Wd.hull(out)


def dealt_schedules(name, design):
    """The dealt check of _wider_check.py, with the cells and the response of the format."""
    def f(top, passes, n, bits_):
        ps = SETS[name]
        Wd.cell, Wd.RESPONSE = (lambda b: (ps.n2 * b / 8, 4.0**(23 - b) / 12)), ps.n1 * 23 / 8000
        return Wd.hull(design.schedules(top, passes, n, bits_))
    return f


def fit_any(name, active, f, rests, variance, key, sched, cells=(9, 10, 11, 12), over=margin, slack=1.002, precise=True, rounds=5, at=None):
    """The widths and cells with the fewest bytes sent at five rounds (or those named by 'at'), with B and the level rounded up."""
    cheats, ratio, ps = min(f, active - 1), 9.5, SETS[name]
    for _ in range(1 if at else 2):
        rough = []
        for bits_ in ([at[2]] if at else cells):
            for first in ([at[0]] if at else GRIDS[name][0]):
                for second in ([at[1]] if at else GRIDS[name][1]):
                    got = pad_in(name, active, rests, variance, key, first, second, bits_, slack)
                    if got and got[1] > 0.3:
                        rough.append(((exp(ratio * got[0] * sqrt(active)) * 1.6 * (ps.n2 * bits_ / 8 + 60) / 1000 + 3.5 + ps.n1 * 23 / 8000) / got[1]**1.4, got[0], got[1], first, second, bits_))
        _, b, passes, first, second, bits_ = min(sorted(rough)[:60:4], key=lambda x: at_rounds(sched(ratio * x[1] * sqrt(active), x[2], 16, x[5]), rounds) or np.inf)
        b = ceil(b * 1e4) / 1e4
        top = level(active, cheats, b, MASS, over=over(b))
        ratio = top / (b * sqrt(active))
    if precise:
        top, n, z = exact(active, cheats, b)
    else:
        top, z = ceil(top * 100) / 100, None
        n = Wd.fast_chain(active, cheats, b, top, over(b))
    return dict(b=b, top=top, n=n, z=z, passes=passes, first=first, second=second, bits=bits_, points=sched(top, passes, n, bits_), active=active, cheats=cheats,
                attempts=exp(top) / -expm1(-WINDOW) / passes, centred=at_rounds(sched(0.88 * top, passes, n, bits_), rounds))


def ramp_var(active, parties, f):
    sizes = range(1, parties - f) if active == f + 1 else [s for s in (2, 3) if s < parties - active + 1]
    return 1.01 * rest(active, active, parties, f, sizes)


def show(label, r):
    pts = r["points"]
    s = "; ".join("-" if x is None else f"{x:.1f}" for x in (at_rounds(pts, k) for k in (4.5, 5, 6, 8)))
    print(f"{label} | {r['first']}; {r['second']} | {r['bits']} | {r['b']:.4f} | {r['top']:.2f} | {r['n']} | {r['passes']:.3f} | {r['attempts']:.1f} || {s} | "
          + ", ".join(f"{other(pts, 5, k):.1f}" for k in (3, 4, 5, 6)) + f" | centred {r['centred']:.1f}", flush=True)


def classes(a, m, c):
    """m times the mass of each class modulo m under the discrete Gaussian of deviation a and centre c, by Poisson summation."""
    k, j = np.arange(-30, 31), np.arange(-6, 7)
    top = np.exp(-2 * (pi * a * k / m)**2) @ np.cos(2 * pi * np.outer(k, np.arange(m) - c) / m)
    return top / (np.exp(-2 * (pi * a * j)**2) @ np.cos(2 * pi * j * c))


def lift(parts, m, level_):
    """(bits lost, order, log2 of the factor K^(1/order)) at an advantage of 2^-level_, for parts (deviation, coefficients), at the worst centre."""
    orders, centres = np.geomspace(1.2, 1e5, 700), np.arange(33) / 64
    total = 0
    for a, n in parts:
        x = np.log(np.array([classes(a, m, c) for c in centres]))[None] * orders[:, None, None]
        peak = x.max(axis=2)
        total = total + n * (peak + np.log(np.exp(x - peak[..., None]).mean(axis=2))).max(axis=1)
    bits_ = (level_ + total / log(2)) / orders
    i = bits_.argmin()
    return bits_[i], orders[i], total[i] / log(2) / orders[i]
