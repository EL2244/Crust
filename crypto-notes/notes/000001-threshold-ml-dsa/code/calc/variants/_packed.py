"""The model behind proofs/packed-responses.md: sizes of a packed response, grids, and schedules for local tests and for Pingo."""
from functools import lru_cache
from math import gcd

from scipy.stats import binom

import _centred
import _ramp
import _pingo
from _few import _fit
from _pingo import *

E = {"__name__": "eager", "__file__": str(Path(__file__).absolute().parent / "eager_proofs_costs.py")}
exec(Path(E["__file__"]).read_text().split("passes = lambda")[0], E)
block, hull = E["block"], E["hull"]
Q, SPAN, SMOOTH, PACK = 8380417, 2 * (2**19 - 196) - 1, 1.37, 1.005   # a residue modulo SPAN or more fixes a response; deviation over p1; digits in groups
PLAIN20 = 3.2                                                            # kB of a response masked modulo a prime of 20 bits
LATE = 1.01                                                              # under two listings Rime's own test raises ln M by 1%
GRIDS = (22, 24, 31, 32, 33, 44, 48, 62, 64)                             # L divides 2 gamma_2, and a grid has 16 L points
G5, KEPT, HARD = (54.7**.5, 2.23**.5), (51.47**.5, 2.165**.5), (7.04, 1.403)
SLOPE = {3: 6.625, 4: 6.0, 5: 5.625, 7: 5.1875, 9: 4.9375}
ON = {"stock": lambda nu: nu * (8.9 + 17 * nu), "gauss": lambda nu: nu * (8.3 + 27 * nu), "own": lambda nu: 9.7 * nu}   # ln M by the typical shift (rime_turns_costs.py)
TIGHT = lambda second: 1 / (1 + exp(-np.polyval(_ramp.FIT, second / 1e4)))   # hints fit at the filter 1,250, which matched tables and Rime's own test on a ramp key take


def moduli(sigma, denominators):
    p1 = next(p for p in range(int(sigma / SMOOTH), 2, -1) if all(p % d for d in range(2, int(p**.5) + 1)))
    return p1, next(m for m in range(-(-SPAN // p1), 10**6) if gcd(m, denominators * p1) == 1)


def packed(sigma, T, f, denominators):
    """kB: the high part of a worker, and the points of any signer."""
    p1, p2 = moduli(sigma, denominators)
    return 0.16 * log2(p2) * PACK, -(-1280 // (T - f)) * log2(p1) / 8e3 * PACK


def keep(sigma, L):
    """The chance that a draw of the first part is kept, on the grid of 16 L points."""
    return exp(-1536 * 2 * exp(-2 * pi**2 * (sigma * 16 * L / (Q - 1))**2))


def calls_of(p, c, K, want):
    """block() of eager_proofs_costs.py with no lazy attempt, in closed form: (chance to sign, rounds of calls, calls)."""
    tail, miss = binom.sf(np.arange(8 * want), K, p), (1 - c)**(want * np.arange(8))
    return -expm1(K * log(1 - p * c)), float(tail[::want] @ miss), float(tail.reshape(8, want).sum(1) @ miss)


def fitted(n, m, key, test, ln_m, v):
    """The factor that brings the model of ln M to a printed row of Rime, with its ln M at the variance v."""
    return ln_m / ON[test](sqrt(49 * m * (40 * key[0]**2 + 1536 * key[1]**2) / v))


def front(rows):
    out = []
    for r in sorted(rows, key=lambda x: (x[0], -x[1])):
        if r[1] > 0.55 and (not out or r[1] > out[-1][1] + 0.004):
            out.append(r)
    return out


@lru_cache(None)
def widths(n, m, key, test, rests, centred, rounding, table=None):
    """Rows (ln of one over a worker's pass, chance that the format passes, deviation of one first part, of one second part)."""
    out = []
    if test in ON:
        grid = [(f_, s_, r_) for f_ in range(95000, 135001, 5000) for s_ in range(22000, 33001, 500) for r_ in (40000, 50000)] if centred else [(0, s_, 0) for s_ in range(18500, 26001, 250)]
        for first, second, row in grid:
            v2 = second**2 / n - rounding
            v1, v0 = (first**2 / n, row**2 / n - rounding) if centred else (32 * v2, v2)
            one, two = 1280 * key[0]**2 / v1, 256 * key[1]**2 * (5 / v2 + 1 / v0)
            lift = sqrt(_centred.raised(1.4, one / (one + two), v2 / v0) / 1.4)
            fit = _centred.hints(second, row) * _centred.box(first) if centred else (TIGHT if test == "own" else HINTS)(second) * z_rate(PS, sqrt(n * v1))
            out.append((ON[test](lift * sqrt(49 * m * (one + two))), float(fit) - _fit.MARGIN, sqrt(v1), sqrt(v2)))
        return front(out)
    z, reserve = -ndtri(0.01 / rests), _ramp.RESERVE   # a matched table, as _ramp.py prices it; test is its slope
    slack = (1 + .027 * z + .31 * (1 + .115 * z + .005 * z * z)**.5) / 1.428
    for second in range(19000, 33001, 250):
        for first in range(105000, 140001, 2500):
            v2, v1, v0 = second**2 / n - rounding, first**2 / n, 50000**2 / n - rounding
            if v2 > 1.4 * reserve and v1 > 34 * reserve:
                wide = (v2 - reserve) / (v0 - reserve) if centred else 1
                one, two = 0.385 * (key[0] / 7.04)**2 * 32 / (v1 - 32 * reserve), 0.615 * (key[1] / 1.403)**2 / (v2 - reserve) * (5 + wide) / 6
                b = sqrt(346000 / 1.428 * _centred.raised(1.428 * slack, one / (one + two), wide) * m * (one + two))
                fit = _centred.hints(second, 50000) * _centred.box(first) if centred else (1 - 2 * ndtr(-_ramp.BOUND / first))**1280 * TIGHT(second)
                if not table or b <= table:   # a certified table serves shorter rests at its own B
                    b = table or b
                    out.append((test * b + b * b / 2, float(fit), sqrt(v1), sqrt(v2)))
    return front(out)


def busiest(T, n, senders, load, teams, work, carry, idle):
    """kB of the busiest party from its cost as a worker, as a carrier and as an idle approver, when 'senders' of the T send points,
    and the share of all turns in which a party that works the share 'load' of them carries.
    teams: (pairs, teams of three). Their idle members share the carrying so that the larger of the two means is least."""
    if not teams or not teams[1]:
        carries = (1 - load) * (senders - n) / max(1, T - n)
        return load * work + carries * carry + (1 - load) * idle, carries
    (pairs, threes), need = teams, senders - n
    x = (work - idle + 3 * need * carry / pairs) / (6 * carry * (threes / pairs + 2 / 3)) if carry else 0
    x = min(max(x, (need - pairs) / (2 * threes), 0), 1, need / (2 * threes))   # the share of their idle turns in which members of the larger teams carry
    return max(work / 2 + ((need - 2 * threes * x) / pairs * carry + idle) / 2, work / 3 + 2 / 3 * (x * carry + idle)), (need - 2 * threes * x) / pairs / 2


def local(T, f, n, load, m, key, test, rests, levers, denominators=30, approve=1.0, stretch=1.0, response=PLAIN20, table=None, teams=None, extra=0, least=1):
    """(two rounds, three and more): schedules (rounds, kB sent, note, kB received, sizes) of the busiest party. T take part, n work, and the row chooses
    how many send points. levers: c centred, p packed, g grid, j relisted. approve: the share of its idle turns in which a party approves.
    extra: kB more for each session. least: the fewest attempts in a session. Rounds hold with spare commitments ready, so a repeated session adds no round for them."""
    two, more, pk = [], [], "p" in levers
    for cells, rounding, L in ([(0.192 * log2(16 * L) * PACK + 0.002, 0, L) for L in GRIDS] if "g" in levers else [(1.92, ROUNDING, 0), (1.728, 4 * ROUNDING, 0)][:1 + ("9" in levers)]):
        for cost, c, s1, s2 in widths(n, m, key, test, rests, "c" in levers, rounding, table):
            if L and L != next(x for x in GRIDS if keep(s2, x) >= 0.06):   # the coarsest grid on which a draw is kept often enough
                continue
            own, idle, forms, draws = exp(-cost * stretch), approve * 0.032 * n, [], 0.002 * n * bool(L)
            late = min(own**LATE, 2**(-1 / (n - f))) if test in ON else own   # Rime's own test pays its mean over two listings, so M rises
            for senders in (range(n, T + 1) if pk else (n,)):
                high, point = packed(s1, senders, f, denominators) if pk else (response, 0)
                head = lambda p: f"{p**-n / c:.2f} attempts, widths {s1 * sqrt(n):.0f}; {sqrt(n * (s2 * s2 + rounding)):.0f}, pass {p:.3f}, format {c:.3f}, cells {cells:.2f}"
                note = f" on {16 * L} points, kept {keep(s2, L):.2f}" * bool(L) + f", p1 {moduli(s1, denominators)[0]}, p2 {moduli(s1, denominators)[1]}, high {high:.2f}, points {point:.2f} from {senders}" * pk
                forms.append((senders, high + 0.032 * (senders - 1) * pk + point, point, head(own) + note, head(late) + note + ", relisted"))
            for K in sorted({max(least, int(x)) for x in np.geomspace(1, 7 / (own**n * c), 45)}):
                s, lists = 1 - (1 - own**n * c)**K, -(-K // 32)   # a list holds two blocks and 64 attempts at most, so blocks above 32 take lists side by side
                runs = [(calls_of(own**n, c, K, want), calls_of(late**n, c, K, want) if "j" in levers and 2 * late**(n - f) <= 1 + 1e-9 else None) for want in (1, 2, 3)]
                down, asked = 0.13 + load * (0.112 * n + K * (cells + draws)), K * (0.048 + draws) + 0.064 * (n + 3)
                for senders, work, point, note, relisted in forms:
                    most = lambda *x: busiest(T, n, senders, load, teams, *x)
                    size = dict(K=K, kept=keep(s2, L) if L else 1, own=own, cells=cells, senders=senders)
                    sent, carries = most(0.178 + K * (cells + own * work), K * point, idle)
                    two.append((2 / s, (sent + extra) / s, note + f", K {K}", (down + carries * asked) / s, size))
                    for (win, rounds, calls), again in runs:
                        sent, carries = most(0.178 + K * cells + calls * work, calls * point, idle)
                        more.append(((2 + rounds) / win, (sent + extra) / win, note, (down + 0.07 * calls + carries * rounds * asked) / win, size))
                        if again:
                            win, rounds, calls = again
                            coin, stocks = 0.032 * (f + 1) * lists, -(-2 * K // 32)
                            got = 0.13 + load * (K * (cells + draws + 0.112 * n / 32) + 0.032 * (T - n) * (n <= 2 * f) * lists) + coin + 0.066 * stocks + 0.07 * calls
                            sent, carries = most(K * (cells + 0.176 / 32) + calls * work, calls * point, 0.032 * n * (n <= 2 * f) * lists)
                            more.append((1 + (1 + rounds) / win, (coin + sent) / win, relisted,
                                         (got + carries * rounds * (0.048 * K + stocks * (0.064 * (n + 1) + 32 * draws))) / win, dict(size, own=late)))
    return hull(two), hull(more)


def mixed(pts, rounds):
    """The two schedules whose mix sends least at this mean number of rounds, and the share of the second."""
    pairs = [(a, a, 0) for a in pts if a[0] <= rounds] + [(a, b, (rounds - a[0]) / (b[0] - a[0])) for a in pts for b in pts if a[0] <= rounds < b[0]]
    return min(pairs, key=lambda x: x[0][1] + (x[1][1] - x[0][1]) * x[2])


received = lambda pts, rounds: (lambda a, b, t: a[3] + (b[3] - a[3]) * t)(*mixed(pts, rounds))


@lru_cache(None)
def spectra():
    """Normal rests at the 128 roots: the first part, five rows of the second and its last row, each summed over its polynomials."""
    rng = np.random.default_rng(3)
    return rng.gamma(5, 1, (100000, 128)), rng.gamma(5, 1, (100000, 128)), rng.gamma(1, 1, (100000, 128))


@lru_cache(None)
def third_bound(load, rho, reserve, wide=1.0, top=0.002):
    """The factor on B^2 when Shape lifts kappa^2 so that it also bounds the first part of the spectrum over rho. wide: the weight of the last row beside the others.
    reserve: the share omega^2 by which the first bound already lifts kappa^2 over the spectrum.
    It is the ratio of the means over the largest values, a share 'top' of all. The tail stops there: it stands for the quantile that 98% of keys pass, where the lift is nearly the same."""
    first, five, last = spectra()
    one, two = load / 5 * first, (1 - load) / (5 + wide) * (five + wide * last)
    stat = lambda x: np.sort(x.mean(1) + 44.76 / 49 * x.std(1))[-int(top * len(x)):].mean()
    return max(1.0, float(stat(np.maximum(one + two, (1 - reserve) * one / rho)) / stat(one + two)))


exact_row = lru_cache(None)(exact)


def pingo(T, f, a, load, m, key, rests, levers, denominators=30, sets=None, scale=1.0, stretch=1.0, response=PLAIN20, checks=1.0, chosen=None, most=16, calls=(1, 2, 3)):
    """The row at the widths that send least at five rounds, and schedules with lazy and eager attempts. load and checks are shares of all blocks."""
    tail, rho, rows = 0.02 / rests, 0.25 if key == STOCK else 0.7, []
    for cells, rounding in ((1.92, ROUNDING), (1.728, 4 * ROUNDING)):
        if "c" in levers:
            found = [(b, c, first, five, row) for b, c, first, five, row in _centred.pads(a, m, key, lambda x: cap(x, tail), rounding, 1.002, _fit.MARGIN)]
        else:
            found = []
            for first in range(95000, 125001, 2500):
                for second in range(18500, 24001, 250):
                    v1, v2 = first**2 / a, second**2 / a - rounding
                    one, two = 1280 * key[0]**2 / v1, 1536 * key[1]**2 / v2
                    found.append((sqrt(49 * m * cap(one / (one + two), tail) * (one + two) * 1.002 / (1 - max(1200**2 / v2, 32 * 1183**2 / v1))), HINTS(second) * z_rate(PS, first) - _fit.MARGIN, first, second, second))
        rows += [(b * scale, c, first, second, cells, rounding, row) for b, c, first, second, row in front(found)]

    def lift(b, c, first, second, cells, rounding, row=None):
        share, v2, v0 = 1280 * key[0]**2 * a / first**2, second**2 / a - rounding, (row or second)**2 / a - rounding   # v0: the last row, which is wide if it is centred
        return third_bound(round(share / (share + 256 * key[1]**2 * (5 / v2 + 1 / v0)), 2), rho, round(max(1200**2 / v2, 32 * 1183**2 * a / first**2), 3), round(v2 / v0 * 20) / 20)

    def points(b, c, first, second, cells, rounding, row=None, top=None, n=13, most=0):
        if "p" in levers:
            b *= sqrt(lift(b, c, first, second, cells, rounding, row))
            high, point = packed(first / sqrt(a) * sqrt(1 - rho), T, f, denominators)
            keepers = 1 if a == T or sets is not None else min(1, (f + 1) / a)   # keepers are fixed if all are active or the sets are listed
            E["RESPONSE"] = high + keepers * 0.032 * (T - f - 1) + point * checks / load
        else:
            E["RESPONSE"] = response
        cells += 0.001 * ("p" in levers)   # the number of the try
        E["CELLS"] = cells
        E["pool_bytes"] = lambda t, f_, a_, n_, l_: pool_bytes(t, f_, a_, n_, l_) if sets is None else tuple(
            x - (6 - sets) * (l_ if i == 0 else a_ - l_) * 128 * bits(14, t, f_, _pingo.width(t, f_, a_)) / 8 * (i < 2) for i, x in enumerate(pool_bytes(t, f_, a_, n_, l_)))
        b = ceil(b * 1e4 - 1e-6) / 1e4
        z = None
        if top is None:
            top, n, z = exact_row(a, min(f, a - 1), b)
        own = None if sets is None and abs(load / checks - a / T) < 1e-9 else load / checks
        pts = [(x[0], x[1] * checks, x[2], x[3] * checks) for x in E["frontier"](T, f, a, top * stretch, c, n, own, most=most, calls=calls if most else (1,))]
        if z and not most:   # blocks side by side
            _pingo.RESPONSE, _pingo.CELLS, _pingo.pool_bytes = E["RESPONSE"], cells, E["pool_bytes"]
            pts = hull(pts + [(x[0], x[1] * checks, x[2], x[3] * checks) for x in schedules(T, f, a, top * stretch, c, n, own)])
        return b, top, n, z, pts
    best = chosen or min(rows, key=lambda r: at_rounds(points(*r, top=9.42 * sqrt(a) * r[0])[4], 5) or 1e9)
    b, top, n, z, lazy = points(*best)
    return dict(b=b, top=top, n=n, z=z, c=best[1], first=best[2], second=best[3], cells=best[4], lazy=lazy, all=hull(lazy + points(*best, most=most)[4]), response=E["RESPONSE"],
                moduli=moduli(best[2] / sqrt(a) * sqrt(1 - rho), denominators), lift=lift(*best))
