"""The length R of the line for the levers on the pooled pick (proofs/glaze-pooled-levers.md): the two models of _pooled_pick.py with their constants as arguments.
cut: the filter's cap on |c|^2 / tau; top: the cap on Gamma over its mean; rank: the share of admissible strings that is kept is 1/rank; wide: a circle of 4R, with units of R/2^14 and no factor 2 on the excess."""
import numpy as np
from functools import cache
import _pooled_pick as pp

SPREADS = {6: 0.42, 5: 0.40, 4: 0.36}      # 0.4 times the filter's cap on the root mean square, 1.05, 1.0 or 0.9


RANK = {8: 1.65, 4: 1.27, 2: 0.80, 1: 0.0}      # the mean of a normal value in its best eighth, quarter, half, and with no ranking


def setting(cut, top, wide, rank):
    pp.MU, pp.COMMON, pp.DIP = RANK[rank], RANK[rank] * 1.5 / 1.65, 1 - 0.08 * RANK[rank] / 1.65
    e = np.arange(0, cut + 0.01, 0.5)
    pp.DELTA, pp.LMASS = (top - (128 - top) / 127) / 128 * (e[1:] - 1), np.log((np.exp(-e[:-1]) - np.exp(-e[1:])) / (1 - np.exp(-cut)))
    pp.SPREAD, pp.CUT, pp.UNITS, pp.SHARE = SPREADS[cut], cut, 2 ** (14 if wide else 15), (1 if wide else 0.5)
    pp.spread.cache_clear()


def further(top):
    """Peaks beside the first that the cap of 0.4 on the deviation still allows, under a cap below 5.4."""
    if top >= 5.4:
        return 0, 0
    room_ = 20.48 / (top - 0.94) ** 2 - 1
    return (room_, top) if room_ >= 1 else (1, 0.94 + np.sqrt(room_) * (top - 0.94))


@cache
def room(v, K, D, cut=6, top=5.4, wide=False, rank=8):
    setting(cut, top, wide, rank)
    R, a0, cap, a = pp.spread(v, K, D)
    return max(R, pp.peak(v, K, a, 1.7 * R, top=top, more=further(top))), a0, cap, tuple(a)


def far(v, K, D, times, cut=6, top=5.4, wide=False, rank=8):
    R, _, _, a = room(v, K, D, cut, top, wide, rank)
    setting(cut, top, wide, rank)
    return pp.tail(v, K, D, list(a), times * R, top, more=further(top))


from pathlib import Path
from scipy.optimize import brentq
from scipy.special import ndtr, ndtri
exec((Path(__file__).resolve().parent / "pooled_pick_costs.py").read_text().split("\n\nok = True")[0].split('"""', 2)[2])

RATES = {("65", 4096): {8: [.998, .990, .956, .870, .716, .514], 4: [.997, .983, .937, .833, .665, .462], 2: [.994, .972, .911, .788, .607, .405]},
         ("65", 16384): {8: [.999, .994, .971, .907, .777, .588], 4: [.998, .990, .960, .880, .734, .538], 2: [.997, .984, .941, .844, .682, .482]},
         ("87", 4096): {8: [.999, .990, .948, .830, .623], 4: [.998, .984, .929, .793, .574], 2: [.995, .972, .895, .734, .506]},
         ("87", 16384): {8: [.999, .995, .968, .882, .706], 4: [.999, .990, .952, .843, .647], 2: [.997, .982, .926, .792, .579]}}
KITS["coarse"], TWINS["coarse"] = (12, 3, 9, 2, 10, 1, 2), 27
SAVED = dict(step=205, exact=590, tree=490, guard=54, coarse=85)      # MACs from copies of Delta t, under the rule on layouts


def format_rate(fmt, first, second, offsets, rank):
    bound = 524092 if fmt.name == "65" else 524168
    return float(ndtr(np.interp(second / 1e3, HINTS[fmt.name][0], ndtri(RATES[fmt.name, offsets][rank])) - LOWER) * inside(first, bound) ** (256 * (fmt.l - 1)) * inside(hypot(first, _centred.OFFSET), bound) ** 256)


def shape(fmt, widths, var, rests, first, second, t):
    """v, raised if need be to the floor of Lemma 5 of proofs/glaze-pooled-pick.md; the cap on Gamma that 99% of keys meet at all roots of all rests; and omega^2."""
    w, (a, b) = [x / 1000 for x in widths], (130, 27) if fmt.name == "65" else (110, 24.5)
    l = np.array([fmt.l * w[0] ** 2 / a ** 2, (fmt.k - 1) * w[1] ** 2 / b ** 2, w[1] ** 2 / 45 ** 2]); l /= l.sum()
    n = np.array([fmt.l, fmt.k - 1, 1]); cap = np.interp(-np.log10(0.01 / rests), range(1, 11), caps(tuple(n), tuple(l), 0.0))

    def tail(x):      # Chernoff with the factor of Bahadur and Rao
        s = brentq(lambda s: (l / (1 - s * l / n)).sum() - x, 0, (n / l).min() * (1 - 1e-9))
        return -(n * np.log1p(-s * l / n)).sum() - s * x - np.log(s * np.sqrt(2 * np.pi * (l * l / n / (1 - s * l / n) ** 2).sum()))
    raw = variance(fmt, widths, var, rests, first, second, t); v = max(raw, 0.0025 * t)
    return v, brentq(lambda x: tail(x) - np.log(0.01 / rests / 128), 1.5, 12) / cap * raw / v, float(gr.Row(fmt, widths, t, 25, t, first, second, 0, 0, 0, 11).omega2)


def release(t, travel):
    m = t + (6 if travel else 3)
    ups, prods, opens = (6 + 5 * m + -(-3 * m // 8), 9 * m, 2 * m + -(-3 * m // 8) + 6 + 3 * t) if travel else (4 + 4 * m, 3 * m, m + 4 + 3 * t)
    return ups * UP + prods * PR + opens * OP, prods


def cost(fmt, r, a0, p, K, D, short, t, block=1, levels=None, quick=False, first="fine", last="verdict", tree=False, wide=False, copies=False, offsets=4096, rank=8, pool=1000):
    """kB sent and received, nonces, rounds after the message with each nonce committed before it, seconds and the pool. first: fine, coarse or merged with the first level; last: verdict, none or travel."""
    levels = levels or [2] * int(np.log2(K))
    k = lambda x: kit(x, None) - copies * SAVED.get(x, 0)
    r = r / (1 - 2.1 / (64 if wide else 128)) if first == "coarse" else r
    phi, keys, move = 4 * (UP + OP), 4 * (UP + PR), quick * (4 * UP + 4 * PR + 2 * OP)      # a check, the keys of one covered value, a travelling check
    step, hit, ex = k("step") + keys + move, K * p / r, "tree" if tree else "exact"
    blocks = 1 / (1 - (1 - hit) ** block)
    a0 += (first == "coarse") * (1.6 - (t - 1) / 32) / (64 if wide else 128) * r / K      # points in the gap are searched too
    n, searches, cells, z = block * blocks, a0 / p, 32 * fmt.k * 11 + 96, 32 * fmt.l * (20 if short else 23)
    front = {"fine": 1, "coarse": 0, "merged": levels[0]}[first]
    inner, spare = sum(x - 1 for x in levels[first == "merged":]), levels[-1] / K if quick else (1 + (t / 2 + 2) * r / 2 ** (14 if wide else 15) / a0) / K
    rest = (len(levels) - (first == "merged")) * phi + keys + move - 2 * OP + spare * (k("step") + 2 * OP) if quick else inner * phi + spare * (step + phi)      # checks by level, and boundary 0
    rel, rp = release(t, last == "travel")
    answers = 1 / p if last == "verdict" else searches
    engine = n * (k("latent") + K * k("score%d" % D) + k("point") + front * step + (front > 0) * phi + (first == "coarse") * (k("coarse") + 343)) + searches * (
        inner * step + rest + (not wide) * k("guard") + k("exp") + k("fraction") + k(ex) + (phi + keys) * (last == "verdict") + rel) - (searches - answers) * 3 * t * OP
    count, more = lambda x: counts(x, None)[1], 4 + 4 * quick
    pairs = n * (count("latent") + K * count("score%d" % D) + count("point") + front * (count("step") + more) + (first == "coarse") * (count("coarse") + 8)) + searches * (
        inner * (count("step") + more) + spare * count("step") + more * (1 if quick else spare) + (not wide) * count("guard") + count("exp") + count("fraction") + count(ex) + 4 * (last == "verdict") + rp)
    pool = min(pool, (192 * 16384 - (D == 4) * count("squares")) / pairs)
    cost.masks = front + (first == "coarse") + searches / n * (sum(x - 1 for x in levels[first == "merged":]) + 2 + (not wide))
    fixed = (2.14e6 * 1.3 + (kit("squares", None) if D == 4 else 0)) / pool
    sent = n * (cells + 400) + engine + answers * z + fixed
    got = sent + n * (t - 2) * 496 - answers * z + 1.3e6 / pool
    s = 3 if quick else 4
    rounds = blocks * (1 + D // 2 + {"fine": s, "coarse": 2, "merged": s}[first]) + searches * ((len(levels) - (first == "merged") + (0 if quick else spare)) * s + 2 + (3 if tree else 7) + {"verdict": 2, "none": 1, "travel": 0}[last]) + answers
    work = 0.39e-6 * (engine + fixed) + n * (0.035 + 0.008 * offsets / 4096 + 1.5 * rank * K * 25e-6)      # assumed rates for a MB of the engine, a nonce, its offsets and a string
    return sent / 1e3, got / 1e3, n, rounds, work, pool


F65, F87, WIDE, NARROW, NARROWER = gr.F65, gr.F87, gr.WIDE, gr.NARROW, (700, 450)
KEYS = {"65, 7 of 10": (F65, WIDE, 1.86, 840, True, 7), "65, 13 of 19": (F65, WIDE, 2.25, 352716, True, 13), "65, 17 of 17": (F65, WIDE, 1, 17, True, 17),
        "65, 17 of 25": (F65, WIDE, 2.4024, ALL, True, 17), "65, 17 of 25, fives": (F65, WIDE, 2.74, ALL, False, 17),
        "87, 17 of 25": (F87, NARROW, 2.4024, ALL, True, 17), "87, 17 of 25, fours": (F87, NARROW, 3.03, ALL, False, 17), "87, 17 of 25, triples": (F87, NARROW, 3.60, ALL, False, 17),
        "87, 17 of 25, pairs": (F87, NARROW, 4.87, ALL, False, 17), "87, 17 of 25, two blocks": (F87, NARROW, 5.22, 73133, False, 17),
        "87 narrower, 17 of 25": (F87, NARROWER, 2.4024, ALL, True, 17), "87 narrower, triples": (F87, NARROWER, 3.60, ALL, False, 17), "87 narrower, pairs": (F87, NARROWER, 4.87, ALL, False, 17),
        "87 narrower, two blocks": (F87, NARROWER, 5.22, 73133, False, 17), "87 narrower, no shared seed": (F87, NARROWER, 9.01, ALL, False, 17)}
