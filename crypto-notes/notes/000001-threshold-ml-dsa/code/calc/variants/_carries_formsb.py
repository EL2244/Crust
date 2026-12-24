"""Forms that take a batch of unaided Moulin as their base (ranked pick, centred row), with round 3 counted by _carries_count.py."""
import re
from functools import lru_cache
from math import log2
import _carries_count as K
import _carries_moulin as U
import ranked_pick_costs as R

HERE, C, N = U.HERE, U.C, K.N
out = lambda name: (HERE.parent / name).read_text()
BATCH, PICKED, LAYOUT = R.batch, R.picked, R.layout
layout = lru_cache(None)(LAYOUT)
caps = lru_cache(None)(lambda g, J: R.fit(R.bound(g), J)[0])
passes = (1 - 24 * 15 * 2**134 / (9 * 2**152) - 2 * N * 17 * 2**15 / (3 * 2**47)) ** R.T
signs = lambda J, spares: 22 * 2816 + R.NOISE[0] + (J + spares) * R.MASK[0] + R.RANK_BITS      # opened squares of one attempt


def pick(J, g, how, **form):
    """The script's cheapest choice of spares and batch, with its slots."""
    now, seen = [0], {}
    def batch(na, shape, opened, load):
        total = BATCH(na, shape, opened, load)
        if total is None:
            return None
        count, pairs, _ = layout(na, *shape)
        seen[now[0], na] = count, pairs, now[0] * na
        return total - (K.old(R.T, pairs, now[0] * na)[0] - how(R.T, pairs, now[0] * na)[0]) / passes
    def picked(J, spares, na, **k):
        now[0] = signs(J, spares)
        return PICKED(J, spares, na, **k)
    R.batch, R.picked, R.layout = batch, picked, layout
    best = R.signature(J, g, {J: caps(g, J)}, **form)
    R.batch, R.picked, R.layout = BATCH, PICKED, LAYOUT
    return best[0], seen[signs(J, best[3]), best[4]], best[4]


def later(t, chance, how):
    """A later signature on batches of 32 at a given chance to sign for each prepared attempt."""
    C.engine = U.engine(how)
    batch = [x / (1 - C.own_checks(t)) for x in C.batch_run(t, 32, C.HASHED)] + [20]
    C.engine = U.ENGINE
    return C.later_signature(batch, 32, 1, chance / (1 - C.VOID))[:2]


@lru_cache(None)
def rows():
    res, table, base = [], out("variants/ranked_pick_costs.out"), (167, 176, 32 * U.SIGNS)
    for J in (4, 8, 16):
        line = re.search(r"^ *%d \| .* ([\d.]+) [\d.]+%% \| \S+ \S+ ([\d.]+) " % J, table, re.M).groups()
        for g, name, printed in ((5, "ranked pick, J = %d" % J, line[0]), (4, "ranked pick, J = %d, centred row" % J, line[1])):
            a, b = pick(J, g, K.old), pick(J, g, K.new)
            res.append((name, "17 of 25", "later signature", (float(printed) * 1e6, None), (a[0], None), (b[0], None), b[1]))
    res.append(("centred row", "17 of 25", "later signature", (float(re.search(r"^ *1 \| .* \| \S+ \S+ ([\d.]+) ", table, re.M).group(1)) * 1e6, None), later(17, 1 / R.ATTEMPTS[4], K.old), later(17, 1 / R.ATTEMPTS[4], K.new), base))
    return res


def room(rows, last, t):
    """T sp / Q1 at the hard sizes of mask and phases, for this many ciphertexts and this last weight of pm over a_45."""
    from engine_figures import constants, weights
    c = constants()
    P, p, w = c["P"], c["p"], weights(45)
    beta = 1.01596 * rows * N * ((7.66111 * P) ** 2 + p[0] ** 2 / 12)
    return t * (t * 155 * (sum(w) + last * w[-1]) + (t * t + t) * beta) / (p[0] * p[1] * p[2] * p[3]) + t * t * 2.0**-60


def checks():
    res = []
    for design, setting, figure, printed, old, new, slots in rows():
        res.append(("%s, %s, %s: the count without carries gives %.4g for %.4g" % (design, setting, figure, old[0], printed[0]), abs(old[0] - printed[0]) <= 0.6 * 10 ** (len(str(int(printed[0]))) - 3)))      # stored chances have three digits, so 0.6 of the last digit is allowed
        if design.startswith("ranked"):
            res.append(("%s: the layout with carries keeps the caps 176 and 192" % design, slots[0] <= 176 and slots[1] <= 192))
    res.append(("room at the engine's constants, 128 parties: 2^%.1f" % log2(room(176, 0, 128)), room(176, 0, 128) < 2**-20))
    res.append(("room at a block's mask and 744 ciphertexts, 128 parties: 2^%.1f" % log2(room(744, 2, 128)), room(744, 2, 128) < 2**-18))
    res.append(("control: a mask 2^20 times wider leaves no room", room(744, 2**21, 128) > 0.25))
    res.append(("a sign takes 162.0 bits without carries and %.1f with carries at 17 parties" % (114 + 44 + K.word(17) / 11), abs(114 + 44 + K.word(17) / 11 - 162) < 0.1))
    return res
