"""The format pass under wider steering, as measured for _glaze_menu_steer_passes.json.
Run: python3 _glaze_menu_steer_measure.py FORMAT DEV2 TRIALS SEED OUT [large]   (about a second for a trial)
The stored rates took 65 33000 300 at the seeds 11 and 12, 65 33000 150 14 large, and 87 27000 300 13.
Challenges come from a pool of admissible values with random turns, a point is admissible by lot at each share, and the chance that the hints fit is computed for normal noise."""
import sys
from math import erfc

from _glaze_menu_steer_rule import *

MOVES, SHARES = np.array([10, 12, 14, 16]), np.array([0.208, 0.104, 0.052, 0.02, 0.01])
SECOND = {65: np.arange(25000, 39001, 1000), 87: np.arange(21000, 34001, 1000)}
CENTRED, FIRST = np.array([40000, 50000, 60000, 70000]), np.array([95000, 110000, 120000, 130000, 140000])


@njit(cache=False)
def times(c, t):
    y = np.zeros(len(t), np.int64)
    for e in np.flatnonzero(c):
        for p in range(0, len(t), 256):
            for j in range(e):
                y[p + j] -= c[e] * t[p + 256 - e + j]
            for j in range(e, 256):
                y[p + j] += c[e] * t[p + j - e]
    return y


@njit(cache=False)
def picks(lo, near, pool, lot, which, turns, r1, moves, shares):
    """For each count of moves and share: score and number of the best admissible point, and the first admissible point."""
    best, at, first = np.full((len(moves), len(shares)), 1 << 40), np.full((len(moves), len(shares)), -1), np.full(len(shares), -1)
    base, k = (lo >> 6).astype(np.int32), len(lo) // 256
    for n in range(1 << moves[-1]):
        if lot[n] >= shares[0]:
            continue
        t, e, x = 0, turns[n], pool[which[n]]
        for r in range(k):
            for p in range(256):
                g = 4092 - abs(base[256 * r + p] + np.int32(x[r, 512 - e + p]))
                a = max(r1 - abs(g), 0)
                t += a * a if g >= 0 else 2 * r1 * r1 - a * a
        for j in range(moves[-1]):
            if n >> j & 1:
                q = near[j]
                y = base[q] + np.int32(x[q >> 8, 512 - e + (q & 255)])
                for sign, v in ((-1, y), (1, y - (8184 if lo[q] >= 0 else -8184))):
                    g = 4092 - abs(v)
                    a = max(r1 - abs(g), 0)
                    t += sign * (a * a if g >= 0 else 2 * r1 * r1 - a * a)
        for i in range(len(shares)):
            if lot[n] < shares[i]:
                if first[i] < 0:
                    first[i] = n
                for j in range(len(moves)):
                    if n < 1 << moves[j] and t < best[j, i]:
                        best[j, i], at[j, i] = t, n
    return best, at, first


@njit(cache=False)
def counts(y, dev, top):
    d = np.zeros(top + 1)
    d[0] = 1.0
    for v in y:
        gap = 261888 - abs(v)
        if gap < 6.5 * dev:
            p = erfc(gap / dev / 1.4142135623730951) / 2
            for i in range(top, 0, -1):
                d[i] = d[i] * (1 - p) + d[i - 1] * p
            d[0] *= 1 - p
    return d


@njit(cache=False)
def fails(y, second, centred, top):
    out = np.empty((len(second), len(centred)))
    zero = [counts(y[:256], d, top) for d in centred]
    for i in range(len(second)):
        rest = np.cumsum(counts(y[256:], second[i], top))
        for j in range(len(centred)):
            out[i, j] = 1 - np.sum(zero[j] * rest[::-1])
    return out


def run(name, dev2, trials, seed, large):
    from scipy.special import ndtr
    ps, rng, vs = ML.SETS[name], np.random.default_rng(seed), stored()
    shapes = [(128, 256)] if large else [(32, 1), (32, 16), (32, 64), (64, 128)]
    cs = [c for c in (ball(rng.integers(0, 256, 408), ps.tau) for _ in range(20000)) if rated(c, ps.tau, SPREAD[name], c[:0], c[:0], c[:0], 0) >= 0]
    out = dict(fail=[], score=[], first=[], box=[])
    for i in range(trials):
        if i % 100 == 0:
            t0 = rng.integers(-4095, 4097, ps.n2)
            rule = Wide(ps, t0, dev2, 17, vs[:shapes[-1][1]])
            pool = np.array([times(c, rule.tp).reshape(-1, 256) for c in cs], np.int16)
            pool = np.concatenate([pool, -pool, pool], -1)
        w, y, c1 = rule.points(rng.integers(0, 2048, ps.n2), shapes[-1][0])
        est, row = rule.estimates(c1), dict(fail=[], score=[], first=[], box=[])
        for b, v in shapes:
            part = np.ascontiguousarray(est[:b, :v])
            u, hi, lo = rule.offset(w, y, c1, part, part.size - 1 if v == 1 else TOP)
            near = np.argsort(-abs(lo), kind="stable")[:16]
            lot, which, turns = rng.random(65536), rng.integers(0, len(cs), 65536), rng.integers(0, 512, 65536)
            score, at, first = picks(lo, near, pool, lot, which, turns, rule.r1, MOVES, SHARES)

            def at_point(n, seen={}):
                if n < 0:
                    return np.ones((len(SECOND[name]), len(CENTRED)))
                v = lo + times(turn(cs[which[n]], turns[n]), t0)
                v[near] -= (n >> np.arange(16) & 1) * np.where(lo[near] >= 0, 523776, -523776)
                return fails(v, SECOND[name], CENTRED, ps.omega)
            kept = {n: at_point(n) for n in set(at.ravel()) | {first[0], first[-1]}}
            row["fail"].append([[kept[n] for n in r] for r in at]), row["score"].append(score), row["first"].append([kept[first[0]], kept[first[-1]]])
            top = 2 ** 19 - (196 if name == 65 else 120)
            row["box"].append([np.prod(ndtr((top - u[:256]) / d) - ndtr((-top - u[:256]) / d)) for d in FIRST])
        for k in out:
            out[k].append(row[k])
    return {k: np.array(v) for k, v in out.items()}


if __name__ == "__main__":
    a = sys.argv[1:]
    np.savez(a[4], **run(int(a[0]), int(a[1]), int(a[2]), int(a[3]), len(a) > 5))
