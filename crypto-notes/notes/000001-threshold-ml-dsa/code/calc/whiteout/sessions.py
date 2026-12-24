"""How many sessions one fixed set of T signers answers at Frugal, one after another, before a ledger has no room
(specs/whiteout.md, section 4, at f = T - 1, class T and the full budget).

Run: python3 sessions.py        (about fifteen minutes on four cores)

The ledger stops at the largest of its 128 sums. The values of Spec have the mean 256 * 49 over the roots, or just above, so the
count at the mean charge is a ceiling. Two effects lower the count. The sums spread by chance, which the column for admissible
challenges with no pick shows alone. And Steer leans to challenges with a short product c t0, so under one key the sums grow
fastest at the roots where t0 is small. The model is that of steering.py: W, the matrix, t0 and the candidates are uniform.
The control leaves the reservation out, and must give other counts.
"""
import sys
from math import isqrt
from multiprocessing import Pool

import mpmath  # noqa: F401 (rime/sampler.py needs it)
import numpy as np

from _classes import SETS, hide
from steering import IM, K, Q, RE, TAU, draw_key, steer

KEYS = 8
GROUPS = ((7, 10), (17, 25), (67, 100))
S1, S2, _, BUDGET, _ = SETS["Frugal"]
PEAK, MEAN = 256 * 392, 256 * 49


def ledger(t, n, k):
    """The bound on each sum, and the weight of a unit of Spec in a session of T signers at class k."""
    h1, h2 = hide(S1, S2, k)
    dilution = max(-(-1024 * S1 * S1 // (h1 - 9)), -(-1024 * S2 * S2 // (h2 - 9)))
    return (49 * BUDGET - 9 * 392 * n * 3 // 2) // (n - t + 1) << 24, 64 * dilution


def ceiling(t, n):
    bound, weight = ledger(t, n, t)
    return (bound - weight * PEAK) // (weight * MEAN) + 1


def lives(spec, t, n, peak=PEAK):
    """Reserve, Release and Charge on the sessions in turn. A refusal ends a life, and a fresh ledger takes the session."""
    bound, weight = ledger(t, n, t)
    out, used, count = [], np.zeros(128, np.int64), 0
    for s in spec:
        if used.max() + weight * peak > bound:
            out.append(count)
            used, count = used * 0, 0
        used, count = used + weight * s, count + 1
    return out


def hidden(t):
    return isqrt((S2 * S2 - 49 * 8**2) // t * t + 49 * 8**2)


def unpicked(rng, n):
    """Spec of the admissible challenges among n uniform ones."""
    c = np.zeros((n, 256))
    np.put_along_axis(c, np.argsort(rng.random((n, 256)), axis=1)[:, :TAU], rng.choice([-1, 1], (n, TAU)), axis=1)
    re, im = (np.abs(c @ x).astype(np.int64) + TAU for x in (RE, IM))
    spec = (re**2 + im**2 >> 40) + 1
    return spec[(spec <= PEAK).all(axis=1)]


def run(seed):
    rng = np.random.default_rng(seed)
    key = draw_key(rng)
    t0, spec, square = key[5][:, 256:], [], 0
    for _ in range(ceiling(7, 10)):
        _, _, ct0, s, _ = steer(rng, key, rng.integers(0, Q, (K, 256)), hidden(7), "both")
        spec.append(s)
        square += int((ct0**2).sum())
    spec, plain = np.array(spec), unpicked(rng, 10000)
    assert spec.max() <= PEAK and spec.sum(axis=1).min() >= 128 * MEAN
    lean = np.corrcoef(((t0 @ RE)**2 + (t0 @ IM)**2).sum(axis=0), spec.mean(axis=0))[0, 1]
    return {"lives": [(lives(spec, t, n), lives(plain, t, n), lives(plain, t, n, 0)) for t, n in GROUPS],
            "top": (spec.mean(axis=0).max() / 256, plain[:len(spec)].mean(axis=0).max() / 256),
            "lean": lean, "short": square / len(spec) / (TAU * int((t0**2).sum()))}


if __name__ == "__main__":
    # Steer reads the width through two integers, which are the same in all three groups, so one stream of challenges serves them.
    assert len({((isqrt(h**2 + TAU * 2**26 // 12) * 24 // 10 * 4096 + Q // 2) // Q, h * 24 // 10 * 2**19 // Q)
                for h in (hidden(t) for t, _ in GROUPS)}) == 1
    bound, weight = ledger(67, 100, 100)
    checks = [bound // (weight * PEAK) == 9,
              all(lives(np.full((ceiling(t, n) + 1, 128), MEAN), t, n) == [ceiling(t, n)] for t, n in GROUPS)]
    print(f"9 reservations of class 100 fit at 67 of 100, as in constants.out: {checks[0]}; the mean charge at each root gives the ceiling: {checks[1]}")
    with Pool() as pool:
        got = pool.map(run, range(KEYS), 1)
    row = lambda xs, digits: ", ".join(f"{x:.{digits}f}" for x in xs)
    print(f"{KEYS} keys, {ceiling(7, 10):,} steered sessions under each")
    print("mean of Spec / 256 at the heaviest root, steered: " + row((g["top"][0] for g in got), 1))
    print("the same with no pick: " + row((g["top"][1] for g in got), 1))
    print("mean square norm of c t0, steered, over its mean for a uniform challenge: " + row((g["short"] for g in got), 3))
    print("correlation over the roots of the mean of Spec with the square size of t0, summed over its rows: " + row((g["lean"] for g in got), 2))
    print("group | ceiling at the mean charge | sessions under Steer: mean (least to most; ledgers) | with no pick | control")
    for i, (t, n) in enumerate(GROUPS):
        real, plain, control = (sum((g["lives"][i][k] for g in got), []) for k in range(3))
        checks += [max(real) <= ceiling(t, n), np.mean(control) > np.mean(plain) + 3]
        print(f"{t} of {n} | {ceiling(t, n):,} | {np.mean(real):,.0f} ({min(real):,} to {max(real):,}; {len(real):,}) | "
              f"{np.mean(plain):,.0f} | {np.mean(control):,.0f}, {'seen' if checks[-1] else 'not seen'}")
    sys.exit(not all(checks))
