"""The chance that a public count of possible hints stays within its bound, for four_schedule_costs.py and stateless_gyre_counts.py."""
import numpy as np

Q, TAU, REACH = 8380417, 49, 49 * 4096


def share(chance, bound=55, keys=400, challenges=10, seed=1):
    """The mean over uniform t and c, and its standard error over keys. chance(e) is the chance that a coefficient with c t0 = e counts.
    For each t and c the count is a sum of independent bits, and its distribution is built one coefficient at a time."""
    rng, table = np.random.default_rng(seed), chance(np.arange(-REACH, REACH + 1))
    i, j, p = np.arange(256)[:, None], np.arange(256)[None, :], []
    for _ in range(keys):
        t0 = (rng.integers(0, Q, (6, 256)) + 4095) % 8192 - 4095
        c = np.zeros((challenges, 256))
        np.put_along_axis(c, np.argsort(rng.random(c.shape))[:, :TAU], rng.integers(0, 2, (challenges, TAU)) * 2.0 - 1, 1)
        e = c @ np.concatenate([np.where(j >= i, 1.0, -1.0) * t[(j - i) % 256] for t in t0], 1)
        p.append(table[e.astype(np.int64) + REACH])
    p = np.concatenate(p).T.copy()
    within = np.zeros((bound + 1, p.shape[1]))
    within[0] = 1
    for x in p:
        moved = within * x
        within -= moved
        within[1:] += moved[:-1]
    by_key = within.sum(0).reshape(keys, challenges).mean(1)
    return by_key.mean(), by_key.std(ddof=1) / keys ** 0.5
