"""Rime on a ramp: how many sessions snapshots after Commit serve until one attempt has two uses.

Run: python3 randomness-ramp-sessions.py   (about a minute)
It serves the paragraph on tokens in the section on the ramp of security/randomness-joint-test.md. Rows and tables are those of
specs/rime-wider.md, read from the crate. A session is one Reveal and Flag of all snapshots, under new challenges, pads and coins.
Cheaters flag each attempt, so h honest snapshots flag one with chance p^h, for h = T - f beside f cheaters and h = T with none.
The count ends with the session of the second use. Held: the coordinator asks for responses once two sessions share a flagged attempt.
At once: in each session it asks for an attempt that has answered before, if one is flagged, and else for the first two flagged ones,
which is the rule of randomness-ramp-copy.py. Both means are exact sums.
Ideal: flags on one nonce are independent between sessions. A fixed nonce moves the variance of its score, by a deviation of about
0.07 (a part under 0.8 of it, over 128 roots). The last column shows how little p reads this variance, and a simulation in which each
nonce keeps a variance between these ends checks both means. Control: the means for one snapshot more must miss the simulation.
"""
import re
from math import comb, sqrt
from pathlib import Path

import numpy as np
from scipy.stats import norm

from _mldsa65 import report
from _ramp_moments import tables

PARAMS = (Path(__file__).resolve().parents[2] / "rime-wider/src/params.rs").read_text()
ROWS = np.array(re.findall(r"\d[\d_]*", PARAMS.split("const RAMP")[1].split("= [")[1].split("];")[0].replace("_", "")), int).reshape(5, 21)
NAMES = re.findall(r"=> \(tables::(\w+)", PARAMS)
RUNS, SPREAD = 20000, 0.3


def rate(tab, dev=1.0):
    edge = np.concatenate([[-np.inf], np.linspace(-10, 10, len(tab) - 1), [np.inf]])
    return tab @ np.diff(norm.cdf(edge / dev))


def held(q, K):
    """The sum over n of the chance that no attempt is flagged twice in n sessions."""
    return sum(((1 - q)**n + n * q * (1 - q)**(n - 1))**K if n else 1 for n in range(2000))


def at_once(q, K):
    """The mean from j released attempts, from the top down. A session that flags none of them releases up to two more."""
    mean = {K + 1: 0, K + 2: 0}
    for j in range(K, -1, -1):
        miss, new = (1 - q)**j, [comb(K - j, a) * q**a * (1 - q)**(K - j - a) for a in (0, 1)]
        mean[j] = (1 + miss * (new[1] * mean[j + 1] + (1 - sum(new)) * mean[j + 2])) / (1 - miss * new[0])
    return mean[0]


def play(rng, tab, h, K, most):
    """The counts of RUNS runs, with 0 for a run that has no second use in 200 sessions."""
    dev = np.sqrt(1 + SPREAD * rng.uniform(-1, 1, (RUNS, K, h)))
    seen, end, live = np.zeros((RUNS, K), bool), np.zeros(RUNS, int), np.arange(RUNS)
    for n in range(1, 201):
        cell = np.floor((rng.standard_normal(dev[live].shape) * dev[live] + 10) * (len(tab) - 2) / 20).astype(int) + 1
        now = (rng.random(cell.shape) < tab[np.clip(cell, 0, len(tab) - 1)]).all(-1)
        hit = (now & seen[live]).any(-1)
        seen[live] |= now & (now.cumsum(-1) <= most)
        end[live[hit]], live = n, live[~hit]
        if not len(live):
            break
    return end


print(f"row | p | beside f cheaters: held, at once | nobody corrupt: held, at once | p at a variance of the score of {1 - SPREAD} and {1 + SPREAD}")
for r in ROWS:
    T, N, f, K, tab = r[0], r[1], r[2], r[17], np.array(tables()[NAMES[r[18]]][3]) / 2**64
    p, rng, name = rate(tab), np.random.default_rng(5), f"{r[0]} of {r[1]}" + (", family" if r[3] else "")
    mean = lambda more: {(h, most): rule(p**(h + more), K) for h in (T - f, T) for most, rule in ((K, held), (2, at_once))}
    means = mean(0)
    print(f"{name} | {p:.4f} | " + " | ".join(f"{means[h, K]:.1f}, {means[h, 2]:.1f}" for h in (T - f, T))
          + f" | {rate(tab, sqrt(1 - SPREAD)):.4f}, {rate(tab, sqrt(1 + SPREAD)):.4f}")
    got = {key: play(rng, tab, key[0], K, key[1]) for key in means}
    near = lambda m: [x.min() > 0 and abs(x.mean() - m[key]) < 4 * x.std() / sqrt(RUNS) for key, x in got.items()]
    report("event", f"{RUNS:,} runs each: " + ", ".join(f"{x.mean():.3f} +- {x.std() / sqrt(RUNS):.3f}" for x in got.values()), all(near(means)), ("agree", "differ"))
    report("control", "one snapshot more: " + ", ".join(f"{x:.3f}" for x in mean(1).values()), any(near(mean(1))), ("agree", "differ"))
