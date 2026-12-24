"""Wagner's tree against Rime after a leak, with T - 1 signers corrupt: read columns in the one-round forms
(security/randomness-local.md) and a state whose cells or pad seed show before Reveal (proofs/rime.md, section 8).

Run: python3 open-sessions-rime.py

A sum of k responses signs if all k pass their accept tests (chance 1/M each), the sum meets the bound on z and the hint
has few enough ones after a search among 2^64 public offsets, which is small beside the tree.
Figures are estimates, in log2 of hash calls and list entries.
"""
import ast
import os
import re
from functools import lru_cache
from math import erfc, expm1, lcm, log, log1p, log2, sqrt

import numpy as np
from scipy.special import ndtr

import _trees as trees

HERE = os.path.dirname(os.path.abspath(__file__))
SETS = {65: dict(tau=49, beta=196, omega=55, first=1280, second=1536), 87: dict(tau=60, beta=120, omega=75, first=1792, second=2048)}
GAMMA2, CELL = 261888, 8184


def norms(p, k, v1, v2, offsets=64):
    """Chance that a sum of k responses, on nonces of variances v1 and v2, meets the bound on z and the bound on hints."""
    short = (1 - erfc((2 ** 19 - p["beta"]) / sqrt(2 * k * v1))) ** p["first"]
    noise = sqrt(k * (v2 + CELL ** 2 / 12) + p["tau"] * 2 ** 26 / 12)
    h = ndtr(-(np.arange(4096) + 0.5) / 4096 * GAMMA2 / noise)  # chance of a hint, by the distance to the nearer edge
    low, high = 0.0, 200.0
    for _ in range(60):  # the best offset tilts the distances by exp(-x h), at a divergence of offsets bits
        x = (low + high) / 2
        w = np.exp(-x * h) / np.exp(-x * h).mean()
        low, high = (x, high) if p["second"] * (w * np.log(w)).mean() < offsets * log(2) else (low, x)
    mean, var = p["second"] * (w * h).mean(), p["second"] * (w * h * (1 - h)).mean()
    return short * float(ndtr((p["omega"] + 0.5 - mean) / sqrt(var)))


print("Read columns, ML-DSA-87's verifier: a listed challenge costs a request with its zero bits and narrow digits")
source = ast.parse(open(os.path.join(HERE, "..", "rime", "one_round.py")).read())
text = {x.targets[0].id: x.value.value for x in source.body if isinstance(x, ast.Assign) and isinstance(getattr(x.value, "value", None), str)}
for name, zeros, narrow in (("STAMPED", 8, (0.67, 0.55)), ("PLAIN", 17, (0.98, 0.97))):  # rates of narrow digits: rime/one_round.out
    for rate in narrow:
        costs = [trees.best(b, 60, False, zeros - log2(rate))[1] for b in [(256,)] + trees.sessions.PLAIN[60][:2]]
        print("  %s form, narrow digits at rate %.2f: %.1f, %.1f and %.1f for 1, 3 and 7 commitments" % (name.lower(), rate, *costs))
    for line in text[name].splitlines():
        (t, n, _, _, _, v, _, ln_mz, *_), (_, vx1, vx2, *_) = (list(map(int, x.split())) for x in line.split("|")[:2])
        ln_m = ln_mz / (64 * lcm(*range(1, min(t, n - t + 1) + 1)) ** 2 * v)
        print("    %d of %d: bits lost at accept tests and norms %s" % (t, n, ", ".join(
            "%.1f" % (k * ln_m / log(2) - log2(norms(SETS[87], k, 32 * v + vx1, v + vx2))) for k in (1, 3, 7))))
print("  control, no zero bits: %s, as in open-sessions.out" % ", ".join("%.0f" % trees.work(b, 60, False) for b in [(256,)] + trees.sessions.PLAIN[60][:2]))

print("A leaked state, suite 1: one list serves all K attempts, which form K // k groups with targets of their own; work over chance")
TREES = [(256,)] + [trees.best(b, 49, True)[0] for b in trees.sessions.PLAIN[49][:3]]


@lru_cache(maxsize=None)
def many(blocks, x):
    """log2 of the work for 2^x expected solutions, on blocks chosen for that count."""
    return trees.best(blocks, 49, True, solutions=x)[1]


def won(x, groups, passes):
    """Chance of a forgery from 2^x expected solutions, of which one serves in each group."""
    return -expm1(groups * log1p(passes * expm1(-2.0 ** x / groups)))


def price(blocks, attempts, v, m):
    k = 2 ** len(blocks) - 1
    groups, passes = attempts // k, m ** -k * norms(SETS[65], k, 32 * v, v)
    if groups == 0 or passes == 0:
        return float("inf")
    return min(many(blocks, x / 2) - log2(won(x / 2, groups, passes)) for x in range(-2, 40))


rows = re.findall(r"^\| (\d) of (\d) \| (\d+) \| \d+ \| (\d+) \|.* ([\d.]+) \|$", open(os.path.join(HERE, "..", "..", "..", "specs", "rime.md")).read(), re.M)
print("  T of N; by k = 1, 3, 7, 15 from one state; the least from one state, from 11 and from 1,000")
for t, n, attempts, v, m in rows[:10]:
    by = lambda states: [price(b, states * int(attempts), int(v) * 1e5, float(m)) for b in TREES]
    print("  %s of %s; %s; %.1f, %.1f, %.1f" % (t, n, ", ".join("%.1f" % x if x < 200 else "none" for x in by(1)), min(by(1)), min(by(11)), min(by(1000))))
groups, passes = 11 * int(attempts) // 7, float(m) ** -7 * norms(SETS[65], 7, 32e5 * int(v), 1e5 * int(v))
print("  %s of %s, 11 states: %d groups of seven, each passing with 2^%.1f; one solution a group takes 2^%.1f and forges with chance %.2f" % (
    t, n, groups, log2(passes), many(TREES[2], log2(groups)), won(log2(groups), groups, passes)))
