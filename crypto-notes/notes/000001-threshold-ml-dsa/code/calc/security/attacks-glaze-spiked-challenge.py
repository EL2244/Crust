"""A challenge with a spike at one root makes a party fail on its rest, once the filter on challenges is dropped
(proofs/glaze-variants.md, Challenges sent by the coordinator, rule 3).

Run: python3 attacks-glaze-spiked-challenge.py   (about a minute on four cores)
Real: rows 20 and 28 of specs/glaze-centred.md (17 of 17), discrete Gaussian rests, kappa in integers with the tests (K3) and (K4), the
filter, and the test |kappa c|^2 <= b^2 at which Score stops. Floating point stands for the integer programs.
A spike of height h is |c(zeta)|^2 >= h tau at a root zeta. Part 1 counts the hash calls behind it. The chance for one root comes
from sampling under a tilt, and is checked on SampleInBall at two small heights. A list with a spike at each of the 128 pairs of
roots takes 1 + 1/2 + ... + 1/128 times the calls for one named pair. At the true height the count is scaled and not run.
Part 2 plays a list of height 29 or 30 against 200,000 rests of each row. Its challenges are drawn under the condition of the
spike, in place of the search. The judge compares the root of a challenge that fails with the roots at which the rest is longest.
Control: the filter refuses each challenge of the list, and no rest fails on challenges that pass it, as (K3) implies.
"""
import hashlib
from math import ceil, floor, lgamma, log, log2
from multiprocessing import Pool

import numpy as np
from scipy import fft
from scipy.special import i0e

from _mldsa65 import N, report

# name: k, l, tau, spread, smoothing, widths, deviations 1, 2 and 0, B in ten-thousandths, height of the list
ROWS = {"row 20, ML-DSA-65": (6, 5, 49, 44.76, 1183, (7.2, 1.475), (125000, 26500, 55000), 1032, 29),
        "row 28, ML-DSA-87": (8, 7, 60, 54.90, 941, (1.0, 0.663), (105000, 22500, 40000), 550, 30)}
RESTS, CALLS = 200000, 400000
ANGLE = np.pi * np.outer(2 * np.arange(128) + 1, np.arange(N)) / N  # of zeta_j^p
TW = np.exp(1j * ANGLE[0])
roots = lambda x: fft.ifft(x * TW, norm="forward")[..., :128]
back = lambda v: (fft.fft(np.concatenate([v, v[..., ::-1].conj()], -1), norm="forward") / TW).real


def tilted(rng, tau, height, root, count):
    """Challenges drawn with weight exp(lam Re(c(zeta) e^(-i phi))) for a uniform phi, and the log of true over drawn mass."""
    x = (height * tau)**0.5
    lam = 2.0 * x / tau / (1 - (x / tau)**2)**0.5
    step = rng.integers(N, size=count)  # phi runs over multiples of the angle of zeta, plus a fraction of one step
    part = lam * np.cos(ANGLE[root] - rng.random() * np.pi / N)
    weight, table = 2 * np.cosh(part), np.zeros((N + 1, tau + 1))
    table[N, 0] = 1
    for p in range(N - 1, -1, -1):  # table[p, r]: the sum over sets of r places from p on of the product of weights
        table[p] = table[p + 1]
        table[p, 1:] += weight[p] * table[p + 1, :-1]
    c, left = np.zeros((count, N)), np.full(count, tau)
    for p in range(N):
        take = rng.random(count) * table[p, left] < weight[p] * table[p + 1, left - 1] * (left > 0)
        c[take, p] = np.where(rng.random(take.sum()) * weight[p] < np.exp(part[p]), 1, -1)
        left -= take
    turn = np.arange(N) - step[:, None]
    c = np.take_along_axis(c, turn % N, 1) * np.where(turn < 0, -1, 1)
    size = abs(roots(c)[:, root])
    whole = lgamma(N + 1) - lgamma(tau + 1) - lgamma(N - tau + 1) + tau * log(2)
    return c, size >= x, log(table[0, tau]) - whole - lam * size - np.log(i0e(lam * size))


def chance(tau, height):
    _, spiked, ratio = tilted(np.random.default_rng(height), tau, height, 0, 40000)
    return (spiked * np.exp(ratio)).mean()


def in_ball(seed, tau):
    stream, c = hashlib.shake_256(seed).digest(400), np.zeros(N)
    signs, at = int.from_bytes(stream[:8], "little"), 8
    for i in range(N - tau, N):
        while stream[at] > i:
            at += 1
        c[i], c[stream[at]] = c[stream[at]], 1 - 2 * (signs >> (i - N + tau) & 1)
        at += 1
    return c


def hashed(job):
    """|c(zeta)|^2 / tau at all roots, for the challenges of a range of hash inputs."""
    tau, first = job
    return abs(roots(np.array([in_ball(i.to_bytes(8, "little"), tau) for i in range(first, first + CALLS // 40)])))**2 / tau


def lists(tau, spread, height):
    rng, spiked = np.random.default_rng(tau), []
    for root in range(128):
        c, ok, ratio = tilted(rng, tau, height, root, 400)
        mass = ok * np.exp(ratio - ratio[ok].max())
        spiked.append(c[rng.choice(len(c), p=mass / mass.sum())])
    power = hashed((tau, 10**9)) * tau
    admissible = lambda a: ((a - tau)**2).mean(1) <= spread**2
    spiked = abs(roots(np.array(spiked)))**2
    return spiked, admissible(spiked).sum(), power[admissible(power)]


def rests(job):
    """Checked rests; those that fail on the spiked list, with the rank of the first such root; those that fail on the other list."""
    name, seed, spiked, passing = job
    k, l, tau, spread, smooth, widths, dev, b4, _ = ROWS[name]
    rng, cell = np.random.default_rng(seed), 4092**2 / 12
    var = np.array([dev[0]**2 / 17 - 256] * l + [dev[2]**2 / 17 - cell - 256] + [dev[1]**2 / 17 - cell - 256] * (k - 1))
    scale = 9**6 * 6 / (ceil(702 * b4 / 100000) * log(2))
    b, omega2 = floor(scale * b4 / 10000), max(1200**2 / var[-1], 32 * smooth**2 / var[0])
    gamma = np.zeros((5000, 128))
    for j in range(l + k):
        x = np.arange(-90, 91)
        mass = np.exp(-x * x / (2 * widths[j >= l]**2))
        gamma += abs(roots(rng.choice(x, (5000, N), p=mass / mass.sum())))**2 / var[j]
    target = scale * np.maximum(np.sqrt(gamma / (1 - omega2)), 2.0**-10)
    kappa = np.rint(back(target + 0j))
    kappa[:, 1:128] = np.clip(kappa[:, 1:128], -364, 364)
    kappa[:, 128], kappa[:, 129:] = 0, -kappa[:, 127:0:-1]
    kappa[:, 0] += np.ceil((target - roots(kappa).real).max(1)) + 1
    square, bound = roots(kappa).real**2, lambda v: tau * v.mean(1) + spread * v.std(1)
    ok = (bound(square) <= b * b) & (bound(gamma) <= (b / scale)**2 - 0.016**2)
    fails = square[ok] @ spiked.T / 128 > b * b
    hit = fails.any(1)
    rank = (gamma[ok][hit] > gamma[ok][hit, fails[hit].argmax(1)][:, None]).sum(1)
    return ok.sum(), hit.sum(), (rank == 0).sum(), (rank < 3).sum(), (square[ok] @ passing.T / 128 > b * b).any(1).sum()


if __name__ == "__main__":
    with Pool(4) as pool:
        for name, (k, l, tau, spread, *_, height) in ROWS.items():
            heights = np.concatenate(pool.map(hashed, [(tau, i * CALLS // 40) for i in range(40)]))
            for h in (8, 12):
                print(f"{name}: height {h} at {(heights >= h).sum():,} roots of {CALLS:,} hashed challenges, {128 * CALLS * chance(tau, h):,.0f} by the tilt")
            for h in (25, height, 35):
                one = -log2(chance(tau, h))
                print(f"{name}: height {h} takes 2^{one:.1f} hash calls at a named root, and 2^{one + log2(sum(1 / i for i in range(1, 129))):.1f} for a list on all roots (scaled)")
            spiked, through, passing = lists(tau, spread, height)
            checked, hit, top, three, other = np.sum(pool.map(rests, [(name, s, spiked, passing) for s in range(RESTS // 5000)]), 0)
            print(f"{name}: {hit:,} of {checked:,} checked rests fail on the list of height {height}, {1000 * hit / checked:.1f} in 1,000; "
                  f"the root of the failure is the longest in {top:,} and among the three longest in {three:,}")
            report("event", f"{name}, filter dropped: failures name the longest root of 128 in over half of the cases", 2 * top > hit > 0)
            report("control", f"{name}, filter kept: a challenge of the list passes it, or a rest fails on one of {len(passing):,} that pass", through + other > 0)
