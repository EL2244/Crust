#!/usr/bin/env python3
"""The caps of the ranked pick: Table 1 of proofs/ranked-pick.md, the premises behind it, and a simulation of the rule.

Run: python3 ranked_pick_caps.py
Each check prints pass or FAIL, and each plant is a wrong constant or rule that its check must refuse.
"""
import sys

import numpy as np
from scipy.optimize import brentq
from scipy.stats import norm

from _ranked_pick import (CAP0, CAP1, CAPC, FILTER, KAPPA, PEAK, RATIO, WORST, bound, delta, fit, log_choose, log_moment, lost, one_score)

good = True
rng = np.random.default_rng(1)
TWIST = np.exp(1j * np.pi * np.arange(256) / 256)
power = lambda a: np.abs(np.fft.fft(a * TWIST, axis=-1)) ** 2          # |a|^2 at the roots of X^256 + 1


def check(name, holds, plant_holds, text):
    global good
    good &= bool(holds) and not plant_holds
    print(("pass " if holds else "FAIL ") + name + ": " + text + ("; MISSED the plant" if plant_holds else "; the plant fails"))


def challenges(n):
    c = np.zeros((n, 256))
    np.put_along_axis(c, np.argsort(rng.random((n, 256)), axis=1)[:, :49], rng.choice([-1.0, 1.0], size=(n, 49)), axis=1)
    return c


def premises():
    c = np.concatenate([power(challenges(20000)) for _ in range(10)])
    passes = ((c - 49) ** 2).mean(1) / 2 <= CAPC + 1e-6
    rate = passes.mean()
    check("the filter's rate", abs(rate - FILTER) < 0.004, abs(rate - 0.72) < 0.004, f"{rate:.3f} of 200,000 challenges")
    s = power(rng.integers(-4, 5, size=(2000, 11, 256)).astype(float))
    gamma = s[:, :5].sum(1) + 16 * s[:, 5:].sum(1)
    gamma = gamma[(gamma.mean(1) <= CAP0) & (gamma.var(1) / 2 <= CAP1)]
    shift = gamma @ c[passes][:20000].T / 256 / WORST                  # squared shifts over B^2, key by challenge
    mean = np.sqrt(shift.mean(1))
    check("the mean shift", mean.max() <= RATIO + 0.001 and shift.max() <= 1, mean.max() <= 0.80,
          f"over {len(gamma):,} keys that pass, the root mean square lies in {mean.min():.3f} B to {mean.max():.3f} B, and one shift reaches {np.sqrt(shift.max()):.3f} B")
    worst = 0
    for u in [rng.standard_normal(256) * x for x in (0.1, 0.5, 1, 2, 3)] + [np.eye(256)[0] * x for x in (1, 2, 3, 4)]:
        e = np.zeros(50)
        e[0] = 1
        for x in np.cosh(u):                                           # E exp<c, u> is a symmetric polynomial in cosh(u_j)
            e[1:] += x * e[:-1].copy()
        worst = max(worst, (np.log(e[49]) - log_choose(256, 49)) / (49 / 512 * u @ u))
    check("the constant for challenges", worst <= KAPPA, worst <= 1.0, f"exact moments reach {worst:.4f} of at most {KAPPA:.4f}")
    level, top = [], []
    for s in (2, 8, 16, 21):
        d = rng.standard_normal((20000, 128)) ** 3
        d[:4] = np.arange(128) < np.arange(1, 5)[:, None]              # one to four equal peaks
        d -= d.mean(1, keepdims=True)
        d *= np.sqrt(256 * CAP1 / (d * d).sum(1, keepdims=True)) / CAP0
        most = (-np.log1p(-s * (1 + d) / 128)).sum(1).max()
        level.append(most <= log_moment(s) + 1e-9)
        top.append(most <= log_moment(s, 5.5) + 1e-9)
    check("the worst spectrum", all(level), any(top), f"no spectrum at the caps passes one pair at {PEAK:.3f} times the mean")


def simulate(b=0.5, J=8, n=400000):
    tail = lambda i, t: log_choose(J, i) + norm.logsf(t - b / 2) + (i - 1) * norm.logsf(t + b / 2)
    tau = b * np.array([brentq(lambda t: tail(i, t) + 25 * np.log(2), -2, 12) for i in range(1, J + 1)])
    share = np.exp(tau) / np.exp(tau).sum()
    due = (1 - np.exp(-0.2)) / 0.2 * (1 - np.exp(-3)) * J / np.exp(tau).sum()
    out = {}
    for rule in ("ranked", "first pass", "one exponential per challenge"):
        x = rng.standard_normal((n, J))                                # the nonce along J orthogonal shifts of length b
        low = rng.random((n, J)) * 0.2                                 # a public window for each challenge
        i = rng.choice(J, size=n, p=share) if rule != "first pass" else np.zeros(n, dtype=int)
        cap = tau[i] if rule != "first pass" else np.full(n, tau[J // 2])
        E = rng.exponential(size=(n, J if rule.startswith("one") else 1)) - cap[:, None]
        value = -b * x - b * b / 2 + E
        bit = (value >= low) & (value < low + 3)
        hit = np.cumsum(bit, 1) - (i + 1)[:, None] + 2 * J * (1 - bit) == 0
        ok = hit.any(1)
        k, z, m = hit.argmax(1)[ok], x[ok], ok.sum()
        own = z[np.arange(m), k] + b
        others = (z.sum(1) - z[np.arange(m), k]) / np.sqrt(J - 1)
        counts = np.bincount(k, minlength=J)
        out[rule] = [(ok.mean() - due) / np.sqrt(due * (1 - due) / n), own.mean() * np.sqrt(m), others.mean() * np.sqrt(m),
                     np.abs(counts - m / J).max() / np.sqrt(m / J)]
        print(f"     {rule}: rate {ok.mean():.4f} for {due:.4f}; in standard errors: rate, own shift, other shifts, picks", " ".join(f"{v:.1f}" for v in out[rule]))
    holds = {rule: max(abs(v) for v in out[rule][1:]) < 4 for rule in out}
    check("the simulation", holds["ranked"] and abs(out["ranked"][0]) < 4, holds["first pass"] or holds["one exponential per challenge"], f"B = {b}, J = {J}")


def main():
    print(f"mean shift over B: {RATIO:.4f}; constant {KAPPA:.4f}; peak {PEAK:.3f}")
    b = bound(5)
    one = fit(b, 1)[1][0] / b
    check("one challenge", abs(one - 9) < 0.011, abs(fit(b, 1, bits=69)[1][0] / b - 9) < 0.011, f"the cap is {one:.2f} B, as in the signing layer")
    sizes = (1, 4, 8, 16, 32, 64)
    for form, how in (("Table 1, M delta_0 <= 2^-70 by the shifted nonce", {}), ("the sharper bound, delta_0 <= 2^-70", dict(form="tail", over="Z"))):
        print(form + ", J =", *sizes)
        for g in (4, 5, 6):
            print(f"  scales ({g}, {4 * g}), B = {bound(g):.4f}:", " ".join(f"{fit(bound(g), J, **how)[0]:.3f}" for J in sizes))
    print("the caps of Table 1, in units of B/200")
    for g in (4, 5, 6):
        for J in sizes:
            print(f"  ({g}, {4 * g}), J = {J}:", *np.rint(fit(bound(g), J)[1] / bound(g) * 200).astype(int))
    for J in (1, 8, 16, 32, 64):
        M, caps = fit(b, J)
        every = np.log2((J / np.arange(1, J + 1) * one_score(caps, b)).sum() / np.exp(caps).sum())
        loose, sharp = delta(b, caps), delta(b, caps, form="tail")
        x = 2**every / (1 - 0.975 / M)                                 # over the least chance of no pick
        print(f"J = {J}: caps in units of B", " ".join(f"{t / b:.1f}" for t in caps[:16]) + (" ..." if J > 16 else ""))
        print(f"  the moment of order 512 exceeds one by at most {(np.expm1(512 * np.log1p(x)) - x) / (511 * x):.3f} times 511 delta_0")
        print(f"  log2 delta_0: for every set {every:.1f}; in the mean {loose[0]:.1f}, or {sharp[0]:.1f} by the sharper bound (ranks 2 and up {sharp[1]:.1f}); "
              f"511 delta_0 2^60 = {511 * 2 ** (60 + loose[0]):.2f} or {511 * 2 ** (60 + sharp[0]):.2f} nat")
    print("M at J = 16 and B = 0.0523, one change at a time")
    b = 0.0523
    steps = (("Table 1", {}), ("B in place of the mean shift", dict(ratio=1.0)),
             ("and the tail integrated, scores centred at -B^2/2", dict(ratio=1.0, form="tail", centre=-b * b / 2)),
             ("and divided by Z", dict(ratio=1.0, form="tail", centre=-b * b / 2, over="Z")),
             ("the mean shift again, scores centred at 0", dict(form="tail", over="Z")))
    for label, how in steps:
        M, caps = fit(b, 16, **how)
        print(f"  {label}: {M:.4f}; caps 1, 2, 16: {caps[0] / b:.2f} {caps[1] / b:.2f} {caps[15] / b:.2f}")
    b, slope = 0.0612, (PEAK - 1) * RATIO**2 / (1 - RATIO**2)
    joint = np.max([lost(b, 16, ratio=t**0.5, peak=1 + slope * (1 - t) / t) for t in np.linspace(0.1, 1, 19)], axis=0)
    print(f"a key test that caps only the sum, J = 16 and B = {b}: {fit(b, 16, table=joint)[0]:.3f}, against {fit(b, 16)[0]:.3f} with two caps")
    premises()
    simulate()
    return good


if __name__ == "__main__":
    sys.exit(0 if main() else 1)
