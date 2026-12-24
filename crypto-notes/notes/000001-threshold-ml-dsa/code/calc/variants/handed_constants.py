"""Constants of ideas/test-hidden/handed-nonces.md: shells, scales, level, circle, coin, moduli, sizes of the equations and the loss.

Run: python3 handed_constants.py   (about four minutes)
Each row has three sets of widths, with level, circle and k0, in _handed_rows.json, which handed_costs.py chooses. Each check must hold, and each control must show its fault.
"""
import sys

from scipy.stats import chi
from sympy import isprime

import _two_round_pingo as TR
from _handed_prices import *

bad, rng = [], np.random.default_rng(3)


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


print("1. Shells. sigma_a | Q_0 to Q_15 | q_15 | log2 of the chance that a place passes 256")
for s in (14.0, 16.0, 20.0):
    Q, x = shells(s), np.arange(257, 400)
    far = log2(512 * np.exp(-x**2 / (2 * s * s)).sum() / (s * sqrt(2 * np.pi)))
    near = np.abs(np.sqrt(Q) / s / chi.isf(CUT + (1 - CUT) * np.array(TAILS[1:] + (0,)), 256) - 1).max()
    check(f"{s} | {', '.join(map(str, Q))} | {sqrt(Q[-1]) / s:.3f} | {far:.0f}; within {near:.0e} of the quantiles of chi", near < 1e-4 and far < -110)
a = np.rint(rng.normal(0, sqrt(14.0**2 - 1 / 12), (200000, 256)))
seen = [float(((a * a).sum(1) > q).mean()) for q in shells(14.0)[:10]]
check("200,000 rounded normal vectors pass Q_0 to Q_9 at " + ", ".join(f"{x:.4f}" for x in seen), max(abs(x - t) / sqrt(t / 2e5) for x, t in zip(seen, TAILS[1:])) < 4.5)

print("\n2. The level beside two rounds")
mine, theirs = extremes(0.07, 2, 14.0)[1, 2], TR.extremes(0.07, 2)[1, 2]
mean = lambda t: log(float(t[1] @ np.exp(60 * (t[0] + np.arange(len(t[1]))) * FINE))) / 60
less = mean(theirs) - mean(mine)
check(f"at B = 0.07 two cheaters lie {less:.4f} nat under those of two rounds, whose slack is {2 * TR.slack(0.07):.4f}", abs(less - 2 * TR.slack(0.07)) < 0.001)
fit = lambda *x: dict(zip(("level", "L", "k0"), geometry(*x))) | measure(*x, *geometry(*x))
g = fit(5, 3, 0.05, 14.0, 120)
low, flat = lack(5, 3, 0.0515, 14.0, g["level"], g["k0"] * g["L"] / G - EDGE, g["eps"], 0.29)[0], lack(5, 3, 0.05, 14.0, g["level"], g["L"] / G, g["eps"], 0.29)[0]
check(f"control: a bound 3% wider at the same level raises 2^65 (Z - 1) from {g['z']:.2f} to {low:.1f}", low > 3 * g["z"])
check(f"control: with k0 = 1 it is {flat:.1f}", flat > 1)
g = fit(2, 1, 0.043, 14.0, 4)
wide = lack(2, 1, 0.043, 14.0, g["level"], g["k0"] * g["L"] / G - EDGE, g["eps"], 0.29)[0]
check(f"beside one cheater the second case begins 0.1 nat under the level; from 0.29 on the count would be {wide:.2f} for {g['z']:.2f}", wide > 0.3)
check("control: nine compared bits fewer leave the coin at 2^%.1f" % log2(coin(2.8, 5, less=9)), coin(2.8, 5, less=9) > 2.0**-38)
check("the coin at Frazil's circle of 1.4898 nats has the error 2^%.1f, printed -43.7" % log2(coin(1.4898, 4)), abs(log2(coin(1.4898, 4)) + 43.7) < 0.15)

print("\n3. Rows. name, rounds for which the widths are chosen | n, f | cell, deviations | B | omega | g2 | sigma_a | P, its bits | L | k0 | level and circle, over the deviation of the sum | eta | 2^65 (Z - 1), t | log2 of the far end"
      " | further bits in the low digits, top bits | log2 of the coin's error, of eps_1 | sums of D^2 / 4^m: an attempt apart from a, under 10 + Q_0 / 1024; a pool | rho_1, p1, p2 | pass | log2 c0"
      " | bits lost: in all, by the tilt, by eps_1; on a circle of 2^24 points, and with 45 bits in a rotation too | log2 of the signatures in 2^65 attempts")
print("   A line that begins with 'out' misses the named conditions on sizes, moduli, scales and widths, and no printed figure up to 17 holders reads it.")
span = {}
for name, row in ROWS.items():
    for centred in (False, True):
        for rounds in (3.2, 3.1, 5):
            g, (N, n, f) = fitted(name, centred, rounds=rounds), (row[1], row[5], row[4])
            g2, sigma, P, L = scales(g["L"], g["aim"])
            g |= measure(n, f, g["b"], g["aim"], comb(N, f), g["level"], g["L"], g["k0"])
            (lost, c0, tilt, term), (apart, pool), out = loss(g, n, f, g["aim"]), sums(g["b"], g["aim"]), misses(row, g)
            finer = [loss(g | dict(eps=errors(n, g["b"], L, g["k0"], 24, nu)), n, f, g["aim"])[0] for nu in (43, 45)] if rounds == 3.2 else None
            line = (f"{name}{', centred' * centred}, {rounds} | {n}, {f} | {g['cell']}, {tuple(g['dev'])} | {g['b']:.4f} | {g['omega']:.3f} | {g2} | {sigma:.4f} | {P}, {log2(P):.2f} | {L:.3f} | {g['k0']} | "
                    f"{g['level']:.3f}, {g['level'] / g['b'] / sqrt(n):.2f}, {L / g['b'] / sqrt(n):.1f} | {g['eta']:.4f} | {g['z']:.3f}, {g['t']} | {g['low']:.1f} | {more_bits(L)}, {top_bits(L)} | {log2(coin(L, g['k0'])):.1f}, {log2(g['eps']):.1f} | "
                    f"{apart:.1f}, {10 + shells(g['aim'])[0] / 1024:.1f}; {pool:.1f} | {g['rho']:.2f}, {g['p1']}, {g['p2']} | {g['p']:.3f} | {c0:.1f} | {lost:.2f}, {tilt:.2f}, {term:.2f}"
                    + ("; %.2f, %.2f" % tuple(finer) if finer else "") + f" | {LOG_Q + log2(g['p'] * g['c']):.1f}")
            if out:
                print(f"out  ({', '.join(out)}) {line}", flush=True)
                continue
            check(line, isprime(P) and isprime(g["p1"]) and isprime(g["p2"]) and g["z"] <= 0.28 and g["low"] <= -160 and apart < 10 + shells(g["aim"])[0] / 1024 and pool < 53 and abs(sigma / g["aim"] - 1) < 1e-6)
            for key, x in (("z", g["z"]), ("far", g["low"]), ("P", log2(P)), ("lost", lost), ("level", g["level"] / g["b"] / sqrt(n)), ("circle", L / g["b"] / sqrt(n))):
                span.setdefault(key, []).append(x)
print("   over all sets that meet these conditions: " + ", ".join(f"{k} {min(x):.3f} to {max(x):.3f}" for k, x in span.items()))
row, g = ROWS["7 of 10, covering"], fitted("7 of 10, covering", False)
check(f"control: a circle a tenth longer on the covering misses {misses(row, g | dict(L=1.1 * g['L']))}", misses(row, g | dict(L=1.1 * g["L"])) == ["P"])
check("at sigma_a = 20 and B = 0.12 the sums reach %.1f, under %.1f, and %.1f, under 53" % (sums(0.12, 20.0)[0], 10 + shells(20.0)[0] / 1024, sums(0.12, 20.0)[1]), sums(0.12, 20.0)[0] < 10 + shells(20.0)[0] / 1024 and sums(0.12, 20.0)[1] < 53)
for s in (14.0, 20.0):      # a stop on the running sum of |a|^2 / 4^4, over m honest latents
    worst = max(min(m * (2.0**-85.9 - 128 * np.log1p(-2 * t * s * s / 256)) - t * ((s * s + 2) * m + 2**20) for t in np.geomspace(1e-6, 0.1, 400) * 128 / s**2) for m in np.geomspace(1, 17 * 2.0**65, 300))
    check(f"at sigma_a = {s} the sum for a has a mean of at most {s * s:.0f}, and it passes (sigma_a^2 + 2) m + 2^20 with chance under 2^{worst / log(2):.0f}", worst / log(2) < -270)
check("c_1 covers 0.514 p / (1 - p) at the end of the first case: " + ", ".join(f"{0.514 / expm1(gap(f)):.3f} under {C1(f)}" for f in (2, 1)), all(0.514 / expm1(gap(f)) <= C1(f) for f in (1, 2)))
print("   attempts for a longer life, over those for 2^65, with level and circle fitted afresh at the k0 of the row. name | for 2^64 signatures, and for 2^72 attempts: ratio, log2 of the far end, bits of P")


def longer(n, f, n0, g):
    """For 2^64 signatures and for 2^72 attempts: (pass at the fit for 2^65 attempts over pass at this fit, log2 of the far end, bits of P, whether level, circle and count have settled)."""
    b, aim, k0, cheats, out = g["b"], g["aim"], g["k0"], min(f, n - 1), []
    level = lambda more, L: least(lambda x: more * lack(n, cheats, b, aim, x / 4000, k0 * L / G - EDGE, errors(n, b, L, k0), gap(f))[0] <= 0.27, int(3900 * g["level"]), int(4700 * g["level"])) / 4000
    far = least(lambda x: below(n, cheats, b, aim, x / 1000) <= -160, int(12000 * b * sqrt(n)), int(19000 * b * sqrt(n))) / 1000
    circle = lambda x: max(g["L"], ceil(1000 * (far + x + EDGE) / ((G - 2 - k0) / G - 2 * 10.9 * sqrt(n0) * 2.0**-22)) / 1000 + 0.002)      # as in geometry()
    base = passes(level(1, g["L"]), g["L"], n0)
    for times in (lambda ratio: max(1, 0.5 * ratio / (g["p"] * g["c"])), lambda ratio: 128):      # the attempts over 2^65
        L, ratio, seen = g["L"], 1, [None]
        while len(seen) < 7 and (x := level(times(ratio), L)) != seen[-1]:
            L, seen = circle(x), seen + [x]
            ratio = base / passes(x, L, n0)
        out.append((ratio, below(n, cheats, b, aim, (G - 2 - k0) * L / G - x - 2 * margin(L, n0) - EDGE), log2(scales(L, aim)[2]), len(seen) < 7))
    return out


for name in ("5 of 7, 3 teams", "9 of 13, 6 teams", "9 of 13, ramp", "9 of 13, ramp, seven active", "3 of 4, 2 stock teams", "5 of 7, 3 stock teams", "9 of 13, 5 stock teams", "7 of 10, covering"):
    row, g = ROWS[name], fitted(name, False)
    fits = longer(row[5], row[4], comb(row[1], row[4]), g)
    check(f"{name} | " + " | ".join("%.3f, %.1f, %.2f" % x[:3] for x in fits), all(x[1] <= -160 and x[2] < 72 and x[3] for x in fits))
n, f, n0 = row[5], row[4], comb(row[1], row[4])
old = below(n, f, g["b"], g["aim"], (G - 2 - g["k0"]) * g["L"] / G - g["level"] - log(fits[1][0]) - 2 * margin(g["L"], n0) - EDGE)
check(f"control: on the covering the level for 2^72 attempts on the old circle leaves the far end at 2^{old:.0f}", old > -160)
lifts = lambda ring: sum(ring - i for i in range(ring)) + sum(ring - i for i in range(ring - 7))
check(f"a circle of 2^24 points adds {lifts(24) - lifts(22) + 2 + sum(b + 2**w + w for w, b in FINER) - sum(b + 2**w + w for w, b in DIGITS) + 4} bits or fewer to the 1,207 of a kit", lifts(24) - lifts(22) < 100)
check("each class modulo p1 holds its share within 2^%.1f" % log2(2561 * exp(-2 * np.pi**2 * 1.75**2)), 2561 * exp(-2 * np.pi**2 * 1.75**2) < 2.0**-72)

print("\n4. The test on the first part, on sampled keys: name | rho_1 | union bound over the rests on the share of keys with a root over it")
tw = np.exp(-1j * np.pi * np.arange(256) / 256)      # the first 128 values of the transform are then one root of each conjugate pair
for name, count in (("5 of 7, 3 stock teams", 40000), ("7 of 10, 5 teams", 40000)):
    row, g = ROWS[name], fitted(name, False)
    x = rng.integers(-4, 5, (count, 11, 256)) / sqrt(20 / 3) if row[8] == STOCK else rng.normal(0, 1, (count, 11, 256))
    s = abs(np.fft.fft(x * tw)[:, :, :128])**2
    one, two = s[:, :5].sum(1) * g["one"], s[:, 5:].sum(1) * g["two"]
    rate, control = (row[9] * float(((one / (one + two)).max(1) > k * g["rho"]).mean()) for k in (1, 0.85))
    check(f"{name} | {g['rho']:.2f} | {rate:.4f}; control: {control:.3f} at 0.85 of it", rate < 0.008 < control)

print("\n5. Bits of the sum of all terms of each equation, in order, for any seeds. N, f | an entry over 2^m | R2, R3, R1, K1, K2, K3")
top = ceil(0.12 * VARPI)
for N, f in ((4, 1), (5, 2), (7, 2), (7, 3), (9, 4), (10, 3), (13, 4), (13, 6), (16, 5), (17, 8), (19, 6), (25, 8)):
    e = lambda m: 2.0**(bits(m, N, f, 43) - 1) + 17 * comb(N - 1, f) * 2.0**(m + 43) + 2.0**32
    slack = e(34)                                                       # the last root of a relation of the third kind is bounded by its length alone
    room = 49.0 * top**2 + slack / 2.0**88                              # after K2: the mean of kappa^2, and with it each coefficient of H
    row = (16 * e(0) + (16 * e(0))**2, 4 * (2 * e(31) + 2.0**32 * e(0))**2 + e(31)**2 + 3 * e(16)**2, 4 * (232000 + 256 * e(4)**2) + 3 * e(6)**2,
           256 * e(14)**2 + e(34), 2.0**88 * (top**2 + 49 * e(34)) + e(64)**2 + e(33)**2 + e(34), 2.0**36 * (1e4 * room**2 + 2 * 4476**2 * 127 * room**2) + e(64)**2 + e(33)**2 + e(34))
    holds, low = max(row) < 2.0**254, 0.035 if N <= 13 else 0.04
    over_ = (slack / 2**88 + sqrt(slack / 2**36) / 100) / (low * VARPI)**2 / 2
    line = f"{N}, {f} | {log2(e(64)) - 64:.1f} | " + ", ".join(f"{log2(x):.0f}" for x in row) + f" | the bound on |kappa c| over B, at B = {low}: 1 + 2^{log2(over_):.1f}"
    check(line, holds and over_ <= 2.0**-13.9) if N <= 17 else print(("     " if holds else "over ") + line)
check(f"honest values fit Rest: (K2) under 2^{log2(2.0**88 * top**2):.1f} and (K3) under 2^{log2(2.0**36 * 1e4 * float(top)**4):.1f}", 2.0**36 * 1e4 * float(top)**4 < 2.0**128)
check(f"the roots of (R1) are at most 2^{log2(4 * shells(20.0)[-1] + 1) / 2:.2f}, and H at most 2^{log2(top**2 / 49):.1f}", 4 * shells(20.0)[-1] + 1 < 2**20 and top**2 / 49 < 2**38)
P0 = 2**255 - 171519
check(f"P_0 is a prime with roots of X^256 + 1, and a pool of 2^12 attempts folds in {levels(4096)} levels", isprime(P0) and P0 % 512 == 1 and levels(4096) == 21)
program = (2.002 * 2.0**28 * sqrt(37600 * 256 * 257 / 2) + 256 * 257 / 2) * 2.0**-84 + 256 * 257 / 2 * 2.0**-65
check(f"(O1): the errors of the program sum to 2^{log2(program):.3f}, and with the last rounding to 2^{log2(program + 256 * 2.0**-44):.2f}", program < 2.0**-39.8 and program + 256 * 2.0**-44 < 2.0**-35)
sys.exit(bool(bad))
