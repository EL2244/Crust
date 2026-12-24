"""The nonce on a grid on the rows of a menu (proofs/glaze-menu.md, the section on the grid).
How to apply it to a row r of _glaze_menu.py: g = on_grid(r) takes the rounding of cells out of the variances, fits the row again (settle, or fit with wide=True),
picks the counts N_j with q mod N_j at most 64 by counted(), and gives the row with its bytes set, and the counts. conditions(g, cells) lists what the grid asks of the row."""
import _glaze_grid as grid
from _glaze_grid import CAP, TRIES, leaves, plain, row_bytes, spectra, third, values
from _glaze_menu import *

SHARE = 0.001  # the union bound, over all rests of a size, on a failure of the leaf condition
COUNTS = [n for n in range(340, 2049) if Q % n <= 64]
DIVISORS = [n for n in COUNTS if Q % n == 1]


def split(r, cells, least_, count=1000, keep=0.2, steps=10, seed=1):
    """tail() of _glaze_grid.py at the level ln 2, which also returns the leaves of its last samples with their chance."""
    rng, shape = np.random.default_rng(seed), (count, 2, r.fmt.l + r.fmt.k, 128)
    at = lambda z: leaves(spectra(values(z, r), r))
    z = rng.standard_normal(shape, np.float32)
    f, chance, beta, bank = third(at(z), cells), 1.0, 0.35, []
    while chance > least_:
        edge = np.quantile(f, 1 - keep)
        if edge >= CAP:
            return chance * float((f > CAP).mean()), bank
        chance *= keep
        pick = rng.choice(np.flatnonzero(f >= edge), count)
        z, f = z[pick], f[pick]
        for _ in range(steps):
            y = np.float32(sqrt(1 - beta * beta)) * z + np.float32(beta) * rng.standard_normal(shape, np.float32)
            g = third(at(y), cells)
            ok = g >= edge
            z[ok], f[ok] = y[ok], g[ok]
            beta = min(0.6, beta * exp(0.8 * (ok.mean() - 0.35)))
        bank.append((chance, at(z[::4])))
    return chance, bank


def counted(r, share=SHARE, pool=COUNTS, most=14):
    """The counts with few bytes whose union bound on a failed leaf condition is under share. Samples of earlier runs propose and screen the candidates."""
    k, goal, at = r.fmt.k, share / r.rests, lambda v: {c: 2 * grid.cap(v * (c / (Q - 1)) ** 2).sum(-1) for c in pool}
    banks, seen = [(1.0, at(plain(r, 2000)))], set()
    total = lambda t, c: sum(t[n][:, j] for j, n in enumerate(c))
    for _ in range(most):
        tables = [{c: t[c].mean(0) + z * t[c].std(0) for c in pool} for _, t in banks[-12::2] + banks[:1] for z in (0, 2, 4, 8)]
        found = {tuple(min((c for c in pool if c >= 682 or j == k - 1), key=lambda c: log2(c) + mu * t[c][j]) for j in range(k)) for t in tables for mu in np.geomspace(0.05, 30, 150)}
        c = next(c for c in sorted(found - seen, key=row_bytes) if not any(p * (total(t, c) > CAP).mean() > goal for p, t in banks))
        x, bank = split(r, c, goal / 5)
        if x <= goal:
            return c, x * r.rests
        seen.add(c)
        banks += [(p, at(v)) for p, v in bank]


def on_grid(r, wide=False, **k):
    g = lift(r, noise=256, cells=round(r.cells * 0.895))
    f = sqrt(mean_gamma(g) / mean_gamma(r))
    g = fit(g, **k) if wide else blocked(settle(g._replace(b5=round(r.b5 * f), m1=round(r.m1 * f))))
    cells, union = counted(g)
    return lift(g, cells=row_bytes(cells)), cells, union


def conditions(r, cells, seed=2):
    """All conditions of _glaze_menu_checks.py, with the price of a try in place of that of a nonce, and those of the grid."""
    import _glaze_menu_checks as checks
    x, env, c1 = checks.conditions(r), checks.centred.S[3], r.sizes[0]
    dev, d = np.sqrt(np.array([float(r.variances[1])] * (r.fmt.k - 1) + [float(r.variances[2])]) + 256), np.array([Q // n for n in cells])
    rate, most, flat = math.prod((1 - Q % n / Q) ** 256 for n in cells), exp(CAP) / TRIES, 1 / r.fmt.tau + sqrt(254) / r.fmt.spread
    tree = 2 ** 14 * 4.0 ** -51 / 2 * (most + most * most / (1 - most)) * 1.001 + 2.0 ** -92 + 2.0 ** -99
    each = 1.001 * TRIES / rate * (c1 * (checks.divergence(r.variances[0]) + env["d_round"]) + 2.0 ** -118.1 + env["shifts"](0, 2.0 ** -44)[1] + env["D_CONV"] + tree) + env["d_dither"] + env["shifts"](2.0 ** -65, 0)[0] + 257 * env["P_CUT"]
    s = third(plain(r, 3000, seed), cells)
    y = dict(union=r.rests * split(r, cells, 2e-4 / r.rests, seed=seed)[0], mean=s.mean(), top=np.quantile(s, 0.999), sim=256 * float(grid.cap((dev / d) ** 2).sum()), side=int((12 * dev / d).max()) + 2, points=float((2 * (12 * dev // d + 2) + 1).mean()),
             cut=log2(256 * (2 * d / dev * stats.norm.pdf(12) + 2 * stats.norm.sf(12)).sum()), rate=rate, attempt=log2(each), kappa=log2(r.big_b * sqrt(flat / (1 - float(r.omega2)))), devs=(log2(r.variances[0]) / 2, log2(dev.min()), log2(dev.max())))
    y["loss"] = x["loss"] + r.units * max(each - 2.0 ** -80.8, 0) / LN2
    tests = dict(counts=all(1 <= Q % n <= 64 and n <= 2048 for n in cells) and min(cells[:-1]) >= 682 and r.cells == row_bytes(cells) and r.opt.noise == 256, leaf=y["union"] <= 2 * SHARE, simulator=y["sim"] <= CAP, window=y["cut"] <= -92 and y["side"] <= 19,
                 words=y["kappa"] < -3.2 and r.omega2 > 2 ** -6 and 14.1 < y["devs"][0] < 15.5 and 12 < y["devs"][1] and y["devs"][2] < 14.4, tries=each < 2.0 ** -78 and x["e1"] <= -65 and x["e2"] <= -44 and env["errors"](r)[0] * sqrt((1 + r.wide) / r.omega2) <= 2.0 ** -60)
    return dict(x, **y, fails=[a for a in x["fails"] if a != "samplers"] + [a for a, c in tests.items() if not c])


def pair(no, fmt, size, h, devs, base, fitted, comb_, d0, k, bar, cells):
    """A row with cells of 11 bits and the row on the grid at the same deviations and block: B, m_1, slack in millions, level and chain of each."""
    at = lambda x, **o: Menu(no, fmt, 17, 25, size, *devs, x[0], x[1], x[2] * 10 ** 6, comb_, d0, x[3], x[4], k, bar, 0, TILT if fmt == F65 else LESS, h, 44, 1, "17", Opt(fail=SHARES[size], **o))
    return at(base), at(fitted, noise=256, cells=row_bytes(cells)), cells


GRIDDED = [
    pair(1, F65, 17, 9, (127500, 30500, 55000), (14604, 223, 2164, 4421, 18), (14470, 221, 2145, 4379, 18), 64, 0, 15, 868, (829, 859, 912, 1001, 1227, 554)),
    pair(2, F65, 17, 6, (127500, 30500, 60000), (15072, 228, 2230, 4556, 19), (14934, 226, 2210, 4515, 19), 64, 0, 17, 862, (859, 879, 919, 1012, 1227, 497)),
    pair(3, F65, 18, 6, (127500, 30500, 60000), (11914, 173, 1785, 3676, 16), (11798, 171, 1769, 3641, 16), 64, 0, 7, 862, (829, 879, 935, 1054, 1274, 512)),
    pair(4, F65, 19, 6, (125000, 29500, 60000), (10782, 150, 1628, 3403, 15), (10662, 148, 1611, 3360, 15), 64, 0, 8, 918, (894, 935, 985, 1127, 1308, 497)),
    pair(5, F65, 21, 6, (122500, 29000, 55000), (9250, 106, 1417, 3042, 14), (9133, 105, 1401, 3000, 14), 64, 0, 8, 944, (982, 1001, 1035, 1127, 1308, 572)),
    pair(6, F65, 25, 6, (120000, 28000, 55000), (7423, 74, 1170, 2632, 13), (7303, 73, 1155, 2590, 13), 64, 0, 5, 974, (1084, 1127, 1168, 1227, 1408, 591)),
    pair(7, F87, 17, 6, (102500, 25000, 50000), (5885, 89, 972, 1797, 11), (5798, 88, 962, 1771, 11), 64, 228, 4, 1002, (985, 1001, 1021, 1060, 1127, 1308, 1536, 598)),
]
