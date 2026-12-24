#!/usr/bin/env python3
"""Counts of Moulin's public values on the crates, against the model (security/moulin-distributions.md, Table 1).

Run: python3 statistics-crates.py [FILE]

The lines come from the examples named counts of moulin-unaided (on the lattice engine) and moulin-majority (under the sealed layer), on fixed seeds.
They stand in _statistics-crates.txt.xz, each part under the command that made it. Tests, controls and the bound of 0.01 over all tests were fixed before the runs.
The tests read rows 1 to 4 of the table. A score is a count's distance from the model in deviations. A chance is two-sided, but for the largest count
of range bits, where it is the chance of so large a count in any pair of batches. Controls plant a fault in the lines and must be seen.
"""
import contextlib
import io
import lzma
import sys
from pathlib import Path
import numpy as np
from scipy import stats

HERE = Path(__file__).resolve().parent
laws = {}
with contextlib.redirect_stdout(io.StringIO()):
    exec((HERE / "statistics-laws.py").read_text().split("for name, lo, hi, B in ROWS:")[0], laws)
P, OUT = laws["P"], float(laws["out"])
grid = (np.arange(40000, dtype=np.int64) * 2 + 1) * (P // 80000)
PLACE = 8 * (8 * grid // P) + (grid >> 34 & 7)          # the eighth of the range and the eighth of a cell
edges = np.unique(np.concatenate([np.arange(0, P, 2**34), -(-np.arange(9) * P // 8)]))
SHARE = np.bincount(8 * (8 * edges[:-1] // P) + (edges[:-1] >> 34 & 7), np.diff(edges)) / P
MODEL = {key: (laws["mean_accept"](lo, hi), np.bincount(PLACE, np.array(laws["accept"](grid, lo, hi, 0), dtype=float)) / np.bincount(PLACE))
         for key, (_, lo, hi, _) in (("standard", laws["ROWS"][0]), ("lopsided", laws["ROWS"][2]))}
NOISE = np.array(laws["mass"], dtype=float)             # the noise E, in steps of 2^31


def read(text):
    parts, lines = {}, None
    for line in text.splitlines():
        if line.startswith("#"):
            lines = parts.setdefault(line[1:].strip(), [])
        else:
            lines.append(line.split())
    for command, lines in parts.items():
        whole = [x for x in lines if x[2] != "ended"]
        chars = lambda k: np.array([list(x[k]) for x in whole])
        out = (chars(2) == "0").reshape(len(whole), 32, 2)
        yield command, dict(key=np.array([int(x[0]) for x in whole]), batch=np.array([int(x[1]) for x in whole]), out=out, letter=chars(3),
                            eighth=np.char.replace(chars(4), "-", "8").astype(int), cell=np.char.replace(chars(5), "-", "8").astype(int), ended=len(lines) - len(whole))


def normal(z):
    return z, 2 * stats.norm.sf(abs(z))


def share(hits, trials, p):
    return normal((hits - trials * p) / (trials * p * (1 - p))**0.5)


def chi(value, dof):
    return (value - dof) / (2 * dof)**0.5, 2 * min(stats.chi2.sf(value, dof), stats.chi2.cdf(value, dof))


def spread(hits, trials, p):
    """Counts by group against their binomial variance. The sum of squares is read as a scaled chi-square of its exact mean and variance."""
    var = trials * p * (1 - p)
    value, fourth = ((hits - trials * p)**2 / var).sum(), (2 + (1 - 6 * p * (1 - p)) / var).sum()
    scale = fourth / (2 * len(hits))
    return chi(value / scale, len(hits) / scale)


def by(groups, values):
    return np.bincount(np.unique(groups, return_inverse=True)[1], values)


def tests(d, key):
    """Each test as name, figure, score and chance."""
    mean, p0 = MODEL[key]
    out, live = d["out"], np.isin(d["letter"], list("ras"))
    ok = np.isin(d["letter"], list("as"))
    n, rows = len(out), []
    add = lambda name, figure, result: rows.append((name, figure, *result))
    rate = lambda hits, trials: f"{hits / trials:.5f} of {trials:,}"
    for c, name in enumerate(("first", "second")):
        add(f"{name} candidates out of range", rate(out[:, :, c].sum(), 32 * n) + f", for {OUT:.5f}", share(out[:, :, c].sum(), 32 * n, OUT))
        add(f"{name} candidates, spread among batches", "", spread(out[:, :, c].sum(1), np.full(n, 32), OUT))
        add(f"{name} candidates, spread among keys", "", spread(by(d["key"], out[:, :, c].sum(1)), by(d["key"], np.full(n, 32)), OUT))
        pairs = (out[:-1, :, c].sum(1) + out[1:, :, c].sum(1))[d["key"][:-1] == d["key"][1:]]
        add(f"{name} candidates, most in two batches in a row", f"{pairs.max()} of 64", (None, min(1, len(pairs) * stats.binom.sf(pairs.max() - 1, 64, OUT))))
    add("void attempts", rate(out.all(2).sum(), 32 * n) + f", for {OUT**2:.5f}", share(out.all(2).sum(), 32 * n, OUT**2))
    flat = out.reshape(n, 64) - OUT
    add("range bits of neighbouring attempts, correlation", *tie(flat[:, :-2].ravel(), flat[:, 2:].ravel(), OUT * (1 - OUT)))
    place = 8 * d["eighth"] + d["cell"]
    counts = np.bincount(place[live], minlength=64)
    add("opened value, by eighth of the range and of a cell", "", chi(((counts - SHARE * live.sum())**2 / (SHARE * live.sum())).sum(), 63))
    add("accepted", rate(ok.sum(), live.sum()) + f", for {mean:.5f}", share(ok.sum(), live.sum(), mean))
    hits = np.bincount(place[ok], minlength=64)
    for name, axis in (("the range", 1), ("a cell", 0)):
        got, due, var = (x.reshape(8, 8).sum(axis) for x in (hits, counts * p0, counts * p0 * (1 - p0)))
        add(f"accepted, by eighth of {name}", "", chi(((got - due)**2 / var).sum(), 8))
    lean = p0 - mean
    slope, error = ((hits - counts * mean) * lean).sum() / (counts * lean**2).sum(), (mean * (1 - mean) / (counts * lean**2).sum())**0.5
    add("accepted, slope on the model's chance at the opened value", f"{slope:.2f} ({error:.2f}), for 1", normal((slope - 1) / error))
    second = live & out[:, :, 0]
    add("accepted on a second candidate", rate((ok & second).sum(), second.sum()), share((ok & second).sum(), second.sum(), mean))
    spare = live & ~out[:, :, 0] & out[:, :, 1]
    add("accepted beside an unused candidate out of range", rate((ok & spare).sum(), spare.sum()), share((ok & spare).sum(), spare.sum(), mean))
    b, var = np.where(live, ok - mean, 0), mean * (1 - mean)
    block, held = b.reshape(-1, 4), live.reshape(-1, 4)
    both = lambda x, y, u, w: tie(x[u & w], y[u & w], var)
    pairs = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    join = lambda a, side: np.concatenate([a[:, pair[side]] for pair in pairs])
    add("accept bits of a block, correlation", *both(join(block, 0), join(block, 1), join(held, 0), join(held, 1)))
    for i, j in pairs:
        add(f"   attempts {i + 1} and {j + 1}", *both(block[:, i], block[:, j], held[:, i], held[:, j]))
    for lag in range(1, 17):
        add(f"accept bits {lag} places apart", *both(b[:, :-lag], b[:, lag:], live[:, :-lag], live[:, lag:]))
    sums, sizes = block.sum(1).reshape(n, 8), held.sum(1).reshape(n, 8)
    cross, count = (sums.sum(1)**2 - (sums**2).sum(1)).sum() / 2, (sizes.sum(1)**2 - (sizes**2).sum(1)).sum() / 2
    add("accept bits of two blocks of a batch", f"{cross / count / var:+.4f} ({count**-0.5:.4f})", normal(cross / var / count**0.5))
    add("accept bit and the first range bit of the next attempt", *tie(b[:, :-1][live[:, :-1]], (out[:, 1:, 0] - OUT)[live[:, :-1]], (var * OUT * (1 - OUT))**0.5))
    e = d["eighth"]
    apart = lambda x, y, both: chi(8 * ((np.bincount((x - y)[both] % 8, minlength=8) - both.sum() / 8)**2).sum() / both.sum(), 7)
    for i, j in pairs:
        add(f"opened values of attempts {i + 1} and {j + 1} of a block, distance in eighths", "", apart(e.reshape(-1, 4)[:, i], e.reshape(-1, 4)[:, j], held[:, i] & held[:, j]))
    for lag in range(1, 17):
        add(f"opened values {lag} places apart, distance in eighths", "", apart(e[:, :-lag], e[:, lag:], live[:, :-lag] & live[:, lag:]))
    add("accepted, by place in the batch", "", chi(((b.sum(0))**2 / (live.sum(0) * var)).sum(), 32))
    add("accepted, by place in the block", "", chi((block.sum(0)**2 / (held.sum(0) * var)).sum(), 4))
    late, early = (b[:, s].sum() / live[:, s].sum() for s in (slice(16, 32), slice(0, 16)))
    add("accepted, second half of a batch less first", f"{late - early:+.4f}", normal((late - early) / (4 * var / live.sum())**0.5))
    add("accepted, spread among batches", "", spread(ok.sum(1), live.sum(1), mean))
    add("accepted, spread among keys", "", spread(by(d["key"], ok.sum(1)), by(d["key"], live.sum(1)), mean))
    start = d["batch"] == 0
    add("accepted in the first 16 attempts of a key", rate(ok[start, :16].sum(), live[start, :16].sum()), share(ok[start, :16].sum(), live[start, :16].sum(), mean))
    runs = np.diff(np.flatnonzero(np.concatenate([[True], ok[live], [True]]))) - 1
    due = ok.sum() * (1 - mean)**10
    add("ten refusals or more in a row", f"{(runs >= 10).sum()} for {due:.1f}, longest {runs.max()}",
        (((runs >= 10).sum() - due) / due**0.5, min(1, 2 * min(stats.poisson.sf((runs >= 10).sum() - 1, due), stats.poisson.cdf((runs >= 10).sum(), due)))))
    return rows


def tie(x, y, var):
    r = (x * y).sum() / (len(x) * var)
    return f"{r:+.4f} ({len(x)**-0.5:.4f})", normal(r * len(x)**0.5)


def planted(d, rng):
    """Changed copies of the lines. The shares shrink with the root of the count of batches, and the last fault is planted in the longest part alone."""
    copy = lambda: {k: v.copy() if isinstance(v, np.ndarray) else v for k, v in d.items()}
    tied, later, raised, leaning, shared, loose = (copy() for _ in range(6))
    scale, live = (1024 / len(d["key"]))**0.5, np.isin(d["letter"], list("ras"))
    block = tied["letter"].reshape(-1, 4)
    at = (rng.random(len(block)) < 0.1 * scale) & live.reshape(-1, 4)[:, [0, 2]].all(1)
    block[at, 2] = block[at, 0]
    for i in (0, 1):
        at = (rng.random(len(live)) < 0.8 * scale) & live[:, i] & live[:, i + 5]
        later["letter"][at, i + 5] = later["letter"][at, i]
    raised["letter"][(raised["letter"] == "r") & (rng.random(raised["letter"].shape) < 0.045 * scale)] = "s"
    pair = leaning["out"][1:3].reshape(64, 2)
    free = rng.permutation(np.flatnonzero(~pair.any(1)))
    pair[free[: 21 - pair[:, 1].sum()], 1] = True
    e = shared["eighth"].reshape(-1, 4)
    at = (rng.random(len(e)) < 0.15 * scale) & live.reshape(-1, 4)[:, [1, 3]].all(1)
    step = np.subtract(*rng.choice(len(NOISE), (2, at.sum()), p=NOISE / NOISE.sum())) * 2.0**34 / P
    e[at, 3] = np.floor(e[at, 1] + rng.random(at.sum()) + step).astype(int) % 8
    loose["cell"][live] = rng.permutation(loose["cell"][live])
    flat = [("the accept bit does not follow the place of the opened value in its cell", loose)]
    return [(f"the third accept bit of a block copies the first in {10 * scale:.1f}% of blocks", tied),
            (f"accept bits 6 and 7 of a batch copy bits 1 and 2, each in {80 * scale:.0f}% of batches", later),
            (f"{4.5 * scale:.1f}% of refusals pass", raised), ("21 of the 64 second candidates of two batches are out of range", leaning),
            (f"two attempts of a block share the mask r in {15 * scale:.1f}% of blocks", shared)] + flat * int(live.sum() > 300000)


file = Path(sys.argv[1]) if len(sys.argv) > 1 else HERE / "_statistics-crates.txt.xz"
parts = list(read(lzma.decompress(file.read_bytes()).decode() if file.suffix == ".xz" else file.read_text()))
results = [(command, d, "lopsided" if "lopsided" in command else "standard") for command, d in parts]
results = [(command, d, key, tests(d, key)) for command, d, key in results]
total = sum(len(rows) for *_, rows in results)
bound = 0.01 / total
for command, d, key, rows in results:
    letters = dict(zip(*np.unique(d["letter"], return_counts=True)))
    accepted, unfit, n = letters.get("a", 0) + letters.get("s", 0), letters.get("a", 0), d["letter"].size
    print(f"{command}\n{len(set(d['key']))} keys, {len(d['key']):,} batches, {n:,} attempts; {d['ended']} batches ended by chance, {letters.get('n', 0)} attempts found no challenge")
    for name, figure, score, chance in rows:
        print(f"   {name}: {figure + '; ' if figure else ''}{'' if score is None else f'score {score:+.1f}, '}chance {chance:.2g}" + (" BEYOND THE BOUND" if chance < bound else ""))
    signed, reach = letters.get("s", 0), stats.norm.isf(bound / 2)
    print(f"   signed: {signed:,}, or {signed / n:.4f} ({(signed * (n - signed) / n**3)**0.5:.4f}) of all attempts; accepted with no signature {unfit / accepted:.4f} ({unfit**0.5 / accepted:.4f})")
    print(f"   the bound is {reach:.1f} deviations: a correlation of {reach / (n / 4)**0.5:.3f} for one pair of places in a block, and {reach * (0.59 * 0.41 / n)**0.5:.4f} in the rate of acceptance")
    for name, changed in planted(d, np.random.default_rng(1)):
        least = min(tests(changed, key), key=lambda row: row[3])
        print(f"   control, {name}: {'seen' if least[3] < bound else 'NOT SEEN'} ({least[0].strip()}, chance {least[3]:.1g})")
chances = np.array([row[3] for *_, rows in results for row in rows])
print(f"{total} tests, bound {bound:.1g} each: {(chances < bound).sum()} beyond it; least chance {chances.min():.2g}; under 0.01: {(chances < 0.01).sum()}, for {0.01 * total:.1f}; under 0.05: {(chances < 0.05).sum()}, for {0.05 * total:.1f}")
