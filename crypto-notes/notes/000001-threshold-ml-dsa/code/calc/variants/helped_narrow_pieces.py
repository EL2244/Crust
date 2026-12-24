"""Narrower pieces in place of a centre on the ramp 9 of 17 (proofs/glaze-helpers-whole.md, section 3).

Run: python3 helped_narrow_pieces.py   (under a minute)

With no centre the challenge multiplies the sum of all 24,310 pieces. Narrower pieces shorten this sum, and they leave less of the
budget to the estimates, so the rest grows. For each variance v of a piece the script splits what is left of the budget between
the row's sizes 3 and 7 for the shortest rest, in real numbers. It narrows the nonces until the verifier's bounds meet the same
variances as on the row, so the format passes at the same rate. B is the row's, times the ratio that the model of the key check
in _pingo.py gives. Level and chain follow the base's rule on the integers. Two other rules take the level in proportion to B, at
the row's ratio: one keeps the row's nonces, and one takes the deviations with the fewest attempts, with a centre and without.
Controls: with the centre the split returns the row's rest, and estimates of size 3 alone miss it.
"""
from scipy.optimize import minimize, minimize_scalar

from _helped_model import *
from _helped_rows import RAMP, RHO, ROWS, rest_variance, whole

residual = rime("_rests").residual
ROW = next(r for r in ROWS if r[:5] == ("ramp", 17, 17, 8, 9))
_, T, N, F, A, FIRST, SECOND = ROW[:7]
G, X, UNIT, CAP = N - A + 1, N - F, np.array([float(x) / 2**20 for x in RHO]), 496 * 4**12 / float(RHO[0])


def shortest(v, sizes=(3, 7), centre=np.inf):
    """(variance of the shortest rest, variances of the noises) under the budget of section 2, for pieces of variance v."""
    away = np.arange(G)  # holders of a piece outside the active set
    count = np.array([comb(N - A, j) * comb(A - 1, G - 1 - j) for j in away], float)
    kinds = [(s, i) for s in sizes for i in range(s)]
    features = np.array([[comb(G - 1 - j, i) * comb(j, s - 1 - i) for j in away] for s, i in kinds], float)
    groups = np.array([comb(A - 1, i) * comb(N - A, s - 1 - i) for s, i in kinds], float)
    left = 1 - 1 / (comb(X, G) * v) - 1 / (X * centre)
    noises = lambda x: {s: comb(G, s)**2 / comb(X, s) / (left * y) for s, y in zip(sizes, (x, 1 - x))}
    rest = lambda x: residual(count * v, 1 / (G - away), features, groups * np.array([noises(x)[s] for s, _ in kinds]))
    x = minimize_scalar(rest, bounds=(0.01, 0.99), method="bounded", options=dict(xatol=1e-8)).x if len(sizes) > 1 else 1
    return rest(x), list(noises(x).values())


printed, met = float(rest_variance(ROW)[0] / RHO[0]), np.array([FIRST, SECOND])**2 + 49 * np.array(whole(ROW))
model = lambda rest, first, second: pad(A, N, rest, np.sqrt(UNIT), first, second)[0]
tries = lambda top: exp(top) / -expm1(-WINDOW) / passing(FIRST, SECOND, whole(ROW))


def bare(v):
    """(rest, noises, shares added to the variances of the summed nonces on the row, B) with no centre."""
    (rest, noises), added = shortest(v), 49 * comb(N, A - 1) * v * UNIT
    return rest, noises, added / np.array([FIRST, SECOND])**2, ROW[7] / 1e4 * model(rest, *np.sqrt(met - added)) / model(printed, FIRST, SECOND)


print(f"The row, with its centre: rest {printed:.4f}, B {ROW[7] / 1e4}, level {ROW[8] / 100}, {tries(ROW[8] / 100):.1f} attempts. Sample ends at {CAP:.0f} units")
print("No centre: v | rest | noises of sizes 3 and 7 | share added to the row's variances of the summed nonces, first and second part, % | B")
best = minimize_scalar(lambda v: bare(v)[3], bounds=(2, 20), method="bounded", options=dict(xatol=1e-6)).x
for v in (float(RAMP[N, A][0]), 10, 9, best, 7, 6, 5, 4):
    rest, noises, share, b = bare(v)
    print(f"   {v:.2f} | {rest:.4f} | {noises[0]:.0f}, {noises[1]:.0f}{' (past Sample)' if max(noises) > CAP else ''} | {100 * share[0]:.1f}, {100 * share[1]:.1f} | {b:.4f}" + (" (the least)" if v == best else ""))
for what, v in (("the row's pieces", float(RAMP[N, A][0])), ("the pieces with the least B", best)):
    top, n, _ = exact(A, F, ceil(bare(v)[3] * 1e4) / 1e4)
    print(f"On {what}: level {top}, chain {n}, {tries(top):.1f} attempts, {100 * (tries(top) / tries(ROW[8] / 100) - 1):.0f}% more than with the centre")
def smooth(rest, x, dev):
    """Attempts at the deviations dev, beside a vector of variances x that the challenge multiplies."""
    return exp(ROW[8] / 100 * model(rest, *dev) / model(printed, FIRST, SECOND)) / -expm1(-WINDOW) / passing(*dev, x)


scale = np.array([FIRST, SECOND])
fewest = lambda rest, x: (lambda r: (r.fun, r.x * scale))(minimize(lambda y: smooth(rest, x, y * scale), [1, 1], method="Nelder-Mead", options=dict(xatol=1e-7, fatol=1e-9)))
for what, rule in (("the row's nonces", lambda rest, x: (smooth(rest, x, scale), scale)), ("the deviations with the fewest attempts", fewest)):
    at, centred = (lambda v: rule(shortest(v)[0], comb(N, A - 1) * v * UNIT)), rule(printed, whole(ROW))[0]
    v = minimize_scalar(lambda v: at(v)[0], bounds=(2, 20), method="bounded", options=dict(xatol=1e-5)).x
    share = 4900 * comb(N, A - 1) * v * UNIT / at(v)[1]**2
    print(f"With {what}: {centred:.1f} attempts with the centre; fewest without at v = {v:.1f}, shares {share[0]:.1f} and {share[1]:.1f}%, {100 * (at(v)[0] / centred - 1):.0f}% more;"
          f" on the row's pieces {100 * (at(float(RAMP[N, A][0]))[0] / centred - 1):.0f}% more")
again, one = shortest(float(RAMP[N, A][0]), centre=float(RAMP[N, A][2]))[0], shortest(float(RAMP[N, A][0]), (3,), float(RAMP[N, A][2]))[0]
print(f"controls: with the centre the split gives {again:.4f}; size 3 alone {one:.3f}")
print("all checks and controls hold" if abs(again / printed - 1) < 1e-3 < 0.02 < one / printed - 1 and exact(A, F, ROW[7] / 1e4)[:2] == (ROW[8] / 100, ROW[9]) else "FAILED")
