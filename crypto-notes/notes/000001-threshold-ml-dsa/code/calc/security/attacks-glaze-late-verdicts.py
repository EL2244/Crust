"""Glaze at 13 of 19: late key checks on rests that read u_0 narrow the hidden piece (proofs/glaze.md, the key check over all sets).

Run: python3 attacks-glaze-late-verdicts.py   (about six minutes on four cores, 3 GB)
The key has whole pieces and noises for all sets and groups, least-squares weights on 30 bits and rests on the scale 420, by the
program of variants/_glaze_key_check.py, and KeyCheck has its rounding, cut and lift (in floats). Parties 7 to 18 are corrupt and
hold all pieces but s*, the one of parties 0 to 6. They also get each estimate, as the proof hands them out.
Two rules are dropped: under key generation the weights do not read u_0, and each listed set is checked before the key stands.
The move: the coalition adds a vector d to its part of u_0 and moves the sum of images by the image of d, so the key stays short.
In the eight steps of the proof one party can do so, and in the five rounds of the specification the twelve can.
The first part of d is zero, and the second keeps u_0 under 2^18, the bound of specs/glaze-keygen.md. Each honest rest moves by the
weight of u_0 times d, and about half of them fail. The coordinator asks each honest party for a pool on each of its 18,564 sets
and notes the verdicts. A verdict is a threshold on a quadratic form in s*, and the coalition fits s* to all of them, from its mean
given the estimates. The play ends at this narrower error. It forms no t, signs nothing, and takes the coalition's own noises as zero.
Controls: the check before the key stands; late checks with the weight zero; and the fit on shuffled verdicts.
"""
from concurrent.futures import ThreadPoolExecutor
from scipy import optimize
from _glaze_signer import *

check, table = map(importlib.import_module, ("_glaze_key_check", "_glaze_key_rows"))
all_rests = numba.njit(nogil=True)(check.all_rests.py_func)
NUM, D, EACH, SHIFT = Numbers(13, 19), 420, 18564, 97000
ALPHA, NOISE = table.read(table.ROWS[13, 19])
threads = ThreadPoolExecutor(4)


def deal(reads_u0, keep):
    """s*, the coalition's mean for it, Gamma of each honest rest and, if asked, what the coalition knows of each at the roots."""
    key, rng = check.Key(NUM.row, reads_u0), np.random.default_rng(8)
    sets = np.array(key.sets)
    inside, sizes = np.flatnonzero(sets & ~127 == 0), np.bitwise_count(sets)
    honest = np.tile(7 - np.bitwise_count(key.masks[key.start[6]:] & 63).astype(np.int64), 7)
    rests = lambda i, values, u0: all_rests(values, key.rows[i], key.pairs, key.start, key.count, key.diff, 6, (D * key.beta.get((0, 0), 0) * u0 + 2**29).astype(np.uint64))
    star, mean, gamma = np.zeros((L + K, N)), np.zeros((L + K, N)), np.zeros((7 * EACH, 128))
    known = np.zeros((7 * EACH, L + K, 128), np.complex64) if keep else None
    for j in range(L + K):
        values, u0 = key.polynomial(rng, 1000 * RHO[j, 0])
        held, star[j] = values.copy(), values[inside[-1]]
        held[inside[:-1]] += values[inside[-1]]  # an estimate of a group of honest parties, less the pieces of the coalition
        held[inside[-1]] = 0
        weight = 1 / np.array([float(NOISE[g - 1]) for g in sizes[inside[:-1]].tolist()])
        mean[j] = (weight @ held[inside[:-1]] + (u0 - held[sizes == 7].sum(0, dtype=np.int64)) / 100) / (weight.sum() + 1 / 100 + 1 / float(ALPHA))
        u0 = u0 + np.clip(np.rint(rng.normal(0, SHIFT, N)), -250000, 250000).astype(np.int64) * (j >= L)
        assert abs(u0).max() < 2**18

        def party(i):
            mine, part = slice(i * EACH, (i + 1) * EACH), rests(i, held, u0)
            true = part + (D // honest[mine, None]) * values[inside[-1]]
            assert i or j % 5 or (true == rests(i, values, u0)).all()
            gamma[mine] += abs(roots(true / D))**2 / NUM.var0[j]
            if keep:
                known[mine, j] = roots(part / D)
        list(threads.map(party, range(7)))
    return star, mean, gamma, known, honest


def margins(gamma):
    parts = np.array_split(gamma, 64)
    return np.concatenate(list(threads.map(lambda g: np.maximum(*NUM.margins(g, NUM.design(g))), parts)))


@numba.njit(nogil=True)
def _cost(known, honest, sign, offset, guess, weight, factor, bound, soft, gammas):
    """The logistic cost of the verdicts under a smooth form of (K3), and its slope in the guess."""
    total, slope, g = 0.0, np.zeros_like(guess), np.zeros(128)
    for n in range(len(known)):
        g[:] = 0
        for j in range(11):
            for r in range(128):
                x = known[n, j, r] + guess[j, r] / honest[n]
                g[r] += (x.real * x.real + x.imag * x.imag) * weight[j]
        k = factor * np.sqrt(g) + 13.5
        mean, spread = (k * k).mean(), (k * k).std()
        margin = (49 * mean + 44.76 * spread) / bound
        if len(gammas):
            gammas[n, :128], gammas[n, 128] = g, margin
            continue
        u = sign[n] * (1 - margin - offset[n]) / soft
        total += max(-u, 0.0) + np.log1p(np.exp(-abs(u)))
        if u < 30:
            w = sign[n] / soft / (1 + np.exp(u)) * (49 + 44.76 * (k * k - mean) / spread) / 128 / bound * k * factor / np.sqrt(g) * 2 / honest[n]
            for j in range(11):
                for r in range(128):
                    slope[j, r] += w[r] * weight[j] * (known[n, j, r] + guess[j, r] / honest[n])
    return total, slope


def fit(known, honest, passed, mean):
    sign, offset, wide = np.where(passed, 1.0, -1.0), np.zeros(len(known)), RHO
    cuts = np.linspace(0, len(known), 33).astype(int)
    numbers = (1 / NUM.var0[:, 0], NUM.S / (1 - NUM.omega2)**0.5, float(NUM.b**2))

    def over(guess, soft, gammas):
        return list(threads.map(lambda a, b: _cost(known[a:b], honest[a:b], sign[a:b], offset[a:b], guess, *numbers, soft, gammas[a:b]), cuts, cuts[1:]))

    def cost(z, soft):
        parts = over(roots(mean + wide * z.reshape(mean.shape)), soft, np.zeros((0, 0)))
        return z @ z / 2 + sum(p[0] for p in parts), z + (wide * back(sum(p[1] for p in parts)) * 128).ravel()

    z, gammas = np.zeros(mean.size), np.zeros((len(known), 129))
    for soft, steps in ((4e-3, 30), (1.5e-3, 60), (7e-4, 100), (4e-4, 100)):
        over(roots(mean + wide * z.reshape(mean.shape)), 1.0, gammas)
        offset[:] = margins(gammas[:, :128]) - gammas[:, 128]
        offset[abs(offset) < 2.5e-3] = 0  # the rounding of kappa counts as noise, and its cut as it falls at the present guess
        z = optimize.minimize(cost, z, (soft,), jac=True, method="L-BFGS-B", options=dict(maxiter=steps)).x
    return mean + wide * z.reshape(mean.shape)


errors = lambda x: f"errors {(x - star)[:L].std():.1f} and {(x - star)[L:].std():.2f} on the two parts of s*"
star, mean, gamma, known, honest = deal(True, True)
passed = margins(gamma) <= 1
print(f"entries of d have the deviation {SHIFT}; given the estimates alone: {errors(mean)}")
report("control", f"the check before the key stands: {(~passed).sum()} of {len(passed)} honest rests fail", passed.all(), ("the key stands", "the run ends with no key"))
half = np.arange(0, len(passed), 2)
for kind, text, part, seen, bars in (("event", "late checks", half, passed[half], (0.65, 0.5)), ("event", "late checks", slice(None), passed, (0.4, 0.27)),
                                     ("control", "shuffled", half, np.random.default_rng(1).permutation(passed[half]), (0.9, 0.9))):
    found = fit(known[part], honest[part], seen, mean)
    left = [(found - star)[rows].std() / (mean - star)[rows].std() for rows in (slice(L), slice(L, None))]
    report(kind, f"{text}, {len(seen)} verdicts: {errors(found)}", left[0] < bars[0] and left[1] < bars[1], (f"under {bars[0]} and {bars[1]} of the errors before", "not narrowed"))
del known
passed = margins(deal(False, False)[2]) <= 1
report("control", f"late checks with the weight zero: {(~passed).sum()} of {len(passed)} honest rests fail", (~passed).sum() > 10, ("verdicts to fit", "nothing to fit"))
