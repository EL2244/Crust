"""Glaze at 13 of 19: values of kappa in many sets give the hidden piece beside the estimates (proofs/glaze.md, Table 1).

Run: python3 attacks-glaze-kappas.py   (about a minute)
The key is dealt as in specs/glaze.md, section 5: whole pieces and noises of all sets and groups of party 0, u_0, the least-squares
weights on 30 bits, rests on the scale 420, and KeyCheck with its rounding, cut and lift (in floats). The sum of the other pieces is
one rounded normal vector, and only 300 rests of party 0 are formed and checked.
Parties 7 to 18 are corrupt and hold all pieces but s*, the one of parties 0 to 6. They also get each estimate, as the proof hands
them out, so a rest of party 0 is a known vector plus s* / h for the count h of honest signers in the set.
The dropped rule: kappa stays secret. The coalition reads it for random sets of party 0. At each root kappa^2 follows Gamma, a
quadratic form in s*, so Gauss-Newton steps from the mean given the estimates fit the 22 real values of s* there, beside the lift of
each set. The surest coefficients of the second part and t give the first part.
Controls: no value of kappa, and values that are shuffled among the sets. A further line has too few values.
"""
from itertools import combinations
from _glaze_signer import *

check, table = map(importlib.import_module, ("_glaze_key_check", "_glaze_key_rows"))
NUM, rng = Numbers(13, 19), np.random.default_rng(6)
ALPHA, NOISE = table.read(table.ROWS[13, 19])
BETA, D, MOST = check.weights(NUM.row, True), 420, 300
mask = lambda c: 1 + sum(2 << x for x in c)
PIECES, GROUPS = (np.array([mask(c) for size in sizes for c in combinations(range(18), size)]) for sizes in ([6], range(6)))
count = lambda x: np.bitwise_count(x).astype(np.int64)
SETS = np.array([mask(rng.choice(18, 12, replace=False).tolist()) for _ in range(MOST)])
HONEST, STAR = count(SETS & 127), int(np.flatnonzero(PIECES == 127)[0])
ON_PIECE = D // count(SETS[:, None] & PIECES)
ON_GROUP = np.array([[BETA.get((g, a), 0) for a in range(6)] for g in range(7)], float)[count(GROUPS), count(SETS[:, None] & GROUPS) - 1]
PLACE = {g: k for k, g in enumerate(GROUPS.tolist())}
UNDER = np.array([[PLACE[mask(c)] for size in range(6) for c in combinations([x for x in range(18) if u >> x + 1 & 1], size)] for u in PIECES.tolist()])


@numba.njit
def estimates(noise, pieces):
    for u in range(len(pieces)):
        for g in UNDER[u]:
            noise[g] += pieces[u]
    return noise


def polynomial(j):
    """One polynomial of s*, of the rests, of what the coalition knows of them, of its mean for s*, and of key and known part."""
    rng, rho2 = np.random.default_rng([7, j]), RHO[j, 0]**2
    pieces = check.gaussian(rng, float(ALPHA) * rho2, len(PIECES)).astype(float)
    e = estimates(np.vstack([check.gaussian(rng, float(v) * rho2, check.comb(18, g)) for g, v in enumerate(NOISE)]).astype(float), pieces)
    others = np.rint(rng.normal(0, (check.comb(18, 7) * float(ALPHA) * rho2)**0.5, N))
    s = pieces.sum(0) + others
    u0 = s + check.gaussian(rng, 100 * rho2, 1)[0]
    predicted = np.floor(D * (ON_GROUP @ e + BETA[0, 0] * u0) / 2**30 + 0.5)
    star, held = pieces[STAR].copy(), pieces.copy()
    held[STAR] = 0
    rest, known = ((ON_PIECE @ x - predicted) / D for x in (pieces, held))
    inside = np.flatnonzero(GROUPS & ~127 == 0)
    bare, weight = (e - estimates(0 * e, held))[inside], 1 / np.array([float(NOISE[g - 1]) for g in count(GROUPS[inside])])
    for g, v in enumerate(NOISE, start=1):  # the groups among parties 1 to 6, less the pieces that the coalition holds
        bare = np.vstack([bare, star + check.gaussian(rng, float(v) * rho2, check.comb(6, g))])
        weight = np.append(weight, [1 / float(v)] * check.comb(6, g))
    mean = (weight @ bare + (u0 - held.sum(0) - others) / 100) / (weight.sum() + 1 / 100 + 1 / float(ALPHA))
    return star, rest, known, mean, s - u0, held.sum(0) + others - u0


with Pool(4) as pool:
    star, rest, known, mean, key, own = (np.stack(x, -2) for x in zip(*pool.map(polynomial, range(L + K), 1)))
kappa, passes = NUM.check(rest)
assert passes.all() and np.allclose(rest, known + star / HONEST[:, None, None])
public = ml.Key(rng, key[:L].astype(np.int64), key[L:].astype(np.int64))
own = own.astype(np.int64)
image = (public.t - times(public.A, own[None, :L])[0] - own[L:]) % Q


def fit(seen, n):
    at, guess, wide, h = roots(known[:n]), roots(mean), np.sqrt(NUM.var0), HONEST[:n, None, None]
    for _ in range(12 if n else 0):
        x = (at + guess / h) / wide
        size = np.linalg.norm(x, axis=1)
        factor = NUM.S / (1 - NUM.omega2)**0.5
        gap = roots(seen[:n]).real - factor * size
        lift = np.median(gap, 1)
        slope = factor * x / size[:, None] / h / wide
        rows = np.concatenate([slope.real, slope.imag], 1).transpose(2, 0, 1)
        prior = np.diag(np.tile(4.6**2 / 128 / RHO[:, 0]**2, 2))  # the rounding of kappa against the width left by the estimates
        off = np.concatenate([(guess - roots(mean)).real, (guess - roots(mean)).imag]).T
        step = np.linalg.solve(rows.transpose(0, 2, 1) @ rows + prior, (np.einsum("rsj,sr->rj", rows, gap - lift[:, None]) - off @ prior)[..., None])[..., 0].T
        guess = guess + step[:L + K] + 1j * step[L + K:]
    return back(guess)


shuffled = kappa[rng.permutation(MOST)]
for kind, seen, n in (("control", kappa, 0), ("control", kappa, 20), ("event", kappa, 30), ("event", kappa, 300), ("control", shuffled, 300)):
    found = fit(seen, n)
    text = f"{n} {'shuffled ' * (seen is shuffled)}values of kappa{', too few' * (n == 20)}: errors {(found - star)[:L].std():.2f} and {(found - star)[L:].std():.2f} on the two parts of s*"
    report(kind, text, signs(public.pk, first_part(public.A, image, found[L:]) + own[:L]), ("forged", "not forged"))
