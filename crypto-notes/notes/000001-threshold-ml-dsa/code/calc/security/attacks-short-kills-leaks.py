"""Cheap distributions for a joint nonce that leave a leak under the scalar test
(ideas/across/obstacles.md#short-arguments-near-the-main-open-problem).

Run: python3 attacks-short-kills-leaks.py
The joint part x of the nonce meets the test that is exact for a Gaussian: pass with chance exp(-<x, v> - |v|^2/2)/M for
the shift v = c s, in units of the deviation. One honest dither lies on top, since the cheaters subtract their own. Full
sizes are unaided Moulin's (ideas/test-hidden/nonce-from-signs.md, Table 1), with 1,280 and 1,536 coordinates and stock keys.
Leaks at full size are formulas. Each formula is checked by a run at a larger shift, and a run at a smaller size finds
the key, on real numbers for a ring of degree 8. The joint computation is ideal. h_k is the Hermite polynomial of degree k with variance one.

Shuffles. x is a secretly permuted and signed public list of Gaussian quantiles, or a sum of five. The sum of h_k(x_i)
  lacks a share d of its variance: 1 for one shuffle, 5^(1 - k) for five. Move: read that sum beside its change under
  the shift, or sort |z| against the list to read all sums. For k = 2, 2<z, c s1> = |z|^2 - |list|^2 up to noise, one linear equation per stock signature.
  Controls: independent Gaussian entries; draws from the list with replacement.
Signs used again. A refused x serves again under fresh signs, or under fresh signs, a flat mix over a block of four
  nonces and signs again, and further mixes keep the radius. Challenges of refused attempts show, as w is open. Move: the mean of x_j^2 - 1 is -r v_j^2 for the refused shift, with r = p/(1 - p) at a pass
  rate p. Control: a fresh x.
Laplace core. x has the density exp(-|x|/lambda), and the test reads sign(x) v/lambda. It is exact but where x and x + v
  differ in sign. Move: the excess of responses near zero is v_j^2/(2 lambda^2). Control: a Gaussian x.
Tall mix. x = S M e for hidden signs S, a flat matrix M with fewer columns than rows and entries e with chosen fourth
  and sixth cumulants. Move: read the change under the shift of the part of degree four. Control: a square matrix.
"""
from itertools import combinations, product
from math import factorial
from multiprocessing import Pool

from scipy.linalg import hadamard
from scipy.special import eval_hermitenorm, ndtri

from _joint_signer import *

SIZE, CORE, DITHER = np.array([1280, 1536]), np.array([68700., 17200.]), np.array([11432., 1810.])
h = lambda k, x: eval_hermitenorm(k, x) / factorial(k) ** 0.5
bits = lambda x: f"2^{np.log2(x):.1f}"
rng = np.random.default_rng(1)
shifts = []  # 40 keys, 40 challenges each
for _ in range(40):
    s = rng.integers(-ETA, ETA + 1, (K + L, N))
    shifts.append([times(ball(rng.integers(0, 256, 48).astype(np.uint8)), s).ravel() / np.repeat(CORE, SIZE) for _ in range(40)])
shifts = np.array(shifts)
B2 = np.array([(shifts[..., :1280] ** 2).sum(-1).mean(), (shifts[..., 1280:] ** 2).sum(-1).mean()])
print(f"squared shift in units of the deviation: {B2[0]:.2e} on s1 and {B2[1]:.2e} on s2")


# Shuffles
def mode(k, d, rho, b2, n):
    """Nats per release from the sum of degree k."""
    return d ** 2 * rho ** (4 * k - 2) * k * b2 / (2 * n * (1 - d * rho ** (2 * k)))


def quantiles(n):
    x = ndtri((np.arange(n) + 0.5) / n)
    return x / x.std()


def shuffled(rng, n, count, lists, again):
    draw = lambda: rng.choice(quantiles(n), (count, n)) if again else rng.permuted(np.tile(quantiles(n), (count, 1)), axis=1)
    return sum(draw() * rng.choice([-1, 1], (count, n)) for _ in range(lists)) / lists ** 0.5


def mode_run(n, b, k, lists, count, again=False, ratio=1 / 6):
    """The mean of (sum of degree k) times (its change under the shift), with attempts weighed by their chance to pass."""
    rng, scale, total = np.random.default_rng(2), (1 + ratio ** 2) ** 0.5, []
    for _ in range(count // 10000):
        x, v = rng.normal(size=(10000, n)) if again else shuffled(rng, n, 10000, lists, False), rng.normal(0, b / n ** 0.5, (10000, n))
        z = (x + v + rng.normal(0, ratio, x.shape)) / scale
        total.append([np.exp(-(x * v).sum(1) - (v * v).sum(1) / 2), h(k, z).sum(1) / n ** 0.5, (k / n) ** 0.5 * (h(k - 1, z) * v).sum(1)])
    weight, value, change = np.concatenate(total, 1)
    terms = weight * (value - np.average(value, weights=weight)) * change * n / (k * b * b)
    return terms.mean(), terms.std() / count ** 0.5, lists ** (1. - k) / scale ** (2 * k - 1) * (h(k - 1, quantiles(n)) ** 2).mean()


print("shuffles: the sum of degree k times its change, in units of k b^2/n, by the rule d rho^(2k - 1) times the mean of h_(k-1)^2 on the list, for rho^2 = 36/37:")
near = lambda got, error, rule: abs(got - rule) < 3 * error + 0.05 * rule
for n, b, k, lists, count in ((256, 0.3, 2, 1, 40000), (256, 0.3, 4, 1, 40000), (1024, 0.3, 4, 1, 40000), (16, 0.3, 2, 5, 1200000), (16, 0.3, 2, 2, 400000)):
    got = mode_run(n, b, k, lists, count)
    report("event", "{:,} entries, degree {}, {} list(s): {:.2f} +- {:.2f}, rule {:.2f}".format(n, k, lists, *got), near(*got), ("holds", "does not hold"))
got = mode_run(16, 0.3, 2, 1, 1200000, True)
report("control", "independent Gaussian entries: {:.2f} +- {:.2f}".format(*got[:2]), abs(got[0]) > 3 * got[1], ("a leak", "no leak"))
rho = CORE / np.hypot(CORE, DITHER)


def sorted_run(n, ratio, b, again=False, count=6000):
    """What a reader of all sums gets: it sorts |z| against the list and smooths the gaps. Nats per release in units of b^2/2n, with the error."""
    rng, listed = np.random.default_rng(3), np.sort(np.abs(quantiles(n)))
    near, far = (np.exp(-(listed[:, None] + side * listed) ** 2 / (2 * ratio ** 2)) for side in (-1, 1))
    smooth = (near - far) / (near + far).sum(1)[:, None]
    usual = np.sort(np.abs(shuffled(rng, n, 2000, 1, again) + rng.normal(0, ratio, (2000, n))), 1).mean(0)  # the reader's own draws
    x, v = shuffled(rng, n, count, 1, again), rng.normal(0, b / n ** 0.5, (count, n))
    z = x + v + rng.normal(0, ratio, x.shape)
    order, r = np.argsort(np.abs(z), 1), np.empty_like(z)
    np.put_along_axis(r, order, (np.take_along_axis(np.abs(z), order, 1) - usual) @ smooth.T, 1)
    terms = np.exp(-(x * v).sum(1) - (v * v).sum(1) / 2) * (r * np.sign(z) * v).sum(1) * n ** 1.5 / (b * b * (r * r).sum(1).mean() ** 0.5)
    return terms.mean() ** 2 / n, 2 * abs(terms.mean()) * terms.std() / (n * count ** 0.5)


print("  one signed shuffle for each part, full lengths and dithers, a reader that sorts:")
for part, name in enumerate(("s1", "s2")):
    ratio = DITHER[part] / CORE[part]
    for b in (0.25, 0.5):
        got, error = sorted_run(SIZE[part], ratio, b)
        print(f"    {name}, shift {b}: {got:.0f} +- {error:.0f} times b^2/2n, as {got * ratio ** 2:.0f} directions under the dither alone; at the true shift {got * B2[part] / (2 * SIZE[part]):.0e} nats per release")
got = sorted_run(SIZE[1], DITHER[1] / CORE[1], 0.5, True)
report("control", "draws with replacement, the same reader: {:.0f} +- {:.0f}".format(*got), got[0] > 3 * got[1], ("a leak", "no leak"))
five = [mode(k, 5. ** (1 - k), rho, B2, SIZE).sum() for k in (2, 4)]
print(f"  five signed shuffles for each part: {bits(five[0])} nats from the norm, and {bits(five[1])} from degree four once the test corrects the norm")


def norm_play(dither, count, again=False):
    rng = np.random.default_rng(3)
    joint, width = Joint(rng), CORE[0]
    listed, rows, seen = np.rint(quantiles(L * N) * width).astype(np.int64), np.empty((count, L * N)), np.empty(count)
    for i in range(count):
        m, sig = b"approved %d" % i, None
        while sig is None:
            x = ((rng.choice(listed, L * N) if again else rng.permutation(listed)) * rng.choice([-1, 1], L * N)).reshape(L, N)
            test = lambda v, z: np.log(rng.random()) < -((x * v).sum() + (v * v).sum() / 2) / width ** 2 - 9 * 750 / width
            sig = joint.sign(m, x + np.rint(rng.normal(0, dither, (L, N))).astype(np.int64), test=test)
        assert openssl_accepts(joint.pk, m, sig)
        c, z = opened(sig)
        rows[i] = 2 * times(conjugate(c), z).ravel()
        seen[i] = (z ** 2).sum() - (listed ** 2).sum() + L * N * (TAU * 20 / 3 - dither ** 2)
    estimate = np.linalg.lstsq(rows, seen, rcond=None)[0].reshape(L, N)
    return (estimate - joint.key.s1).std(), found(joint, np.rint(estimate).astype(np.int64), rng)


report("event", "one shuffle, no dither: s1 from 1,300 signatures, with no corrupt signer", norm_play(0, 1300)[1])
print("one shuffle under a dither, the norm alone, error by the rule dither sqrt(1,280 / (49 (signatures - 1,280))):")
for dither, count in ((1, 3580), (2, 9880)):
    error, key = norm_play(dither, count)
    print(f"  deviation {dither}, {count:,} signatures: error {error:.3f}, rule {np.sqrt((dither ** 2 + 1 / 12) * 1280 / (TAU * (count - 1280))):.3f}")
    report("event", f"one shuffle, dither of deviation {dither}: s1", key)
print(f"  scaled to the full dithers and an error of 0.12: {bits(1280 * DITHER[0] ** 2 / (TAU * 0.0144))} releases for s1, {bits(1536 * DITHER[1] ** 2 / (TAU * 0.0144))} for s2 with w open")
report("control", "draws with replacement, no dither, 1,300 signatures", norm_play(0, 1300, True)[1])

# Signs used again, and the Laplace core, at full size
r, square = 0.59 / 0.41, shifts ** 2
mean = np.repeat(B2 / SIZE, SIZE)
whole = r * r * np.expm1(np.log(np.cosh(square)).sum(-1)).mean()
print(f"signs used again at a pass rate of 0.59: chi-square {bits(whole)} for each reuse under fresh signs, {bits(r * r * ((square - mean) ** 2).sum(-1).mean() / 2)} of it moves with the key")
length = square.sum(-1)
four = length.reshape(40, 10, 4).sum(-1)
print(f"  after a flat mix over 11,264 places: {bits(r * r * length.mean() ** 2 / (2 * 11264))} in the radius, of which {bits(r * r * length.var() / (2 * 11264))} moves with key and challenge, and {bits(r * r * four.var() / (2 * 11264))} for four refused nonces in a block")


def mixed_run(b=0.5, p=0.1, batches=20):
    """One refused nonce of 8 places in a block of 32, under signs, a Hadamard matrix and signs. Draws are weighed by their chance to be refused."""
    rng, flat, moved, shaped = np.random.default_rng(4), [], [], []
    for _ in range(batches):
        x, v = rng.normal(size=(200000, 32)), rng.normal(0, b / 8 ** 0.5, (200000, 8))
        weight = np.maximum(1 - p * np.exp(-(x[:, :8] * v).sum(1) - (v * v).sum(1) / 2), 0) / (1 - p)
        lack = 1 - (x * rng.choice([-1, 1], x.shape) @ hadamard(32) / 32 ** 0.5 * rng.choice([-1, 1], x.shape)) ** 2
        flat.append((weight - 1) * lack.sum(1) / (p / (1 - p) * b * b))
        moved.append((weight - 1) * lack.sum(1) * ((v * v).sum(1) - b * b) / (p / (1 - p) * b ** 4 / 4))
        shaped.append((weight - 1) * (lack[:, :8] * (v * v - (v * v).mean(1)[:, None])).sum(1) / (p / (1 - p) * 7 * b ** 4 / 32))
    return [f(x) for x in (flat, moved, shaped) for f in (np.mean, lambda x: np.std(x) / np.size(x) ** 0.5)]


got = mixed_run()
report("event", "run on 32 places: the squared radius lacks {:.2f} +- {:.2f} times r b^2, follows a change of |v|^2 with {:.2f} +- {:.2f} times r, and single places keep {:.2f} +- {:.2f} of what signs alone leave".format(*got), abs(got[0] - 1) < 0.1 and abs(got[2] - 1) < 0.15 and abs(got[4]) < 0.02, ("holds", "does not hold"))
grid = np.arange(-12, 12, 0.002)
leak = np.zeros(2)
for part in range(2):  # in units of lambda
    dev = DITHER[part] / (CORE[part] / 2 ** 0.5)
    bell = np.exp(-grid ** 2 / (2 * dev * dev)) / (dev * (2 * np.pi) ** 0.5)
    law = np.convolve(np.exp(-np.abs(grid)) / 2, bell, "same") * 0.002
    a2 = 2 * square[..., :1280] if part == 0 else 2 * square[..., 1280:]
    leak += ((bell - law) ** 2 / law).sum() * 0.002 / 4 * np.array([(a2 ** 2).sum(-1).mean(), ((a2 - a2.mean()) ** 2).sum(-1).mean()])
print(f"Laplace core under the dithers: chi-square {bits(leak[0])} per release, {bits(leak[1])} of it moves with the key, or {bits(leak[1] / 2)} nats")

# Both on a ring of degree 8, with challenges of weight 3
D8, LEVEL = 8, 1.5  # the cap M is e^LEVEL
turn = lambda c: np.array([[c[(i - j) % D8] * (1 if i >= j else -1) for j in range(D8)] for i in range(D8)])
ROWS = np.array([turn(np.bincount(at, sign, D8)) for at in combinations(range(D8), 3) for sign in product([1, -1], repeat=3)])


@njit(cache=True)
def passes(x, v, wide, laplace):
    if laplace:
        a = v * 2 ** 0.5 / wide
        return np.log(np.random.random()) < -(np.sign(x) * a).sum() - np.log(np.cosh(a)).sum() - LEVEL
    return np.log(np.random.random()) < -((x * v).sum() + (v * v).sum() / 2) / wide ** 2 - LEVEL


@njit(cache=True)
def small_run(V, form, seed, count):
    """Sums over releases of what the reader weighs, for each challenge and place. Forms: 0 reuse, 1 Laplace, 2 and 3 their controls."""
    np.random.seed(seed)
    sums, counts, wide = np.zeros(V.shape), np.zeros(len(V)), 50. if form % 2 else 25.
    for _ in range(count):
        x = np.random.laplace(0, wide / 2 ** 0.5, D8) if form == 1 else np.random.normal(0, wide, D8)
        first = c = np.random.randint(len(V))
        if form % 2 == 0:
            if passes(x, V[first], wide, False):
                continue
            x = x * (2 * np.random.randint(0, 2, D8) - 1) if form == 0 else np.random.normal(0, wide, D8)
            c = np.random.randint(len(V))
        if passes(x, V[c], wide, form == 1):
            z = x + V[c] + np.random.normal(0, wide * 0.105, D8)
            sums[first] += 1 - (z / wide) ** 2 if form % 2 == 0 else np.exp(-z * z / 98)
            counts[first] += 1
    return sums, counts


SECRET = np.array([3, -1, 4, 0, -2, -4, 1, 2])


def job(args):
    return small_run(ROWS @ SECRET.astype(float), *args)


def read(form, count):
    """Regresses the weighed sums on the products of two entries of a challenge's row, and rounds the leading direction."""
    with Pool(4) as pool:
        sums, counts = map(sum, zip(*pool.map(job, [(form, 100 * form + i, count // 16) for i in range(16)])))
    pairs = list(combinations(range(D8), 2))
    a, weight = ROWS.reshape(-1, D8), np.repeat(counts, D8) ** 0.5
    design = np.column_stack([2 * a[:, i] * a[:, j] for i, j in pairs] + [a[:, i] ** 2 for i in range(D8)])
    fit = np.linalg.lstsq(design * weight[:, None], (sums / counts[:, None]).ravel() * weight, rcond=None)[0]
    W = np.zeros((D8, D8))
    for (i, j), value in zip(pairs, fit):
        W[i, j] = W[j, i] = value
    for _ in range(200):  # fill the diagonal from the leading direction
        size, way = np.linalg.eigh(W)
        np.fill_diagonal(W, size[-1] * way[:, -1] ** 2)
    tries = [np.rint(way[:, -1] / np.abs(way[:, -1]).max() * top) for top in (1, 2, 3, 4)]
    guess = max(tries, key=lambda g: abs(g @ way[:, -1]) / np.linalg.norm(g))
    slope = sum(fit[k] * SECRET[i] * SECRET[j] for k, (i, j) in enumerate(pairs)) / sum((SECRET[i] * SECRET[j]) ** 2 for i, j in pairs)
    return int(counts.sum()), slope, bool((guess == SECRET).all() or (guess == -SECRET).all())


small_run(ROWS @ SECRET.astype(float), 0, 0, 1)
p = np.exp(-LEVEL)
count, slope, key = read(0, 160_000_000)
print(f"degree 8, deviation 25: the mean of 1 - x^2 grows by {slope * 625:.2f} v^2, rule r = {p / (1 - p):.2f}")
report("event", f"signs used again, degree 8: s up to its sign from {count / 1e6:.0f} million releases", key)
report("control", "a fresh x after each refusal, as many attempts", read(2, 160_000_000)[2])
count, slope, key = read(1, 96_000_000)
report("event", f"Laplace core, degree 8, deviation 50: s up to its sign from {count / 1e6:.0f} million releases", key)
report("control", "a Gaussian core, as many attempts", read(3, 96_000_000)[2])


def kink(a, dev=0.15, count=4_000_000):
    """One coordinate in units of lambda: the chi-square along the reader's weight, from a run and from the formula."""
    rng = np.random.default_rng(5)
    bell = np.exp(-grid ** 2 / (2 * dev * dev)) / (dev * (2 * np.pi) ** 0.5)
    law = np.convolve(np.exp(-np.abs(grid)) / 2, bell, "same") * 0.002
    v = a * rng.choice([-1, 1], count)
    x = rng.laplace(0, 1, count)
    weight = np.exp(-np.sign(x) * v)
    seen = np.interp(x + v + rng.normal(0, dev, count), grid, bell / law - 1)
    return np.average(seen, weights=weight), seen.std() / count ** 0.5, a * a / 2 * ((bell - law) ** 2 / law).sum() * 0.002


for a in (0.05, 0.1):
    report("event", "one coordinate, shift {} lambda: the weight has the mean {:.4f} +- {:.4f}, rule {:.4f}".format(a, *kink(a)), near(*kink(a)), ("holds", "does not hold"))


# Tall mix
def masses(M, k4, k6):
    """The masses of degree four and six of S M e on a flat matrix."""
    n, m = M.shape
    G = M @ M.T
    upper = np.triu_indices(n, 1)
    four = ((2 * G[upper] ** 2 + k4 / m) ** 2).sum() / 4 + n * (k4 / m) ** 2 / 24
    six = 0
    for k in range(n):
        i, j = np.triu_indices(n - k - 1, 1)
        i, j = i + k + 1, j + k + 1
        six += ((8 * G[i, j] * G[k, i] * G[k, j] + 4 * k4 * (G[i, j] ** 2 + G[k, i] ** 2 + G[k, j] ** 2) / m + k6 / m ** 2) ** 2).sum() / 8
    return four, six


bent = lambda d: np.array([sum(x >> 2 * i & x >> 2 * i + 1 & 1 for i in range(d // 2)) % 2 for x in range(2 ** d)])
frame = lambda d, side: hadamard(2 ** d)[:, bent(d) == side] / (bent(d) == side).sum() ** 0.5
bases = lambda d: np.vstack([hadamard(2 ** d), hadamard(2 ** d) * (1 - 2 * bent(d))]) / 2 ** (d / 2)
M = frame(4, 1)
X = (np.array(list(product([-1, 1], repeat=6))) @ M.T) ** 2 - 1
exact = sum((X[:, i] * X[:, j] * X[:, k]).mean() ** 2 / 8 for i, j, k in combinations(range(16), 3))
print(f"tall mix: triples of degree six on 16 by 6 with signs as entries: {exact:.4f} by enumeration, {masses(M, -2, 16)[1]:.4f} by the formula")
for name, M in [("equiangular frame", frame(d, 0)) for d in (4, 6, 8)] + [("two unbiased bases", bases(d)) for d in (4, 6, 8)]:
    n, m = M.shape
    k4 = -2 * m * ((M @ M.T)[np.triu_indices(n, 1)] ** 2).mean()
    low, mid, top = (masses(M, k4, k6)[1] for k6 in (-10, 0, 10))
    best = mid - ((top - low) / 20) ** 2 / (4 * (low + top - 2 * mid) / 200)
    print(f"  {name}, {n} by {m}, best cumulants: degree four {masses(M, k4, 0)[0]:.2f}, degree six {best:.2f}" + (f"; 4(a - 1)^3/3 = {4 * (n / m - 1) ** 3 / 3:.2f} at a = {n / m:.2f} outputs for each entry" if "frame" in name else ""))


def mix_run(M, k4, b=0.3, batches=8):
    rng, (n, m), terms = np.random.default_rng(6), M.shape, []
    C = 2 * (bases(4) @ bases(4).T) ** 2 - 1 / 16  # the reader's weights, those of two unbiased bases
    np.fill_diagonal(C, 0)
    for _ in range(batches):
        e = rng.choice([0, 0, 2 ** 0.5, -2 ** 0.5], (200000, m)) if k4 else rng.normal(size=(200000, m))
        x, v = e @ M.T * rng.choice([-1, 1], (200000, n)), rng.normal(0, b / n ** 0.5, (200000, n))
        z = x + v
        change = (v * (z * ((z * z - 1) @ C) / 2 - (z ** 3 - 3 * z) / 16 / 6)).sum(1)
        terms.append(-np.exp(-(x * v).sum(1) - (v * v).sum(1) / 2) * change * n / (4 * b * b))
    return np.mean(terms), np.std(terms) / np.size(terms) ** 0.5


got = mix_run(bases(4), -1) + (masses(bases(4), -1, 0)[0],)
report("event", "two unbiased bases, 32 by 16, entries 0 and +-sqrt 2: the change of the part of degree four shows a mass of {:.3f} +- {:.3f}, formula {:.3f}".format(*got), near(*got), ("holds", "does not hold"))
got = mix_run(hadamard(32) / 32 ** 0.5, 0)
report("control", "a square matrix on Gaussian entries: {:.3f} +- {:.3f}".format(*got), abs(got[0]) > 3 * got[1], ("a leak", "no leak"))
for degree, mass in ((4, 0.5), (6, 4 / 3)):
    leak = B2.sum() * degree * mass / 2
    print(f"  degree {degree}, mass {mass:.2f}: b^2 degree mass / 2n = {bits(leak / 2816)} nats per release on 2,816 places; one nat over 2^60 attempts takes {bits(leak * 2. ** 60)} places")
