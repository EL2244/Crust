"""Numbers for proofs/lower-bounds/leak-picked.md: picked challenges and dropped responses.

Run:  python3 leak-picked.py              prints the figures and checks them
      python3 leak-picked.py --controls   changes one input of each figure; each check must then fail

Part 1 bounds the integral of Lemma 1 from above: an upper sum on a polynomial near 0, cells with a Lipschitz margin up to
radius 1,300, and the bound 1 beyond. Part 2 evaluates the counts of Theorems 2 and 3. Part 3 runs Whiteout's steering rule
(the shift of specs/whiteout.md, section 6, then cells, eight moves and a score) on uniform commitments and ideal challenges,
and reads the rate of least squares and the bias of the plain mean. Part 4 evaluates the constants of Theorems 5 and 7 and samples the chances of their
premises. Part 5 plays two estimators on toys. All arithmetic is floating point.
"""
import sys
from math import comb, cos, erfc, exp, isqrt, lgamma, log, log2, pi, sqrt

import numpy as np
from scipy.special import ive

CONTROLS = "--controls" in sys.argv
Q, TAU, G1, G2, BETA, OMEGA = 8380417, 49, 2**19, 261888, 196, 55
failed, count = [], 0


def check(name, holds):
    global count
    count += 1
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        failed.append(name)


print("1. The integral of Lemma 1, in units of 4 pi / 49")
tau1 = 40 if CONTROLS else TAU
ETA, EPS, FAR, STEP = 0.005, 0.015, 1300.0, 0.04
edges = np.linspace(0, pi / 2, 200001)
core = float(np.sum((1 - edges[:-1] ** 2 / 4 + edges[:-1] ** 4 / 64) ** tau1 * pi * np.diff(edges**2)))
lines = pi * np.arange(256) / 256
lip = max(np.mean(np.abs(np.cos(a - lines))) for a in np.linspace(0, pi / 512, 65)) + pi / 512 / 64
middle, top, r0 = 0.0, 0.0, pi / 2
while r0 < FAR:
    inner = r0 + STEP * np.arange(50)
    cells = int(np.ceil((r0 + 50 * STEP) * pi / 512 / STEP))
    angle = (np.arange(cells) + 0.5) * pi / 512 / cells
    along = np.cos(angle[:, None] - lines[None, :])
    mean = np.abs(np.cos((inner + STEP / 2)[:, None, None] * along[None])).mean(axis=2)
    upper = np.minimum(1.0, mean + lip * STEP)  # each point of a cell lies within STEP of its centre
    area = ((inner + STEP) ** 2 - inner**2) / 2 * 2 * pi / cells
    middle += float(np.sum(upper**tau1 * (area * np.exp(-(ETA * inner) ** 2 / 2))[:, None]))
    top = max(top, float(upper.max()))
    r0 += 50 * STEP
tail = 2 * pi / ETA**2 * exp(-(ETA * FAR) ** 2 / 2)
unit = 4 * pi / TAU
print(f"   near 0: {core / unit:.4f}; cells: {middle / unit:.4f} (largest mean {top:.3f}); beyond: {tail / unit:.4f}")
check("the integral is at most 4 pi / 49", core + middle + tail <= unit)

print("2. Counts (log2 of attempts at which the proved chance of failure is 1/2)")
B = 1 / (1 - exp(-EPS**2 / (2 * ETA**2)))
shift = 2 if CONTROLS else 1


def delta(k, p=1.0):
    return sqrt(TAU * p / (B * k * shift)) / 3 - EPS / 2


def least(k, p=1.0, b=B):
    t = np.linspace(0, 980 / k, 2000001)[1:]  # a lower sum, since the integrand falls
    left = np.clip(1 - b * (np.sqrt(t) + EPS) ** 2 / TAU, 0, 1) ** (k * shift)
    return float(np.sum(np.clip(left - (1 - p), 0, 1)) * 980 / k / 2000000)


def any_nonces(polys, sigma, k):
    return log2(2048 * polys * sigma**2 / (0.99 * delta(k)) ** 2 / (1 - 2.0**-30))


def gaussian(polys, var, k, p=1.0):
    return log2(8 * var * log(1024 * polys / (1 - 2.0**-30)) / (0.99 * least(k, p)))


table = {}
for k in (2, 16, 256, 4096):
    table[k] = [any_nonces(6, 24500, k), any_nonces(5, G1, k), gaussian(6, 24500**2, k), gaussian(6, 24500**2 / 17, k),
                gaussian(5, 124000**2, k)]
    print(f"   k = {k}: delta {delta(k):.4f}, v {least(k):.4f}; " + ", ".join(f"2^{x:.2f}" for x in table[k]))
printed = {2: [41.4, 50.0, 31.3, 27.3, 36.0], 16: [44.4, 53.0, 33.9, 29.8, 38.5], 256: [48.5, 57.1, 37.8, 33.8, 42.5],
           4096: [53.1, 61.6, 42.1, 38.0, 46.8]}
check("the table, rounded up", all(0 <= printed[k][i] - table[k][i] < 0.1 for k in table for i in range(5)))
check("b = 1.0113", 0 <= 1.0113 - B * shift < 1e-4)
worst_a = min(2 ** table[k][0] * (0.01 * delta(k)) ** 2 / (2 * TAU**2) for k in table)
worst_b = min(2 ** table[k][3] * 2 * (0.01 * least(k) * k / 980) ** 2 for k in table)
check(f"the terms for G are under 2^-31: exponents {worst_a:.0f} and {worst_b:.0f} or more",
      128 * exp(-min(worst_a, worst_b) / shift**2) < 2.0**-31)
columns = [lambda k: any_nonces(6, 24500, k), lambda k: any_nonces(5, G1, k), lambda k: gaussian(6, 24500**2, k),
           lambda k: gaussian(6, 24500**2 / 17, k), lambda k: gaussian(5, 124000**2, k)]
at_44 = [(12, 13), None, (12650, 12750), (86500, 87000), (715, 725)]
at_60 = [(53000, 53500), (1630, 1640), (1005000, 1015000), (1470000, 1475000), (547500, 548500)]
at_64 = [(81000, 81500), (13450, 13550), (1455000, 1465000), None, (935000, 945000)]
ends = [f(pair[0]) < level < f(pair[1]) for level, pairs in ((44, at_44), (60, at_60), (64, at_64)) for f, pair in zip(columns, pairs) if pair]
ends += [2.0**60 * (0.01 * delta(k)) ** 2 / (2 * TAU**2) > 30 for _, k in at_60[:2]]  # the terms for G stay under 2^-31 there
ends += [2.0**61 * (0.01 * least(k) * k / 980) ** 2 > 30 for _, k in at_60[2:]]
ends += [columns[1](1) > 44, delta(95000) > 0 > delta(96000), 2 * log2(Q / 2 / G1) < 6, 2 * (1 - 1 / 1.01) ** 2 / TAU**2 > 1 / 1.3e7]
check("the ranges of k in the limits, six bits for nonces that do not wrap, and the constant with no pick", all(ends))
refuse = 128 * 12 * exp(-(391 / shift) * cos(pi / 12) ** 2 / TAU)
check(f"a challenge is refused with chance at most {refuse:.2f} <= 0.9, all 256 with 2^{256 * log2(min(refuse, 1)):.0f}",
      refuse <= 0.9)
check("Whiteout: 2^37.8 and 2^33.8 with the refusals counted",
      gaussian(6, 24500**2, 256, 1 - 2.0**-38) <= 37.8 and gaussian(6, 24500**2 / 17, 256, 1 - 2.0**-38) <= 33.8)
used, runs_out = np.eye(1, 249)[0], 0.0  # bytes that SampleInBall has read after its 8 bytes of signs
for i in range(256 - TAU, 256):
    miss = (255 - i) / 256
    runs_out += float(np.sum(used * miss ** (248 - np.arange(249))))
    used = np.array([0.0] + [(1 - miss) * float(np.sum(used[:b] * miss ** (b - 1 - np.arange(b)))) for b in range(1, 249)])
meet = 18 + log2(comb(1536, 8)) - 1528 * log2(15)
events = 2.0 ** (2 * 45.8 - 383) + 2.0**45.8 * runs_out


def whole(var, lq):
    """The chance of failure in Corollary 4: Theorem 3 at up to 157 pieces, the small events, then the step from the sampler."""
    q, v = 2.0**lq, least(256, 1 - 2.0**-38, 1.0113)
    x = 3072 * exp(314 * q * 2.0**-108.9 - 0.99 * q * v / (8 * var)) + 128 * exp(-2 * q * (256 * v / 98000) ** 2) + 2.0**-218
    return (exp(157 * q * 2.0**-80.9) * x) ** (1 - 2.0**-14) + 2.0**-400


ends = whole(24500**2, 37.8), whole(24500**2 / 17, 33.8)
print(f"   Corollary 4: a candidate 2^{meet:.0f}, out of bytes 2^{log2(runs_out):.1f}, all events 2^{log2(events):.0f}; failure {ends[0]:.4f} and {ends[1]:.4f}")
steps = [(2 * G2 + 513 + 2**12 + 1) / Q < 1 / 15, meet < -5000, runs_out < 2.0**-425, events < 2.0**-250, 49 * 64 / 157 > 1 / 4,
         (2**24 * sqrt(391) + 104) ** 2 / 2**40 + 1 < 2**8 * 392, 124000**2 / 2 <= 496 * 4**12, 24500**2 / 2 <= 496 * 4**10,
         2816 * 2**-92.43 + 2**-118.1 < 2**-80.9, 157 * 2**37.8 * 2**-80.9 < 2**-35]
check("the steps of Corollary 4, whose terms sum to under 0.491 and 0.285", all(steps) and ends[0] < 0.491 and ends[1] < 0.285)
low = []
for s1, s2, most in ((124000, 24500, 157), (117000, 22000, 132)):
    most *= 3 if CONTROLS else 1
    for kappa in range(2, most + 1):
        drop = max(b for b in range(13) if 100 * kappa * (4**b // 12) <= 2 * s2 * s2)
        low.append(((s1 * s1 - 49 * 64**2) // kappa / (32 * 1183**2), ((s2 * s2 - 49 * 64) // kappa - 4**drop // 12) / 1183**2))
check(f"all classes lie over the smoothing widths, by factors {min(x[0] for x in low):.2f} and {min(x[1] for x in low):.2f}"
      " in variance", min(min(x) for x in low) >= 1)

print("3. The rate of least squares under Whiteout's steering, wide set, 17 signers of class 17")
rng = np.random.default_rng(7)
roots = np.exp(1j * pi * np.outer(np.arange(256), 2 * np.arange(128) + 1) / 256)


def challenges(shape):
    places = np.argsort(rng.random(shape + (256,)), axis=-1)[..., :TAU]
    c = np.zeros(shape + (256,))
    np.put_along_axis(c, places, rng.choice([-1.0, 1.0], shape + (TAU,)), axis=-1)
    return c


def shifts(poly):
    """Row e is X^e times poly in Z[X]/(X^256 + 1), for e < 256."""
    wide = np.concatenate([-poly, poly])
    return np.stack([wide[256 - e:512 - e] for e in range(256)])


def phase(x):
    return ((65536 * x + Q // 2) // Q) % 65536


def place(v):
    return (((v + 8) % 65536) // 16) % 256


def turned(column, modulus=65536):
    """All 512 rotations of a column of six rows of phases or residues."""
    half = np.concatenate([shifts(row) for row in column], axis=1)
    return np.concatenate([half, -half]) % modulus


hidden = isqrt((24500**2 - 49 * 64) // 17 * 17 + 49 * 64)
reach1 = ((isqrt(hidden**2 + 49 * 2**26 // 12) * 24 // 10) * 4096 + Q // 2) // Q
byte = np.arange(256)
score1 = np.maximum(reach1 - np.abs(np.where(byte > 127, byte - 256, byte)), 0) ** 2
reach = (hidden * 24 // 10) * 2**19 // Q
first = [rng.integers(0, Q, (6, 256)) for _ in range(2)]  # the first two columns of A
rot0, rot1 = (turned(phase(column)) for column in first)
image0, image1 = (turned(column, Q) for column in first)
place0 = place(rot0).astype(np.uint8)
t0 = rng.integers(-4095, 4097, (6, 256))
times_t0 = np.concatenate([shifts(((row + Q) * 2**19 + Q // 2) // Q - 2**19) for row in t0], axis=1).astype(float)
gram, sessions, far, fewest, lean = np.zeros(128), 1000, 0, 256, []
spectrum = (np.abs(t0 @ roots) ** 2).sum(axis=0)
spectrum = (spectrum - spectrum.mean()) / spectrum.std()
for _ in range(sessions):
    w = rng.integers(0, Q, 1536)
    pw = phase(w)
    scores = np.concatenate([score1[(place(pw + rot1[b]) ^ 128).astype(np.uint8) + place0].sum(axis=1) for b in range(16)])
    s = int(np.argmin(scores))
    f = (pw + rot0[s % 512] + rot1[s // 512] + 2048) % 65536
    off = 8 * (f % 4096 - 2048)
    near = np.argsort(-np.abs(off), kind="stable")[:8]
    offs = np.tile(off, (256, 1))
    w1 = (f - 2048 * CONTROLS) % 65536 // 4096
    moved = np.tile(w1[near], (256, 1))  # the candidates at the eight places; elsewhere they are w1
    for bit in range(8):
        offs[(byte >> bit) & 1 == 1, near[bit]] += 2**15
        moved[(byte >> bit) & 1 == 1, bit] += 1 if off[near[bit]] >= 0 else -1
    fewest = min(fewest, len(np.unique(moved % 16, axis=0)))
    far = max(far, int(np.abs((2 * G2 * w1 - w - image0[s % 512] - image1[s // 512] + Q // 2) % Q - Q // 2).max()))
    c = challenges((256,))
    power = np.abs(c @ roots) ** 2
    x = (offs + np.rint(c @ times_t0).astype(np.int64) + 2**15) % 65536 - 2**15
    d = 16384 - np.abs(x)
    g = np.maximum(reach - np.abs(d), 0) // 4
    total = np.where(d >= 0, g * g, 2 * (reach // 4) ** 2 - g * g).sum(axis=1).astype(float)
    if CONTROLS:
        total = power[:, 0].copy()
    total[power.max(axis=1) > 392] = np.inf
    gram += power[np.argmin(total)] / TAU / sessions
    lean.append(float(np.mean(power[np.argmin(total)] / TAU * spectrum)))
rate = float(np.mean(1 / gram))
print(f"   49 Q kappa = {rate:.3f} over {sessions} sessions; least and largest mean weight at a root {gram.min():.2f}, {gram.max():.2f}")
check(f"each session has {fewest} distinct candidates, and its cells lie within gamma_2 + {far - G2} <= gamma_2 + 256", fewest == 256 and far <= G2 + 256)
check("49 Q kappa is 1.00, so the count is 2^29.7", round(rate, 2) == 1 and round(log2(8 * 24500**2 * log(6144) * rate / TAU), 1) == 29.7)
slope, spread = float(np.mean(lean)), float(np.std(lean)) / sqrt(sessions)
wrong = [1536 * erfc(0.5 / (abs(slope) * width) / sqrt(2)) for width in (8, 64)]
print(f"   weight at a root per deviation of the spectrum of t0: {slope:.3f} +- {spread:.3f}; bias of the plain mean {8 * abs(slope):.2f} at width 8")
check("picked challenges lean away from t0, so the plain mean rounds wrongly at any count at key widths 8 and 64",
      -0.035 < slope < -0.02 and slope < -6 * spread and wrong[0] > 2 and wrong[1] > 1000)

print("4. Dropped responses")
cell, passing = 2 * G2, ((2 * (G1 - BETA) - 1) / 2**20) ** 1280
ln_choose = lambda n, r: lgamma(n + 1) - lgamma(r + 1) - lgamma(n - r + 1)
ell = lambda r: 1.0 if r == 0 else 0.0 if r == 1 else comb(r, r // 2) / 2**r
zero = {s: sum(comb(s, r) * comb(256 - s, TAU - r) / comb(256, TAU) * ell(r) for r in range(min(s, TAU) + 1)) for s in range(1, 257)}
few = [min(1.0, comb(256, i) * 3**i / (comb(256, TAU) * 2**TAU)) for i in range(256)]


def second_point(attempts, chi):
    """log2 of the bound of Lemma 4 of proofs/low-bits.md; its terms rise with r, so s times the last bounds the inner sum."""
    row, terms = (512 * passing + 2.0**-30) / cell, []
    assert attempts * row > 300
    for s in range(1, 257):
        omega = max(256 * chi - min(256 * zero[s], sum(min(chi, t) for t in few)), 256 * (1 - zero[s]) - min(256, TAU * s) * (1 - chi))
        cut = (passing * (1 - 2 / cell) ** 255 * omega - 2.0**-30) / (cell + 1)
        terms.append(log(12 * s) + ln_choose(256, s) + ln_choose(attempts, s - 1) + (s - 1) * log(row) + (attempts - s + 1) * log(1 - cut))
    return (max(terms) + log(sum(exp(t - max(terms)) for t in terms))) / log(2)


slabs = [second_point(2**n, chi - 0.1 * CONTROLS) for n, chi in ((21.7, 0.98), (25.1, 0.30))]
print(f"   hints from w1: the test on z passes {passing:.4f}; a second point with chance 2^{slabs[0]:.0f} and 2^{slabs[1]:.0f}")
check("under 2^-64 after 2^21.7 attempts at chi = 0.98, and after 2^25.1 at chi = 0.30", max(slabs) < -64)
wide, gap, top_p = 523383, 392 * (2 if CONTROLS else 1), 16 * TAU * 4100 / Q
curve = (-log(1 - top_p) - top_p) / top_p**2
mean = 48.22 * 0.6814 / 0.6811 + 1536 * gap / wide + 0.6814 * (2 * gap * (48.22 + 1536 * 196 / wide) / wide + 1536 * gap**2 / wide**2)
check(f"the mean of Lemma 12 rises to {mean:.2f} < 49.5, so chi >= {1 - 0.014042 * 49.5:.3f}",
      curve <= 0.6814 and 16 * wide < Q and mean < 49.5 and 1 - 0.014042 * 49.5 >= 0.30)
check("q / 2n < 4", Q / (2 * (2 * (G1 - BETA) - 1)) < (3.9 if CONTROLS else 4))
product = (252 * log(4) + lgamma(5) - lgamma(257 - 30 * CONTROLS)) / log(2)
pair, single = 8 - 3 * log2(Q), 9 - 4 * log2(Q)
check(f"the product is 2^{product:.0f}; pairs 2^{pair:.2f}, single 2^{single:.2f}",
      product + log2(Q) < -1100 and pair < -60.9 and single < -82.9)
size = 4096 + 900 * CONTROLS
most = 16 * TAU * size / Q
point = max(exp(-(53 * log(53 / 35) - 18)), float(ive(0, 35 * (1 - most))))
extra = point * (most + (16 / Q) ** 2 * 2 * TAU * 256 * size**2)
check(f"pi <= {most:.4f} <= 0.384, point mass {point:.4f} <= 0.0865, second term {extra:.4f}, sum {extra + (1 + 1 / G2) / 3:.4f} <= 1/2",
      most <= 0.384 and point <= 0.0865 and extra <= 0.0865 * 1.92 and 0.0865 * 1.92 + (1 + 1 / G2) / 3 <= 0.5)
lam = TAU * (1 - sqrt(2 * 0.07 * (2 if CONTROLS else 1)))
var, sup, attempts = 2 * G2**2 * TAU / lam**2, 32 * TAU * G2 / lam, 2**39.2
bias = 1536 * (2**-60.9 * var + 2**-82.9 * sup**2) / 0.01**2
second = 1536 * (2**-60.9 * sup**2 * var + 2**-82.9 * sup**4) / (0.01 * var) ** 2
matrix = 6 * (512 / attempts + 2**-60.9 * 512 + 2**-82.9 * 4 * 256**2) / 0.002**2
tails = 2 * 1536 * exp(-attempts * 0.46**2 / (2 * 1.01 * var + 2 * (sup + 1) * 0.46 / 3))
slip = 0.002 * TAU / (lam - 0.002 * TAU) * 16 * 0.47
print(f"   the standard's hints: lambda {lam / TAU:.3f} tau; terms {bias:.3f}, {second:.1e}, {matrix:.4f}, {tails:.3f}; slip {slip:.3f}")
check("failure under 1/2 after 2^39.2 attempts that pass the test on z, 2^39.9 in all",
      bias + second + matrix + tails < 0.49 and 0.47 + slip < 0.5 and 39.2 - log2(passing) < 39.9)
seen = [[], []]
for _ in range(20):
    s2, t0 = rng.integers(-4, 5, (6, 256)), rng.integers(-4095, 4097, (6, 256))
    c = challenges((2000,))
    mult = [np.concatenate([shifts(row) for row in v], axis=1).astype(float) for v in (t0 - s2, t0, s2)]
    limit = OMEGA - 10 * CONTROLS
    hints = [(rng.random((2000, 1536)) < 16 * np.abs(c @ m) / Q).sum(axis=1) for m in mult]
    seen[0].append(np.mean(hints[0] >= limit))
    seen[1].append(np.mean(hints[1] >= limit) + np.mean(hints[2] > 0))
print(f"   sampled on 20 keys: 1 - chi {np.mean(seen[0]):.3f} (largest {max(seen[0]):.3f}), eps {np.mean(seen[1]):.3f} (largest {max(seen[1]):.3f})")
check("1 - chi lies under 0.02 and eps under 0.07 on all 20 keys", max(seen[0]) < 0.02 and max(seen[1]) < 0.07)

print("5. Toys")
key, k, runs = rng.integers(-4, 5, 256).astype(float), 8, 6000
plain, top_sum, low_sum = np.zeros(128, complex), np.zeros(128, complex), np.zeros(128, complex)
for _ in range(runs):  # the rule reads the nonces and keeps the challenge with the largest first coefficient of c* y
    y = rng.normal(0, 8, (k, 256))
    c = challenges((k,))
    looks = (c * y).sum(axis=1)
    i = int(np.argmax(looks))
    rest = np.delete(looks, i).max()
    while True:
        again = challenges((16,))
        fit = np.flatnonzero(again @ y[i] > rest) if not CONTROLS else np.arange(1)
        if len(fit):
            break
    ci, other = c[i] @ roots, again[fit[0]] @ roots
    x = y[i] @ roots + ci * (key @ roots)
    psi = (ci - other) / np.abs(ci - other)
    plain, top_sum, low_sum = plain + np.conj(ci) * x / TAU / runs, top_sum + np.conj(psi) * x, low_sum + np.conj(psi) * ci
back = lambda v: 2 * np.real(np.conj(roots) @ v) / 256
wrong = [int(np.sum(np.rint(back(v)) != key)) for v in (plain, top_sum / low_sum)]
print(f"   a rule on 8 nonces: the plain mean errs at {wrong[0]} places, the estimate of Theorem 2 at {wrong[1]}")
check("the plain mean errs and the estimate of Theorem 2 does not", wrong[0] > 0 and wrong[1] == 0)
small, large = rng.normal(0, 3000, 100), rng.normal(0, 90000, 100)  # stand for c s2 and c t0 on 100 places
slopes = []
for limit in (22, 12):
    top_sum, used = np.zeros(100), np.zeros(100)
    for _ in range(100):
        u = rng.uniform(-G2, G2, (20000, 100)) - small
        hint = np.abs(u + large) > G2
        total = hint.sum(axis=1, keepdims=True)
        use = (np.abs(u) <= G2).all(axis=1, keepdims=True) & ((total <= limit) if CONTROLS else (total - hint <= limit - 1))
        top_sum, used = top_sum - 2 * (u * use).sum(axis=0), used + use.sum(axis=0)
    slopes.append(float(np.sqrt(np.mean((top_sum / used - small) ** 2))))
print(f"   the mean on the places that Theorem 7 uses misses c s2 (size 3,000) by {slopes[0]:.0f} and {slopes[1]:.0f} at two limits")
check("both misses are under 700", max(slopes) < 700)

print(f"\n{count - len(failed)} of {count} checks hold")
sys.exit(0 if len(failed) == (count if CONTROLS else 0) else 1)
