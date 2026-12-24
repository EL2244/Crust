"""Pingo: the stores of f + 1 signers open the latents of recorded pools, and least squares on them give rests and the key.

Run: python3 attacks-pingo-stores.py   (about three minutes on four cores)
Models limit 1 of proofs/pingo.md on rows with T' > f + 1. On the other rows f + 1 stores hold the key. So the coverings are the
rows on stock values that count here. Keys, latents, nonces, scores, coins and the window have their true sizes, in floating
point and at the roots of X^256 + 1. Ideal parts: what f + 1 stores open (kappa, directions and radii) is handed over, as
experiments/attacks-pingo plays it on the crate, scores are not rounded, and the rounding of cells is a normal draw. The
attacker sees the second part of the sum of the unread nonces plus c times the key. It picks signer sets that hold the read
signers, their turns and the count for each. The rule for the error on a rest after n releases is the deviation of this sum
times kappa, over 16 times the root of n. Counts are for least squares and rounding, so they bound from above what an attack
needs. Controls: the latents of other releases, and the stores alone. They show only that these steps fail.
1. Releases for a tenth of a unit on the second part of a rest, by the rule, and up to 13 parties what the rests of all sets
leave of a ramp key.
2. The rule against runs at 5 of 7.   3. The key at 9 of 13 with seven active.   4. The key on the covering at 7 of 10.
"""
from itertools import combinations
from multiprocessing import Pool

from _mldsa65 import report
from _pingo_releases import *

LEVEL = {("ramp", 7, 5): 0.90, ("ramp", 13, 7): 1.54, ("cover", 10, 7): 2.12}
POOL, TURN = challenges(np.random.default_rng(1), 10000)


def releases(job):
    """The sums of least squares on count releases of one active set, for the true latents and for those of other releases."""
    row, x, kappa, phi, s2, count, seed = job
    rng, (v, _, _), B, h = np.random.default_rng(seed), KEYS["widths"](row), row[7] / 10**4, len(x)
    level = LEVEL[row[0], row[2], row[4]]
    first = np.sqrt((abs(x[:, :L])**2).sum(1) / v[0]).astype(np.float32)
    x2, kappa, phi, s2 = x[:, L:].astype(np.complex64), kappa.astype(np.float32), phi.astype(np.float32), s2.astype(np.complex64)
    gram, cross = np.zeros((128, h, h), dtype=complex), np.zeros((2, 128, h, K), dtype=complex)
    for start in range(0, count, 500):
        m, t = min(500, count - start), np.zeros((0, row[4]))
        while len(t) < m:  # the products of padded kappa c with the latents, for attempts that pass
            more = rng.normal(0, B, (8 * m, row[4]))
            total = rng.exponential(size=8 * m) - more.sum(1) - row[4] * B * B / 2
            t = np.concatenate([t, more[(level <= total) & (total < level + 6)]])
        c = POOL[rng.integers(len(POOL), size=m)] * TURN[rng.integers(N, size=m)]
        kc = kappa * c[:, None]
        pad, g, last = np.sqrt(B * B - inner(kc, kc)), white(rng, m, h), rng.normal(size=(m, h))
        g -= kc * ((inner(kc, g) + pad * last - t[:m, :h]) / B**2)[..., None].astype(np.float32)
        n0 = white(rng, m, h, K) * np.float32(v[1]**0.5)
        pull = g / kappa - phi * ((x2.conj() * n0).sum(2) / np.float32(v[1]) + first * white(rng, m, h))
        z = (n0 + x2 * pull[:, :, None]).sum(1) + c[:, None] * s2 + white(rng, m, K) * np.float32((CELL * h)**0.5)
        g, z = g.transpose(2, 1, 0).conj(), z.transpose(2, 0, 1)
        gram += g @ g.conj().transpose(0, 2, 1)
        cross[0] += g @ z
        cross[1] += np.roll(g, 1, 2) @ z
    return gram, cross


class Reader:
    """Least squares on the latents of the unread signers, for each of some active sets."""

    def __init__(self, row, shapes, s2):
        self.row, self.shapes, self.s2, self.runs = row, shapes, roots(s2), 0
        self.sums, self.count = [[0, 0] for _ in shapes], np.zeros(len(shapes), dtype=int)

    def run(self, counts):
        self.runs += 1
        jobs = [(a, part) for a, n in enumerate(counts) for part in [2000] * (n // 2000) + [n % 2000] if part]
        with Pool(4) as pool:
            done = pool.map(releases, [(self.row, *self.shapes[a], self.s2, n, [self.runs, j]) for j, (a, n) in enumerate(jobs)])
        for (a, n), (gram, cross) in zip(jobs, done):
            self.sums[a], self.count[a] = [self.sums[a][0] + gram, self.sums[a][1] + cross], self.count[a] + n

    def rests(self, a, control=0):
        gram, cross = self.sums[a]
        return back(np.linalg.solve(gram, cross[control]).transpose(1, 2, 0) * self.shapes[a][1][:, None])


def rule(row, kappa, unread, n):
    return np.sqrt((KEYS["widths"](row)[0][1] + CELL) * unread / n) * kappa / 16


class Ramp:
    """The weights of rests on pieces and noises, for the active sets of all signer sets that hold the first f + 1 parties."""

    def __init__(self, row):
        _, T, n, f, a = row[:5]
        s, piece, noise, beta = KEYS["RAMP"][n, a]
        self.holders, self.groups = [set(u) for u in combinations(range(n), n - a + 1)], [set(g) for g in combinations(range(n), s)]
        self.variance = np.array([KEYS["steps"](piece)] * len(self.holders) + [KEYS["steps"](noise)] * len(self.groups), dtype=float)
        read = set(range(f + 1))
        signers = [sorted(read | set(more)) for more in combinations(range(f + 1, n), T - f - 1)]
        self.sets = sorted({tuple(sorted(S[(j + t) % T] for t in range(a))) for S in signers for j in range(T)})
        inside = np.array([[g <= u for u in self.holders] for g in self.groups], dtype=float)
        self.weights = []
        for A in map(set, self.sets):
            share = np.array([[(i in u) / len(u & A) for u in self.holders] for i in sorted(A - read)])
            part = np.array([[beta[len(g & A) - 1] / 2**20 * (i in g) for g in self.groups] for i in sorted(A - read)])
            self.weights.append(np.hstack([share - part @ inside, -part]))
        self.hidden = np.array([not u & read for u in self.holders + self.groups])
        self.goal = np.array([1.0] * len(self.holders) + [0.0] * len(self.groups))[self.hidden]

    def split(self, row, kappa):
        """The shares of the releases by set that leave the least error on the hidden sum, and this error at one release."""
        M = np.vstack(self.weights)[:, self.hidden].T
        at = np.repeat(np.arange(len(self.sets)), [len(w) for w in self.weights])
        cost, t = rule(row, kappa, np.bincount(at)[at], 1), np.ones(len(self.sets))
        if np.linalg.norm(M @ np.linalg.lstsq(M, self.goal, rcond=1e-12)[0] - self.goal) > 1e-6:
            return None, np.inf
        for _ in range(60):
            scale = np.sqrt(t[at]) / cost
            w = scale * np.linalg.lstsq(M * scale, self.goal, rcond=1e-12)[0]
            t = np.sqrt(np.bincount(at, (w * cost)**2)) + 1e-5
        return t / t.sum(), t.sum()

    def draw(self, rng, row, used):
        while True:
            draws = np.rint(rng.standard_normal((len(self.variance), 11, N)) * np.sqrt(self.variance[:, [0] * L + [1] * K, None])) / 1024
            shapes = [shape(row, np.tensordot(self.weights[a], draws, 1)) for a in used]
            if all(s[3] for s in shapes):
                return draws, [s[:3] for s in shapes]


def mean_kappa(row):
    v, spare, _ = KEYS["widths"](row)
    if row[0] == "ramp":
        one, two = [float(x) / 2**20 for x in KEYS["rest_variance"](row[2], row[4])]
    else:
        holds = lambda i: (KEYS["covering"](row[2], row[4]) >> i & 1) == 0
        one = two = (holds(0) / sum(holds(i) for i in range(row[4]))**2).sum(1).mean() * 20 / 3
    return np.sqrt(256 * (L * one / v[0] + K * two / v[1]) / (1 - spare))


if __name__ == "__main__":
    print("1. row | most unread nonces in a sum | releases for a tenth of a unit on a rest")
    rows = [row for row in KEYS["ROWS"] if row[4] > row[3] + 1]
    for row in rows:
        unread = min(row[4], row[1] - row[3] - 1)
        print(f"   {KEYS['name'](row)} | {unread} | {round((rule(row, mean_kappa(row), unread, 1) / 0.1)**2, -2):.0f}")
    for row in rows[:4]:
        error = Ramp(row).split(row, mean_kappa(row))[1]
        print(f"   {KEYS['name'](row)}: the rests " + ("do not fix the hidden sum" if error == np.inf else f"fix the hidden sum within {error:.0f} over the root of n"))

    print("2. ramp 5 of 7, five active, three stores: error on the second part of two rests; by the rule; control")
    rng, row = np.random.default_rng(2), row_of("ramp", 7, 5)
    ramp = Ramp(row)
    draws, shapes = ramp.draw(rng, row, [0])
    truth, reader = np.tensordot(ramp.weights[0], draws, 1)[:, L:], Reader(row, shapes, draws[:len(ramp.holders), L:].sum(0))
    print(f"   the stores alone leave {np.tensordot(ramp.weights[0][:, ramp.hidden], draws[ramp.hidden, L:], 1).std():.2f} of {truth.std():.2f}")
    for n in (500, 1500, 6000):
        reader.run([n])
        got, by = (reader.rests(0) - truth).std(), rule(row, np.sqrt((shapes[0][1]**2).mean()), 2, reader.count[0])
        print(f"   {reader.count[0]} releases | {got:.3f}; {by:.3f}; correlation {np.corrcoef(reader.rests(0, 1).ravel(), truth.ravel())[0, 1]:.2f}")
        assert abs(got / by - 1) < 0.1

    print("3. ramp 9 of 13, seven active, five stores")
    rng, row = np.random.default_rng(3), row_of("ramp", 13, 7)
    ramp = Ramp(row)
    share = ramp.split(row, mean_kappa(row))[0]
    used = np.flatnonzero(share > 1e-4)
    draws, shapes = ramp.draw(rng, row, used)
    pieces, seen = draws[:len(ramp.holders)], draws * ~ramp.hidden[:, None, None]
    public = Public(rng, pieces.sum(0))
    reader, known = Reader(row, shapes, public.key[L:]), seen[:len(pieces)].sum(0) - public.fraction

    def guess(control):
        M = np.vstack([ramp.weights[a] for a in used])[:, ramp.hidden]
        y = np.vstack([reader.rests(j, control) - np.tensordot(ramp.weights[a], seen[:, L:], 1) for j, a in enumerate(used)])
        noise = np.concatenate([rule(row, np.sqrt((s[1]**2).mean(1)), len(s[0]), n) for s, n in zip(shapes, reader.count)])
        M, y = M / noise[:, None], y / noise[:, None, None]
        w = np.linalg.solve(M.T @ M + np.diag(2**20 / ramp.variance[ramp.hidden, 1]), ramp.goal)
        return known[L:] + np.tensordot(M @ w, y, 1)

    print(f"   {len(used)} active sets, {ramp.hidden[:len(pieces)].sum()} hidden pieces and {ramp.hidden[len(pieces):].sum()} hidden noises; "
          f"the hidden sum has the deviation {(public.key - known)[L:].std():.2f}")
    for n in (50000, 50000, 100000):
        reader.run(np.rint(share[used] / share[used].sum() * n).astype(int))
        text = f"{reader.count.sum() / 1000:.0f} thousand releases, error {(guess(0) - public.key[L:]).std():.3f}"
        got = public.breaks(rng, guess(0), 1.0)
        if reader.runs < 3:
            print(f"        | {text} | {'forged' if got else 'no forgery'}", flush=True)
    report("event", text, got, ("forged", "no forgery"))
    for what, value in (("the latents of other releases", guess(1)), ("the stores alone", known[L:])):
        report("control", f"{what}, error {(value - public.key[L:]).std():.2f}", public.breaks(rng, value, 1.0), ("forged", "no forgery"))

    print("4. covering 7 of 10, seven active, four stores, the signers 0 to 6")
    rng, row = np.random.default_rng(4), row_of("cover", 10, 7)
    lack = KEYS["covering"](10, 7)  # for each coefficient and listed set, the parties that lack its value
    holds = lambda i: (lack >> i & 1) == 0
    inside, hidden = sum(holds(i) for i in range(7)), lack & 15 == 15
    while True:
        values = rng.integers(-4, 5, lack.shape)
        rest = lambda v: np.array([(v * holds(i) / inside).sum(1).reshape(11, N) for i in (4, 5, 6)])
        *shapes, good = shape(row, rest(values))
        if good:
            break
    public = Public(rng, values.sum(1).reshape(11, N).astype(float))
    known, lacking = (values * ~hidden).sum(1).reshape(11, N), hidden.any(1).reshape(11, N)
    use = np.array([(holds(i) & hidden).any(1).reshape(11, N)[L:] for i in (4, 5, 6)])
    reader, unknown = Reader(row, [shapes], public.key[L:]), np.flatnonzero(lacking[:L])
    guess = lambda control: known[L:] + (use * (reader.rests(0, control) - rest(values * ~hidden)[:, L:])).sum(0)
    print(f"   the stores lack {lacking[:L].sum()} coefficients of s1 and {lacking[L:].sum()} of s2, against 1536 equations")
    breaks = lambda value: public.breaks(rng, value, np.sqrt(use.sum(0)), known[:L], unknown)
    error = lambda value: f"error {(value - public.key[L:])[lacking[L:]].std():.2f} where s2 is hidden"
    for n in (250, 250, 500, 1000):
        reader.run([n])
        text, got = f"{reader.count[0]} releases, {error(guess(0))}", breaks(guess(0))
        if reader.runs < 4:
            print(f"        | {text} | {'forged' if got else 'no forgery'}", flush=True)
    report("event", text, got, ("forged", "no forgery"))
    for what, value in (("the latents of other releases", guess(1)), ("the stores alone", known[L:] + 0.0)):
        report("control", f"{what}, {error(value)}", breaks(value), ("forged", "no forgery"))
