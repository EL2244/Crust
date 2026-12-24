"""What copied signers show of the key in the lists of Frazil (security/randomness-seeds.md; specs/frazil.md, section 11).

Run:  python3 randomness-frazil-lists.py   (about two minutes)

A model on values at the sizes of ML-DSA-65, which runs no party, message, key or lock. It takes two steps as given: a
resumption shows the difference of two packed points on one attempt, and two signatures on one attempt differ by
(c - c') s1, two shifts, two offsets and the noise that Commit drew afresh. The tests in
code/experiments/attacks-frazil/tests/lists.rs play both steps on the crate. Here s1 is shared at degree f in each of
T - f lanes. Part 1 solves for s1 beside f cheaters, part 2 from f + 1 hits alone, and part 3 from pairs of signatures
whose shifts are hidden. Part 4 draws noise afresh on the panels of Commit, at one holder or at all. Counts are those of
linear algebra and of least squares, with no search and no lattice reduction.
"""
import sys

import numpy as np

q, rng, good = 8380417, np.random.default_rng(1), []
inv = lambda x: pow(int(x) % q, q - 2, q)


def weight(nodes, i, at):
    w = 1
    for k, x in enumerate(nodes):
        if k != i: w = w * (at - x) * inv(nodes[i] - x) % q
    return w


def turn(c):
    """The matrix of multiplication by c modulo X^256 + 1."""
    r = np.arange(256)
    return np.concatenate([-c, c])[256 + r[:, None] - r[None, :]]


def challenge():
    while True:
        c = np.zeros(256, dtype=np.int64)
        c[rng.choice(256, 49, replace=False)] = rng.choice([-1, 1], 49)
        if ((turn(c).T @ c)[1:128] ** 2).sum() <= 1250: return c


def solve(m, b):
    m, n = np.concatenate([m, b[:, None]], axis=1) % q, m.shape[1]
    if len(m) < n: return None
    for col in range(n):
        rows = col + np.flatnonzero(m[col:, col])
        if len(rows) == 0: return None
        if rows[0] != col: m[[col, rows[0]]] = m[[rows[0], col]]
        cols = np.flatnonzero(m[col])
        m[col, cols] = m[col, cols] * inv(m[col, col]) % q
        at = np.ix_(rows[1:], cols)
        m[at] = (m[at] - m[rows[1:], col][:, None] * m[col, cols]) % q
    x = np.zeros(n, dtype=np.int64)
    for r in range(n - 1, -1, -1):
        x[r] = (m[r, n] - (m[r, r + 1:n] * x[r + 1:] % q).sum()) % q
    return x


class Key:
    def __init__(self, t, f):
        self.f, self.k = f, t - f
        self.s, self.lanes = rng.integers(-4, 5, 1280), [-(s + 1) for s in range(t - f)]
        self.more = rng.integers(0, q, (self.k, f, 1280))

    def point(self, s, j):
        x = np.zeros(1280, dtype=np.int64)
        for row in self.more[s]: x = (x + row) * (j + 1 - self.lanes[s]) % q
        return (x + self.s) % q

    def packed(self, c, vectors, j):
        """Bundle by bundle, the sum over lanes of l_s(j) times the place of c times vector s."""
        out = np.zeros(-(-1280 // self.k), dtype=np.int64)
        for s in range(self.k):
            y = (vectors[s].reshape(5, 256) @ turn(c).T % q).ravel()[s::self.k] * weight(self.lanes, s, j + 1) % q
            out[:len(y)] = (out[:len(y)] + y) % q
        return out

    def resume(self, j, count):
        first, own = challenge(), [self.point(s, j) for s in range(self.k)]
        return [(d, self.packed(d, own, j)) for d in (challenge() - first for _ in range(count))]


def beside(key, j, cheaters, gaps):
    k, part, factor = key.k, [], []
    for s in range(k):
        nodes = [key.lanes[s]] + [i + 1 for i in cheaters]
        part.append(sum(weight(nodes, a + 1, j + 1) * key.point(s, i) % q for a, i in enumerate(cheaters)) % q + np.zeros(1280, dtype=np.int64))
        factor.append(weight(nodes, 0, j + 1) * weight(key.lanes, s, j + 1) % q)
    m, b = np.zeros((len(gaps[0][1]), len(gaps), 1280), dtype=np.int64), []
    for g, (d, gap) in enumerate(gaps):
        rows = turn(d)
        for at in range(1280): m[at // k, g, at // 256 * 256:at // 256 * 256 + 256] += factor[at % k] * rows[at % 256]
        b.append((gap - key.packed(d, part, j)) % q)
    x = solve(m.reshape(-1, 1280), np.array(b).T.ravel())
    return x is not None and (x == key.s % q).all()


def sums(key, gaps):
    k, out = key.k, []
    for l in range(5):
        ts = [t for t in range(len(gaps[0][1])) if k * t >= 256 * l and k * (t + 1) <= 256 * (l + 1)]
        x = solve(np.concatenate([turn(d)[[k * t % 256 for t in ts]] for d, _ in gaps]), np.concatenate([g[ts] for _, g in gaps]))
        if x is None: return None
        out.append(x)
    return out


def joined(key, hits):
    gamma = []
    for j, _ in hits:
        a = 1
        for x in [i + 1 for i, _ in hits if i != j] + key.lanes: a = a * (j + 1 - x) % q
        gamma.append(inv(a))
    a = np.zeros(256, dtype=np.int64)
    for s in range(key.k): a[s] = sum(g * weight(key.lanes, s, j + 1) for g, (j, _) in zip(gamma, hits)) % q
    x = [solve(turn(a).T, sum(g * u[l] % q for g, (_, u) in zip(gamma, hits)) % q) for l in range(5)]
    return all(y is not None for y in x) and (np.concatenate(x) == key.s % q).all()


cells = [(3, 1), (5, 2), (7, 3), (9, 4), (13, 6), (17, 8), (25, 12)]
print("1. One copy beside f cheaters: resumptions that give s1")
for t, f in cells:
    key = Key(t, f); gaps = key.resume(t - 1, t - f + 1)
    need = next(r for r in range(t - f - 1, t - f + 2) if beside(key, t - 1, range(f), gaps[:r]))
    fewer = beside(key, t - 1, range(f - 1), gaps)
    print(f"   T = {t}, f = {f}: {need}; control, f - 1 cheaters: {fewer}"); good.append(need == t - f and not fewer)
print("2. f + 1 hits on attempts of their own and no cheater: resumptions in all")
for t, f in cells:
    key, hits, total = Key(t, f), [], 0
    for j in range(f + 1):
        gaps = key.resume(j, t - f + 2)
        r, u = next((r, u) for r in range(t - f, t - f + 3) if (u := sums(key, gaps[:r])) is not None)
        hits.append((j, u)); total += r
    a, b = joined(key, hits), joined(key, hits[1:])
    print(f"   T = {t}, f = {f}: {total}, key {a}; control, f hits: {b}"); good.append(a and not b)
print("3. Pairs of signatures on one attempt, with shift and offset hidden: pairs until least squares give s1, over 40 keys")
twist = np.exp(1j * np.pi * np.arange(256) / 256)


def pair(s, noise):
    """The differences of two challenges and of two responses, where noise is the deviation of what each run draws afresh."""
    d = challenge() - challenge()
    z = s @ turn(d).T + rng.integers(-4, 5, (5, 256)) - rng.integers(-4, 5, (5, 256)) + np.rint(rng.normal(0, 1, (5, 256)) * noise * 2 ** 0.5)
    for sign in (1, -1): z[0, rng.integers(256)] += rng.choice([-1, 1]); z[1, rng.integers(16)] += sign
    return d, z


def on_all_places(noise, keys, most):
    """For each key the pairs until least squares on all places give s1, or None."""
    need = []
    for _ in range(keys):
        s, num, den, at = rng.integers(-4, 5, (5, 256)), 0, 0, None
        for n in range(1, most + 1):
            d, z = pair(s, noise)
            c = np.fft.fft(d * twist); num = num + np.fft.fft(z * twist) * c.conj(); den = den + abs(c) ** 2
            if (np.rint((np.fft.ifft(num / den) / twist).real) == s).all(): at = n; break
        need.append(at)
    return sorted(x for x in need if x)


def on_quiet_pieces(holders, panel, one, keys, most):
    """The same on the pieces of Commit where both responses are close. Holder 0 alone draws afresh, with deviation one."""
    need, ends = [], [1280 * k // holders for k in range(holders + 1)]
    for _ in range(keys):
        s, g, h, at = rng.integers(-4, 5, (5, 256)), np.zeros((5, 256, 256)), np.zeros((5, 256)), None
        for n in range(1, most + 1):
            noise = np.zeros(1280)
            for k in range(holders):
                if -(n + k) % holders < panel: noise[ends[k]:ends[k + 1]] = one
            d, z = pair(s, noise.reshape(5, 256))
            quiet = np.zeros(1280, dtype=bool)
            for k in range(holders): quiet[ends[k]:ends[k + 1]] = abs(z.ravel()[ends[k]:ends[k + 1]]).max() < 400
            for l, rows in enumerate(quiet.reshape(5, 256)):
                m = turn(d)[rows].astype(float)
                g[l] += m.T @ m; h[l] += m.T @ z[l][rows]
            if np.linalg.matrix_rank(g).min() == 256 and (np.rint(np.linalg.solve(g, h[..., None])[..., 0]) == s).all(): at = n; break
        need.append(at)
    return sorted(x for x in need if x)


got = on_all_places(0, 40, 30)
print(f"   {len(got)} keys, after {got[0]} to {got[-1]} pairs, median {got[len(got) // 2]}"); good.append(len(got) == 40)
base = got[len(got) // 2] - 1
print("4. The same with noise drawn afresh, on row 3 and the panels of specs/frazil.md, sections 2 and 5")
whole = 2.6 * (12 * 43 * q / 2 ** 17) ** 2 + 32 * 1183 ** 2
for t, holders, f, panel in [(3, 3, 1, 2), (3, 4, 1, 2), (5, 7, 2, 3), (7, 10, 3, 5), (17, 25, 8, 12)]:
    one = (whole / (panel - f)) ** 0.5
    got, none = on_quiet_pieces(holders, panel, one, 10, 60), on_all_places(one * panel ** 0.5, 10, 60)
    print(f"   {t} of {holders}, at one holder: {len(got)} keys of 10, after {got[0]} to {got[-1]} pairs; control, at all holders: {len(none)} keys in 60 pairs")
    good.append(len(got) == 10 and not none)
rule = lambda noise: base * (1 + 2 * noise ** 2 / (40 / 3)) + 1
print(f"   at all holders, with deviation d at a place: the rule {base} (1 + 2 d^2 / (40/3)) + 1 against the median over 20 keys")
for noise in (4, 8, 16):
    got = on_all_places(noise, 20, 1000)
    print(f"   d = {noise}: {rule(noise):.0f} by the rule, {got[10]} pairs"); good.append(len(got) == 20 and 0.8 < got[10] / rule(noise) < 1.25)
print("   scaled to panels of 2 at f = 1 and of 12 at f = 8: 2^%.1f and 2^%.1f pairs" % tuple(np.log2(rule((whole * p / (p - f)) ** 0.5)) for p, f in ((2, 1), (12, 8))))
print("all checks hold:", all(good))
sys.exit(0 if all(good) else 1)
