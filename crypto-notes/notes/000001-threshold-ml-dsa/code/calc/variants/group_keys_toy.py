"""Keys on small groups, as a toy, and signatures for a stock ML-DSA-87 verifier (proofs/glaze-group-keys.md, section 6).

Run: python3 group_keys_toy.py   (about five minutes)
Each party draws its copies from roots of the seeds that it holds, as rounded normals on the grid. All parties round their parts of the key, deal Shamir
shares of them and open masked images. Rests are exact integers on the scale D, and responses travel under pair masks. The test is ideal: latents are plain
normal vectors, the coin is dealt, and no proof, commitment or signature of key generation runs. Controls: the weights of another set, one response left
out, and for the shift that the proof makes, weights rounded to 2^-24 and a scale that one count of honest signers does not divide.
"""
from functools import cache
from hashlib import shake_256

from _few import rime
from _group_keys import *
from _group_keys_rows import ROWS, price, variances

_steer, _mldsa = rime("_steer"), rime("_mldsa")
Q, ZETAS, TWIST, rng = _mldsa.Q, _mldsa.ZETAS, np.exp(1j * np.pi * np.arange(256) / 256), np.random.default_rng(8)
fft, ifft = (lambda x: np.fft.fft(x * TWIST.conj())), (lambda x: (np.fft.ifft(x) * TWIST).real)
ps, rho = _mldsa.SETS[87], np.repeat([1.0, 0.663], [1792, 2048])
_steer.FILTER.update({87: 1507})
stream = lambda *parts: np.random.default_rng(list(shake_256(repr(parts).encode()).digest(32)))


def lagrange(points, at):
    out = []
    for x in points:
        num = den = 1
        for y in points:
            if y != x:
                num, den = num * (at - y) % Q, den * (x - y) % Q
        out.append(num * pow(den, -1, Q) % Q)
    return np.array(out, np.int64)


class Group:
    def __init__(self, key):
        self.key, n, t, m = key, key.n, key.t, key.m
        self.seeds, self.salt = {g: rng.bytes(32) for size in (1, key.h) for g in combinations(range(n), size)}, rng.bytes(64)
        self.root = cache(self.root)
        step = m * 2 ** GRID
        self.parts = [(self.copy(i, (i,), (i,)) + np.rint(rng.standard_normal(3840) * step * sqrt(W)).astype(np.int64) + step // 2) // step for i in range(n)]
        self.share = np.zeros((n, 1792), np.int64)
        for i in range(n):
            derived = [(i + a) % n for a in range(1, t)]
            values = np.array([self.parts[i][:1792] % Q] + [stream("share", self.salt, i, j, self.root(i, tuple(sorted((i, j))))).integers(0, Q, 1792) for j in derived])
            for j in range(n):
                self.share[j] += lagrange([0] + [x + 1 for x in derived], j + 1) @ values % Q
        self.share %= Q

    def root(self, i, g):
        assert i in g
        others, more = [x for x in range(self.key.n) if x not in g], self.key.h - len(g) if len(g) > 1 else 0
        return shake_256(repr(g).encode() + b"".join(self.seeds[tuple(sorted(g + x))] for x in combinations(others, more))).digest(64)

    def copy(self, i, z, x):
        return np.rint(stream("copy", self.salt, z, x, self.root(i, x)).standard_normal(3840) * rho * sqrt(self.key.alpha[len(z)]) * 2 ** GRID).astype(np.int64)

    def mask(self, i, s, label, size):
        return sum((1 if j > i else -1) * stream(label, self.root(i, tuple(sorted((i, j))))).integers(0, Q, size) for j in s if j != i)

    def rest(self, i, s, honest=(), shift=0, spoil=None):
        """The rest of i for the set s on the scale D. Copies inside the honest set move by the shift."""
        k, weights = self.key, self.key.weights(len(s))
        d, over = lcm(*range(1, k.m + 1)) // (7 if spoil == "scale" else 1), lcm(*k.kappa.values())
        total = np.zeros(3840, object if spoil else np.int64)
        for (z, x), w in k.rest(i, s, weights).items():
            w = Fr(round(w * 2 ** BITS), 2 ** BITS) if spoil == "weights" else w
            whole = w * 2 ** BITS * d * over * (7 if spoil == "scale" else 1)
            total += int(whole) * (self.copy(i, z, x) + (shift * 2 ** GRID if set(z) <= set(honest) else 0))
        unit = 2 ** (BITS + GRID) * over * (7 if spoil == "scale" else 1)
        return ((total + unit // 2) // unit).astype(np.int64), d


ok = True
for no, sets, each in ((12, 2, 4), (13, 4, 4), (14, 4, 5)):
    line, h, _ = ROWS[no - 1]
    row, key = line.row, KEYS[line.row.t, line.row.n, h]
    t, n, big_b, level = row.t, row.n, row.big_b, row.level / 1000
    group, seed = Group(key), rng.bytes(32)
    ahat, secret = _mldsa.expand_a(ps, seed), sum(group.parts)
    image = sum((_mldsa.mat_vec(ahat, a[:1792], ZETAS) + a[1792:] + group.mask(i, range(n), "image", 2048)) % Q for i, a in enumerate(group.parts)) % Q
    ok = ok and (image == (_mldsa.mat_vec(ahat, secret[:1792], ZETAS) + secret[1792:]) % Q).all()
    t1, t0 = _mldsa.power2round(image)
    pk, steer = _mldsa.pk_encode(seed, t1), _steer.Key(ps, ahat, t0, row.dev2, flips=6)
    sets = [tuple(sorted(rng.choice(n, t, replace=False).tolist())) for _ in range(sets)]
    rest = np.array([(lambda r, d: r / d)(*group.rest(i, s)) for s in sets for i in s])
    seen = ((rest / rho) ** 2).mean(1) / key.variance(t)
    off = np.array([(secret - rest[a * t:a * t + t].sum(0)).std() for a in range(len(sets))])
    ok = ok and abs(seen.mean() - 1) < 0.01
    print("%d of %d, h = %d: variance of %d rests over the model %.4f, from %.3f to %.3f; deviation of the key %.1f, and of the key less the rests %.1f"
          % (t, n, h, len(rest), seen.mean(), seen.min(), seen.max(), secret.std(), off.max()))
    var = np.repeat([float(v) for v in variances(line)[0]], [7, 8])[:, None]
    x = fft(rest.reshape(-1, 15, 256))
    gamma = (abs(x) ** 2 / var).sum(1)
    kappa = np.sqrt(gamma / (1 - float(row.omega2)))
    need = (60 * (kappa ** 2).mean(1) + 54.9 * (kappa ** 2).std(1)) / big_b ** 2
    ok = ok and need.max() < 1 and (need > 0.75).any()
    print("  the key check reads %.2f of its bound in the mean and %.2f at most; control, at 0.87 B it refuses %d" % (need.mean(), need.max(), (need > 0.75).sum()))
    phi = (1 - np.sqrt(1 - gamma / kappa ** 2)) / gamma
    count = dict(attempts=0, passed=0, signed=0, verified=0, forged=0, other=0, short=0)
    for a, s in enumerate(sets):
        mine, goal = slice(a * t, a * t + t), count["signed"] + each
        scaled = lambda by: lagrange([i + 1 for i in by], 0)[:, None] * group.share[list(s)] % Q
        while count["signed"] < goal:
            count["attempts"] += 1
            g, n0 = rng.standard_normal((t, 257)), rng.standard_normal((t, 15, 256)) * np.sqrt(var)
            pull = fft(g[:, :256]) / kappa[mine] - phi[mine] * (x[mine].conj() * fft(n0) / var).sum(1)
            y, msg = np.rint(n0 + ifft(x[mine] * pull[:, None]) + 16 * rng.standard_normal(n0.shape)).astype(np.int64).reshape(t, -1), rng.bytes(16)
            cells = sum((_mldsa.mat_vec(ahat, u[:1792], ZETAS) + u[1792:]) % Q // 4092 for u in y)
            offset, w1, ctilde, c = _steer.steer(steer, _mldsa.message_hash(pk, b"", msg), (cells * 4092 + t * 2046) % Q)
            kc = ifft(kappa[mine] * fft(c))
            score = -((kc * g[:, :256]).sum(1) + np.sqrt(big_b ** 2 - (kc ** 2).sum(1)) * g[:, 256]) - big_b ** 2 / 2
            if level <= score.sum() + rng.exponential() < level + 3.5:
                count["passed"] += 1
                answer = lambda by: [(u[:1792] + _mldsa.times(c, f) + group.mask(i, s, ("answer", msg), 1792)) % Q for i, u, f in zip(s, y, scaled(by))]
                sign = lambda z: _steer.combine(ps, ahat, t1, w1, ctilde, c, (offset + sum(z)) % Q)
                count["other"] += bool(sign(answer(sets[a - 1])))
                count["short"] += bool(sign(answer(s)[1:]))
                sig = sign(answer(s))
                if sig:
                    count["signed"] += 1
                    count["verified"] += _mldsa.stock_verify(ps, pk, b"", msg, sig)
                    count["forged"] += _mldsa.stock_verify(ps, pk, b"", msg + b"x", sig)
    mean, spread = count["attempts"] / count["signed"], price(line)[2] / sqrt(count["signed"])
    ok = ok and count["verified"] == count["signed"] and count["forged"] == count["other"] == count["short"] == 0 and abs(mean - price(line)[2]) < 3 * spread
    print("  ", count, "; %.0f attempts for a signature, model %.0f +- %.0f" % (mean, price(line)[2], spread))
    honest, shift, fits = tuple(sorted(rng.choice(n, key.m, replace=False).tolist())), rng.integers(-3, 4, 3840), {None: [], "weights": [], "scale": []}
    for inside in (1, 2, 7):
        s = tuple(sorted(honest[:inside] + tuple(rng.permutation([i for i in range(n) if i not in honest])[:t - inside].tolist())))
        for spoil, out in fits.items():
            (new, d), (old, _) = (group.rest(honest[0], s, honest, e, spoil) for e in (shift, 0 * shift))
            out.append(int((inside * (new - old) == d * shift).sum()))
    ok = ok and min(fits[None]) == 3840 and min(fits["weights"]) < 3840 and min(fits["scale"]) < 3000
    print("  places where a rest moves by the shift over t, at t = 1, 2 and 7: %s; controls, rounded weights: %s; a scale of D / 7: %s" % tuple(fits.values()))
print("all checks and controls hold" if ok else "FAILED")
