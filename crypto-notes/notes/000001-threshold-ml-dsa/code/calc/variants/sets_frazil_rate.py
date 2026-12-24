"""Frazil on ML-DSA-44 and ML-DSA-87: with the constant 1 left out of u, the pass rate reads the key (proofs/other-sets-frazil.md).

Run:  python3 sets_frazil_rate.py   (about two minutes on four cores)

A play on values, in three rounds, with the constants, keys and kit of sets_frazil_toy.py. Each test has a nonce of its own from both tables (masses on 16 bits), an admitted challenge c and a coin
from the exponential distribution. The number is formed from u and Gamma with no pieces. A watcher sees only c and the verdict, and sums verdict times c, less its mean.
The judge holds this sum against g = 1 s^*, for which <c, g> is the sum of all entries of c s, and counts the keys among 10,000 others that fit the view better. Both programs run on the same draws.
At this count the view rules out most keys and fixes no coefficient. The last figure is the count at which it fixes the sum of all polynomials of the key.
"""
from multiprocessing import Pool
from pathlib import Path

exec((Path(__file__).resolve().parent / "sets_frazil_toy.py").read_text().split('print("1. Signing")')[0])
from _sets_pick import rotations  # noqa: E402


def world(name):
    C, rng = Consts((name, 3), 8, 12, 17, 12), np.random.default_rng(10)
    return C, Key(C, rng), rng.integers(0, C.m0, 20000)


def part(job):
    """The view of the watcher on about 200,000 tests, for the program without the constant and with it."""
    (C, K, v), rng = world(job[0]), np.random.default_rng(job)
    tau, bar, ones = C.S.TAU, lcm(*C.ks), star(np.ones(len(K.s), np.int64), K.s)
    turn = np.concatenate([rotations(p) for p in K.s.reshape(-1, 256)]).astype(np.float32)      # x turn = x s^*, exact at these sizes
    xs = [2 * np.arange(-len(t[0]), len(t[0])) + 1 for t in C.tabs]
    mass = [np.cumsum([0] + [t[0][abs(y) // 2] / 2.0 ** (t[1] + 1) for y in x]) for t, x in zip(C.tabs, xs)]
    look = [np.repeat(x, np.diff(np.rint(m * 2 ** 16).astype(int))).astype(np.float32) for x, m in zip(xs, mass)]
    index, n, sums, passed, total, square = np.array([C.first(int(x)) for x in v]), 0, np.zeros((2, 256)), np.zeros(2), np.zeros(256), np.zeros((256, 256))
    while n < 200000:
        c = np.zeros((3000, 256))
        np.put_along_axis(c, rng.random(c.shape).argpartition(tau, 1)[:, :tau], 1 - 2 * rng.integers(0, 2, (3000, tau)), 1)
        cc = np.rint((np.fft.ifft(abs(np.fft.fft(c * TW)) ** 2) * TW.conj()).real)[:, :128]
        admitted = (cc[:, 1:] ** 2).sum(1) <= FILTER[C.S.name]
        c, cc = c[admitted], cc[admitted]
        x = np.concatenate([t[rng.integers(0, 2 ** 16, (len(c), size), np.uint16)] for t, size in zip(look, C.size)], 1)      # the odd integers 2x
        u, at = (x @ turn).astype(np.float64), rng.integers(0, len(v), len(c))
        E, up = np.floor(rng.exponential(size=len(c)) / C.L * 2 ** RING).astype(np.int64), rng.random(len(c))
        for one in (0, 1):
            wire = u - (1 - one) * ones      # (2x - 1 + one) s^*
            assert (wire[0] == star(x[0] - 1 + one, K.s)).all()
            th = -C.L * ((c * wire).sum(1) / 2 ** C.ring + (2 * cc @ K.gam - cc[:, 0] * K.gam[0]) / (2 * bar * Q))
            assert not one or abs(th[0] - C.theta(x[0].astype(np.float64), times(c[0], K.s))) < 1e-9
            rho = np.floor(((v[at] / C.m0 + th / C.L) % 1) * 2 ** RING + up).astype(np.int64)
            ok = (((rho + E % 2 ** C.low) % 2 ** RING >> C.low) - index[at] - C.k0 - 1) % C.G + C.k0 + 1 - C.G + np.minimum(E >> C.low, C.G - 1 - C.k0) >= 0
            sums[one], passed[one] = sums[one] + ok @ c, passed[one] + ok.sum()
        n, total, square = n + len(c), total + c.sum(0), square + c.T @ c
    return n, sums, passed, total, square


if __name__ == "__main__":
    for name in (44, 87):
        with Pool(4) as pool:
            n, sums, passed, total, square = (sum(x) for x in zip(*pool.map(part, [(name, i) for i in range(8)])))
        (C, K, _), p, rng = world(name), passed / n, np.random.default_rng(name)
        ones = lambda s: star(np.ones(len(s), np.int64), s)
        seen, g, others = sums - np.outer(p, total), ones(K.s), np.array([ones(rng.integers(-2, 3, len(K.s))) for _ in range(10000)])
        z, cos = seen @ g / np.sqrt(p * (1 - p) * (g @ square @ g)), seen @ g / np.sqrt((seen ** 2).sum(1) * (g @ g))
        slope = C.L / 2 ** C.ring      # nats for each unit of <c, g>
        fit = lambda x, one: slope * p[one] * (x @ seen[one]) - (slope * p[one]) ** 2 * ((x @ square) * x).sum(-1) / 2      # the log-likelihood of a key, up to a factor
        better = [int((fit(others, one) > fit(g, one)).sum()) for one in (0, 1)]
        print(f"ML-DSA-{name}: {n:,} tests, of which {p[1]:.4f} pass with the constant and {p[0]:.4f} without it")
        check(f"with the constant 1 in u the sum of the watcher lies {z[1]:.1f} deviations along g (cosine {cos[1]:.2f}), and {better[1]:,} of 10,000 other keys fit it better", abs(z[1]) < 3.5 and better[1] > 500)
        check(f"control, with the constant left out it lies {z[0]:.1f} deviations along g (cosine {cos[0]:.2f}), and {better[0]:,} of 10,000 other keys fit it better", z[0] > 6 and better[0] < 100)
        print(f"   computed: neighbours in g differ by twice a coefficient of the sum of all polynomials, and 2^{log2(2 * (1 - p[0]) / p[0] * 256 / C.S.TAU * (4 / slope) ** 2):.0f} tests fix each at four deviations")
    sys.exit(1 if bad else 0)
