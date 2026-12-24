"""How many releases give the key once honest scores or latents show, in two models for Pingo in three rounds.

Run: python3 three_rounds_regress.py   (about five minutes)

Keys, the matrix, kappa, the key check and widths are those of the rows, and so are level, window and chain in part 1. Attempts are a model: latents and nonces are normal values in floating point, challenges are uniform among the admissible ones,
and the error of a cell is uniform. No message, proof, lock, block or approval is formed, and each part runs on one key. three_rounds_leaks.py shows on messages how scores and latents come out.
The adversary reads the vector t of the record, the pieces of corrupt parties, the challenges and the values named below. From a released sum, the cells and t it forms the second part of the honest nonces plus
the challenge times the honest shares, up to the error of the cells, and the model hands it this value. The true key serves only to judge the result.
"""
import sys

from _shared_keys import ROWS, SCALE, covering, energy, kappa as least, statistic, widths
from _three_rounds import *

half = lambda x: fft(x)[..., :128]
back = lambda x: ifft(np.concatenate([x, x[..., ::-1].conj()], axis=-1))
bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def normal(rng, shape, var):
    """The values at 128 roots of polynomials with independent normal coefficients."""
    return (rng.standard_normal(shape) + 1j * rng.standard_normal(shape)) * np.sqrt(128 * var)


def challenges(rng, n):
    """n admissible challenges, at 128 roots."""
    out = np.zeros((0, 128), complex)
    while len(out) < n:
        c = np.zeros((n, 256))
        np.put_along_axis(c, np.argpartition(rng.random((n, 256)), 49, axis=1)[:, :49], rng.choice([-1.0, 1.0], (n, 49)), axis=1)
        c = half(c)
        out = np.concatenate([out, c[((abs(c)**2 - 49)**2).mean(axis=1) <= 2 * 1001]])
    return out[:n]


def both_parts(A, t, second, places=range(N1), doubt=200):
    """A short vector with the image t whose first part is zero off these places, or None. One rounded coefficient of this estimate of the second part serves for each place, the nearest to integers first, in an elimination modulo q.
    Up to two of the last 200 that serve may also move by one."""
    n, one = len(places), np.zeros(N1, np.int64)
    rows = np.argsort(abs(second - np.rint(second)).ravel(), kind="stable")[:n]
    m = np.stack([ml.mat_vec(A, e, ml.ZETAS)[rows] for e in np.eye(N1, dtype=np.int64)[places]] + [(t[rows] - np.rint(second).astype(np.int64).ravel()[rows]) % Q], axis=1)
    m = np.concatenate([m, np.eye(n, dtype=np.int64)[:, n - doubt:]], axis=1)
    for j in range(n):
        p = j + int(np.flatnonzero(m[j:, j])[0])
        m[[j, p]] = m[[p, j]]
        m[j, j:] = m[j, j:] * pow(int(m[j, j]), -1, Q) % Q
        m[j + 1:, j:] = (m[j + 1:, j:] - m[j + 1:, j:j + 1] * m[j, j:]) % Q
    for j in range(n - 1, 0, -1):
        m[:j, n:] = (m[:j, n:] - m[:j, j:j + 1] * m[j, n:]) % Q
    moves = np.concatenate([0 * m[:, n:n + 1], m[:, n + 1:], -m[:, n + 1:]], axis=1)
    for a, b in np.argwhere((abs(ml.centred(m[:3, n, None, None] + moves[:3, :, None] + moves[:3, None, :])) < 64).all(axis=0))[:1]:
        one[places] = (m[:, n] + moves[:, a] + moves[:, b]) % Q
        return np.concatenate([ml.centred(one), ml.centred(t - ml.mat_vec(A, one, ml.ZETAS))])


def judged(estimate, hidden, where, found): return np.std((estimate - hidden[5:])[where]), int((np.rint(estimate) == hidden[5:])[where].sum()), where.sum(), found is not None and bool((found == hidden.ravel()).all())


def image(A, s): return (ml.mat_vec(A, s.ravel()[:N1] % Q, ml.ZETAS) + s.ravel()[N1:]) % Q


def known_scores(marks, off):
    """Stock pieces, 5 of 5. Signers 1 and 2 are corrupt and active beside signer 3, and each attempt passes the true test. The adversary knows the score of signer 3, exactly or up to a normal error of off units."""
    rng, (pieces, key), A = np.random.default_rng(1), dealt(), turn(0)
    p, hidden = split(pieces, A, 3), pieces[1, 2]
    known = sum(s / len(set(A) - set(U)) for U, s in pieces.items() if 3 not in U and U != (1, 2))
    t = (image(key["A"], sum(pieces.values())) - image(key["A"], sum(s for U, s in pieces.items() if U != (1, 2)))) % Q
    x, kappa, gamma, b = p["x"][:, :128], p["hat"][:128], p["gamma"][:128], BI / UNIT
    phi, first = (1 - np.sqrt(1 - gamma / kappa**2)) / gamma, (abs(x[:5])**2).sum(axis=0) / VAR[0, 0]
    sums, power, done, tried = np.zeros((3, 6, 128), complex), np.zeros(128), 0, 0
    while done < marks[-1]:
        u = rng.standard_normal((3, 2**14))  # each score is normal, whatever the challenge, since the pad fills the norm up to B
        coin = rng.geometric(1 - 2**(-1 / 256), 2**14) - 1
        total = (b * u - b * b / 2).sum(axis=0) / STEP + coin
        u = u[0, (LOW <= total) & (total < TOP) & (coin < 256 * CHAIN)][:2048]
        tried += 2**14 * len(u) / ((LOW <= total) & (total < TOP) & (coin < 256 * CHAIN)).sum()
        c, g, last = challenges(rng, len(u)), normal(rng, (len(u), 128), 1), rng.standard_normal(len(u))
        k = kappa * c
        along = ((k.conj() * g).real.sum(axis=1) / 128 + np.sqrt(b * b - (abs(k)**2).sum(axis=1) / 128) * last) / b
        g -= k / b * (along + u)[:, None]  # the latent, given its score
        n0 = normal(rng, (len(u), 6, 128), VAR[-1, 0])
        pull = g / kappa - phi * ((x[5:].conj() * n0).sum(axis=1) / VAR[-1, 0] + normal(rng, (len(u), 128), 1) * np.sqrt(first))
        seen = n0 + x[5:] * (pull + c)[:, None] + half(rng.uniform(-4096, 4096, (len(u), 6, 256)))
        score = np.rint((b * u - b * b / 2) / STEP)
        told = STEP * np.stack([score, score + off * rng.standard_normal(len(u)), rng.permutation(score)]) - b * b / 2
        sums -= np.tensordot(told, c.conj()[:, None] * seen, 1)
        power += (abs(c)**2).sum(axis=0)
        done += len(u)
        if done in marks:
            est = np.clip(back(sums / power) - known[5:], -4, 4)
            yield done, tried, [judged(e, hidden, np.ones((6, 256), bool), both_parts(key["A"], t, e)) for e in est]


def opened_latents(marks):
    """The covering for 7 of 10. Four of the seven active signers are corrupt, one more than the row allows. They hold all set seeds, so each attempt is released and latents and kappa of the three others show."""
    rng, lacks, corrupt, row = np.random.default_rng(2), covering(10, 7), 15, next(r for r in ROWS if r[:3] == ("cover", 7, 10))
    (v, omega, bound), count = widths(row), np.array([u.bit_count() for u in range(1024)])
    var, holders = np.repeat(v, [5, 6])[:, None].astype(float), count[127 & ~lacks]
    rests = lambda value, A: np.stack([(value * (lacks >> i & 1 == 0) / np.maximum(count[sum(1 << j for j in A) & ~lacks], 1)).sum(axis=1).reshape(11, 256) for i in A])
    while True:
        value = rng.integers(-4, 5, lacks.shape)
        if all((statistic(least(energy(rests(value, A), row))[1]**2) <= bound**2).all() for A in combinations(range(10), 7)):
            break
    x, need = half(rests(value, range(7))), energy(rests(value, range(7)), row)
    gamma, kappa = need * (1 - omega), least(need)[1] / SCALE
    unseen, matrix_ = lacks & corrupt == corrupt, ml.expand_a(PS, rng.bytes(32))
    hidden = (value * unseen).sum(axis=1).reshape(11, 256)
    known = sum((value * ~unseen * (lacks >> i & 1 == 0) / holders).sum(axis=1) for i in (4, 5, 6)).reshape(11, 256)
    t = (image(matrix_, value.sum(axis=1)) - image(matrix_, (value * ~unseen).sum(axis=1))) % Q
    one, two = np.flatnonzero(unseen.any(axis=1)[:N1]), unseen.any(axis=1)[N1:].reshape(6, 256)
    print("   the four lack a value at %d of the 1280 places of the first part and at %d of the 1536 of the second, %d more than t has equations" % (len(one), two.sum(), len(one) + two.sum() - N2))
    gram, right, done = np.zeros((2, 128, 4, 4), complex), np.zeros((2, 128, 4, 6), complex), 0
    while done < marks[-1]:
        c = challenges(rng, 512)
        seen, told = c[:, None] * x[4:, 5:].sum(axis=0), [c]
        for i in (4, 5, 6):
            g = rng.standard_normal((512, 257))
            radius = np.linalg.norm(g, axis=1, keepdims=True)
            shown = np.floor(NORM * g / radius + rng.random(g.shape)) / NORM * np.rint(4096 * radius) / 4096  # from the entries of the proof; the public rotation is left out
            n0 = normal(rng, (512, 11, 128), var)
            pull = half(g[:, :256]) / kappa[i] - (1 - np.sqrt(1 - gamma[i] / kappa[i]**2)) / gamma[i] * (x[i].conj() * n0 / var).sum(axis=1)
            seen = seen + n0[:, 5:] + x[i, 5:] * pull[:, None] + half(rng.uniform(-4096, 4096, (512, 6, 256)))
            told.append(half(shown[:, :256]) / kappa[i])
        for n, y in enumerate((np.stack(told, axis=1), np.stack([c] + [np.roll(v, 1, axis=0) for v in told[1:]], axis=1))):
            gram[n] += np.einsum("apz,aqz->zpq", y.conj(), y)
            right[n] += np.einsum("apz,ajz->zpj", y.conj(), seen)
        done += 512
        if done in marks:
            est = [(back(np.linalg.solve(a, y)[:, 1:].sum(axis=1).T) - known[5:]) * two for a, y in zip(gram, right)]
            yield done, [judged(e, hidden, two, both_parts(matrix_, t, e, one)) for e in est]


line = lambda x: "error %.2f, %d of %d right, key found %s" % x

if __name__ == "__main__":
    print("1. Stock pieces, 5 of 5, two cheaters active beside one honest signer. Regression of the second part on the honest score.")
    for done, tried, (exact, near, other) in known_scores((2**19, 3 * 2**18, 2**20), 3):
        print("   %d releases of %.1f million attempts: exact scores, %s; scores off by 3 units, %s; control, scores of other attempts, %s" % (done, tried / 10**6, line(exact), line(near), line(other)), flush=True)
    check("the regression gives the key on known scores, and not on other scores", exact[3] and near[3] and not other[3])
    print("2. The covering for 7 of 10, four cheaters. Regression of the second part on the opened latents.")
    for done, (shown, other) in opened_latents((1024, 2048, 4096, 8192, 16384)):
        print("   %d releases: %s; control, latents of other attempts, %s" % (done, line(shown), line(other)), flush=True)
    check("the regression gives each hidden coefficient on the opened latents, and not on other latents", shown[1] == shown[2] and shown[3] and not other[3])
    sys.exit(1 if bad else 0)
