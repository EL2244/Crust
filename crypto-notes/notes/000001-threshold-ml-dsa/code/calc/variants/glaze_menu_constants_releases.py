#!/usr/bin/env python3
"""Releases of one honest signer beside sixteen corrupt ones on row 451, with omega^2 or the comb taken from a message (proofs/glaze-menu.md, Table C1).
Run: python3 glaze_menu_constants_releases.py   (from code/calc/variants; needs numpy, scipy, mpmath and numba; about six minutes on four cores)

Real: the sizes of ML-DSA-65 and of the row, the matrix, integer nonces, images and cells, the key check with an integer kappa, nonce, score, dither, chain, table and window.
Ideal: key generation, the engine, the proofs (so the corrupt signers send true scores) and the hash, which gives attempt i of a batch entry i of a list of admissible challenges, with no steering.
The rest is an integer piece at the widths of the key plus a vector that the adversary is handed, as in Lemma 2 of proofs/glaze-group-keys.md at one honest signer. It also holds the image of the piece.
The piece is the share and is centred at 0, so this vector is rest less share. A coalition holds a part of it, and a line computes how many responses show it in their mean.
The image alone tells two given pieces apart. So the pick between two shows that the phase reads the rest, and the guess at the piece is the gain.
With its rule dropped, the signer takes the points of a table from the task, and not only a name.
Draws are rounded normal values in floating point. A nonce is formed when its attempt is released, since no move reads the cells of the others.
The specification gives phi no value where kappa^2 lies under Gamma. The signer here reads the root in phi as 0 at such a place.
The moves read messages, the known vector and the image only. Judges read the piece. Smoothing at the reserve (Lemma C1) has no play.
"""
from multiprocessing import Pool

from _glaze_menu_join import *
from _inputs_kit import Net, Party, controls, step
from _sized_steer import ML, RHO

ROW = made(*LISTED[0])
B, T, SCALE, CELL, P1, L2 = ROW.big_b, ROW.wide, ROW.derived[1] / 2 ** 64, 4092, 2 ** 20 - 3, 3 * 2 ** 37
VAR0 = np.repeat([float(ROW.variances[i]) for i in (0, 2, 1)], [5, 1, 5])[:, None]
SEEN = VAR0 + 256 + (np.arange(11) >= 5)[:, None] * CELL ** 2 / 12
RHO2 = np.repeat([(w / 1000) ** 2 for w in ROW.rho], [5, 6])[:, None]
LEVEL, WINDOW = round(ROW.level / 1000 / UNIT), round(W / UNIT)
TWIST = np.exp(1j * np.pi * np.arange(128) / 256)
roots = lambda x: np.fft.ifft((x[..., :128] + 1j * x[..., 128:]) * TWIST) * 128
coefs = lambda f: (lambda y: np.concatenate([y.real, y.imag], -1))(np.fft.fft(f) / 128 * TWIST.conj())
bound = lambda x: 49 * x.mean() + 44.76 * x.std()
spread = lambda f: ((abs(f) ** 2 - 49) ** 2).mean(-1)
AHAT = ML.expand_a(ML.SETS[65], RHO)
HALVES = (lambda a: roots(np.concatenate([a & 4095, a >> 12]) * 1.0).transpose(2, 0, 1).copy())(np.array([[ML.intt(p, ML.ZETAS) for p in r] for r in AHAT]))


def times_a(x):
    """A x modulo q for a list of integer vectors, on the two halves of the entries of A. Each product is an integer up to an error far under 1/2."""
    y = coefs(np.ascontiguousarray((HALVES @ np.ascontiguousarray(roots(x * 1.0).transpose(2, 1, 0))).transpose(2, 1, 0)))
    assert abs(y - np.rint(y)).max(initial=0) < 0.01
    y = np.rint(y).astype(np.int64)
    return (y[:, :6] + (y[:, 6:] % Q << 12)) % Q


@functools.cache
def challenges(count=8192):
    g, out = np.random.default_rng(49), []
    while sum(map(len, out)) < count:
        c = np.zeros((count, 256))
        np.put_along_axis(c, g.random((count, 256)).argsort(1)[:, :49], g.choice([-1.0, 1.0], (count, 49)), 1)
        out.append(c[spread(roots(c)) <= 44.76 ** 2])
    return np.concatenate(out)[:count]


def piece(g):
    k = np.arange(-80, 81)
    return np.array([g.choice(k, 256, p=(p := np.exp(-k * k / (2 * v))) / p.sum()) for v in RHO2[:, 0]])


def key_check(gamma, om):
    """KeyCheck of specs/glaze.md on the scale of the joined form and at D_0 = 0, in floating point. It gives kappa at the roots, or None."""
    target = SCALE * sqrt(1 + T) * np.sqrt(np.maximum(gamma / (1 - om), 2.0 ** -20))
    kappa = np.rint(target @ COS / 128)
    kappa[1:] = np.clip(kappa[1:], -364, 364)
    kappa[0] += np.ceil((target - kappa @ BACK.T).max()) + 1
    values = kappa @ BACK.T / SCALE
    return values if abs(kappa[0]) <= 29524 and bound(values ** 2) <= B * B and (1 + T) * bound(gamma) <= B * B else None


class Signer(Party):
    @step("om?")
    def load(s, om=None):
        """The check of the rest in the store."""
        om = float(ROW.omega2) if s.keeps("omega from the record") or om is None else om
        s.need(omega_in_range=0 <= om < 0.25)
        s.x = roots(s.rest)
        s.gamma = (abs(s.x) ** 2 / VAR0).sum(0)
        s.kappa = key_check(s.gamma, om)
        if s.kappa is None:
            return False
        part = (1 + T) / s.kappa ** 2
        s.phi = part / (1 + np.sqrt(np.maximum(1 - s.gamma * part, 0)))
        return True

    @step("table?")
    def task(s, table=None):
        s.table = np.array(COMBS[60] if s.keeps("comb from the record") or table is None else table)
        kc = coefs(s.kappa * roots(s.net.list))
        s.k = np.concatenate([kc, np.sqrt(B * B - (kc * kc).sum(1))[:, None]], 1)
        return bool((spread(roots(s.net.list)) <= 44.76 ** 2).all())

    @step()
    def score(s):
        g = s.net.rng
        s.g = g.standard_normal(s.k.shape, np.float32)
        s.theta = constant(B, T) - np.einsum("ij,ij->i", s.k, s.g) - T / 2 * np.einsum("ij,ij->i", s.g, s.g, dtype=float)
        s.o = (engine(s.net, s.table, len(s.g)) + np.rint((s.theta - 2.0 ** -29 + 2.0 ** -14 * g.standard_normal(len(s.g))) / UNIT).astype(np.int64)) % P
        return s.o

    @step("at")
    def answer(s, at):
        """Cells and response of the named attempts that lie in the window. The response holds the share less its known part, and the adversary holds all masks."""
        g, at = s.net.rng, at[(s.o[at] + s.net.proved[at] - LEVEL) % P < WINDOW]
        n0 = np.rint(g.standard_normal((len(at), 11, 256)) * np.sqrt(VAR0))
        h = (1 + T) / s.kappa * roots(s.g[at, :256].astype(float)) - s.phi * (s.x.conj() * roots(n0) / VAR0).sum(1)
        s.at, s.y = at, np.rint(n0 + coefs(s.x * h[:, None]) + 16 * g.standard_normal(n0.shape)).astype(np.int64)
        z = s.y[:, :5] + np.rint(coefs(roots(s.net.list[at])[:, None] * roots(s.share * 1.0))).astype(np.int64)
        return dict(at=at, cells=(times_a(s.y[:, :5]) + s.y[:, 5:]) % Q // CELL, z=z % P1)


def engine(n, table, count):
    """The honest share of each coin. The net keeps the sum of the corrupt shares, and the sum of the sixteen scores that ideal proofs admit."""
    g = n.rng
    k, u = g.geometric(0.5, count) - 1, g.standard_normal((count, 16))
    e = np.where(k < ROW.chain, k * L2, LEVEL + WINDOW // 2 + P // 2) + table[g.integers(0, len(table), count)]
    n.theirs = g.integers(0, P, count)
    a = 16 * constant(B, T) - B * u.sum(1) - T / 2 * ((u * u).sum(1) + g.chisquare(16 * 256, count))
    n.proved = (n.theirs + np.rint(a / UNIT).astype(np.int64)) % P
    return (e - n.theirs) % P


def longest(gamma, g, starts=8):
    """A search for the admissible challenge with the longest shift, by moves of one coefficient under a rising charge on the spread."""
    unit, best, found = roots(np.eye(256)), 0, None
    for _ in range(starts):
        c = challenges()[g.integers(8192)].copy()
        for charge in (0.02, 0.1, 0.5, 3.0):
            value = lambda f: abs(f) ** 2 @ gamma / gamma.sum() - charge * np.maximum(spread(f) - 44.76 ** 2, 0)
            idle = 0
            while idle < 4:
                i = g.choice(np.flatnonzero(c), 12, replace=False)
                spots = [np.append(np.flatnonzero(c == 0), j) for j in i]
                v = np.array([value(roots(c) - c[j] * unit[j] + np.concatenate([unit[x], -unit[x]])) for j, x in zip(i, spots)])
                a, b = np.unravel_index(v.argmax(), v.shape)
                idle = idle + 1 if v[a, b] < value(roots(c)) + 1e-9 else 0
                c[i[a]] = 0
                c[spots[a][b % 208]] = 1.0 if b < 208 else -1.0
        if spread(roots(c)) <= 44.76 ** 2 and value(roots(c)) > best:
            best, found = value(roots(c)), c
    return np.tile(found, (8192, 1))


def signer(n, task={}, edge=False, **load):
    """Keys are drawn until the check passes. With edge the play is granted a rest that is scaled up to the edge of the check, and the longest challenge found for it in each attempt."""
    s = Signer(n, "signer")
    while True:
        n.hidden = piece(n.rng)
        x = n.hidden + np.sqrt((ROW.rest - 1) * RHO2) * n.rng.standard_normal((11, 256))
        for scale in (np.arange(1.4, 0.9, -0.0001) if edge else [1.0]):
            s.rest, s.share = scale * x, n.hidden[:5]
            passed = s.load(**load)
            if passed is None:
                return None
            if passed:
                n.known, n.image = s.rest - n.hidden, (times_a(n.hidden[None, :5])[0] + n.hidden[5:]) % Q
                n.list = longest(s.gamma, n.rng) if edge else challenges()
                return s if s.task(**task) else None


def view(s):
    """One batch as the adversary sees it: challenge and response at the roots, with the second part read from the cells, and coin plus honest score in nats."""
    n = s.net
    o = s.score()
    m = s.answer(at=np.flatnonzero((o + n.proved - LEVEL) % P < WINDOW))
    c, z1 = roots(n.list[m["at"]]), (m["z"] + P1 // 2) % P1 - P1 // 2
    ct = np.rint(coefs(c[:, None] * roots(n.image * 1.0))).astype(np.int64)
    z2 = (m["cells"] * CELL + CELL // 2 - times_a(z1) + ct + Q // 2) % Q - Q // 2
    return c, roots(np.concatenate([z1, z2], 1) * 1.0) + c[:, None] * roots(n.known), (o[m["at"]] + n.theirs[m["at"]]) % P * UNIT


def chunk(seed):
    s, read = JOB
    s.net.rng = np.random.default_rng(seed)
    return [sum(x) for x in zip(*((len(v[0]), *read(*v)) for v in (view(s) for _ in range(16))))]


def gathered(s, read, chunks):
    """Sums what read takes from each batch, over chunks of 16 batches on seeds of their own. The first entry counts the releases."""
    global JOB
    JOB, first = (s, read), int(s.net.rng.integers(1 << 40))
    with Pool(4) as workers:
        return [sum(x) for x in zip(*workers.map(chunk, range(first, first + chunks), 1))]


# ---- the moves
left = lambda c, z, v, x: v + (c[:, None] * x * z.conj() / SEEN).real.sum((1, 2)) / (128 * (1 + T))


def lines(s, chunks=8):
    """The covariance of the responses at each root, and a guess at the piece from its top eigenvectors and the known vector."""
    count, cov = gathered(s, lambda c, z, v: [np.einsum("ija,ika->ajk", z / np.sqrt(SEEN), (z / np.sqrt(SEEN)).conj())], chunks)
    u, m = np.linalg.eigh(cov)[1][:, :, -1].T * np.sqrt(SEEN), roots(s.net.known)
    return count, cov / (256 * count), coefs(u * (u.conj() * m / RHO2).sum(0) / (abs(u) ** 2 / RHO2).sum(0) - m)


def picked(s, pieces, chunks=16):
    """Takes from the opened value the part of the score that the response shows, on each of two pieces. It names the one with the larger harmonic, and gives harmonic and gap in deviations.
    It also guesses the piece with no candidate, from the slope of the first harmonic at the known vector."""
    xs, k = [roots(s.net.known + p) for p in (*pieces, 0)], np.arange(1, 9)
    def read(c, z, v):
        a, b, e = (np.exp(2j * math.pi / LN2 * np.outer(k, left(c, z, v, x))) for x in xs)
        return a.sum(1), b.sum(1), (abs(a - b) ** 2).sum(1), e[0].sum(), np.einsum("i,ija,ia->ja", e[0].real, z, c.conj()), np.einsum("i,ija,ia->ja", e[0].imag, z, c.conj())
    count, a, b, apart, e, real, imag = gathered(s, read, chunks)
    gap = (abs(a) - abs(b)) / np.sqrt(apart / 2)
    return count, int(gap[abs(gap).argmax()] < 0), abs(gap).argmax() + 1, abs(gap).max(), coefs(real * e.imag - imag * e.real) * RHO2 / SEEN


def solved(image, guess, tries=30):
    """Rounds the last five polynomials, solves for the first five from the image, and tries up to three other roundings at the least sure places."""
    inverse = np.zeros((5, 5, 256), np.int64)
    for i in range(256):
        m = [[int(x) for x in AHAT[1 + r, :, i]] + [int(r == j) for j in range(5)] for r in range(5)]
        for j in range(5):
            p = next(r for r in range(j, 5) if m[r][j])
            m[j], m[p] = m[p], m[j]
            m[j] = [x * pow(m[j][j], -1, Q) % Q for x in m[j]]
            m = [r if a == j else [(x - r[j] * y) % Q for x, y in zip(r, m[j])] for a, r in enumerate(m)]
        inverse[:, :, i] = [r[5:] for r in m]
    low, flat = np.rint(guess[6:]).astype(np.int64).ravel(), guess[6:].ravel()
    first = lambda x: ML.mat_vec(inverse, x % Q, ML.ZETAS)
    base, moves = first(image[1:].ravel() - low), [first((np.arange(1280) == i) * int(np.sign(low[i] - flat[i]))) for i in np.argsort(-abs(flat - low))[:tries]]
    for pick in itertools.chain(*(itertools.combinations(moves, size) for size in range(4))):
        s1 = ML.centred(base + sum(pick))
        if abs(s1).max() < 100:
            return np.concatenate([s1.reshape(5, 256), ML.centred(image - times_a(s1.reshape(1, 5, 256))[0])])


def fitted(s, point, stages=(8, 8, 16, 32, 96)):
    """If all points of the table are equal, the coin is known modulo ln 2, and each release is a noisy linear equation on the piece.
    A stage fits its equations against the guess so far, and stages are weighed by their noise. It gives the count, the guess, and the piece if the image confirms one."""
    guess, total, weight, count = np.zeros((11, 256)), 0, 0, 0
    for chunks in stages:
        x = roots(s.net.known + guess)
        def read(c, z, v):
            r = (left(c, z, v, x) - point * UNIT - B * B / 2 + LN2 / 2) % LN2 - LN2 / 2
            return np.einsum("i,ija,ia->ja", r, z, c.conj()), np.einsum("ija,ia->ja", z, c.conj()), (abs(c) ** 2).sum(0), r.sum(), (r * r).sum()
        k, a, b, gram, r1, r2 = gathered(s, read, chunks)
        noise = (r2 / k - (r1 / k) ** 2) / k
        total, weight, count = total + (guess - (1 + T) * coefs((a - r1 / k * b) / gram)) / noise, weight + 1 / noise, count + k
        guess = total / weight * RHO2 / (RHO2 + SEEN / (49 * weight))
    return count, guess, solved(s.net.image, total / weight)


# ---- the judges
seen = {}
cosine = lambda a, b: float((a * b / RHO2).sum() / sqrt((a * a / RHO2).sum() * (b * b / RHO2).sum()))
even, EQUAL = lambda count: [int(L2 * (j + 0.5) / count) for j in range(count)], L2 - 1


def wider(om):
    def play(n):
        s = signer(n, om=om)
        if s:
            count, cov, guess = lines(s)
            x = (s.x / np.sqrt(SEEN)).T
            width = (np.einsum("aj,ajk,ak->a", x.conj(), cov, x).real / (abs(x) ** 2).sum(1)).mean()
            seen.setdefault("wider", []).append((count, width, cosine(guess, n.hidden)))
            return width > 1.02 or cosine(guess, n.hidden) > 0.2
    return play


def told(n):
    s, place = signer(n, task=dict(table=even(4))), int(n.rng.integers(2))
    count, pick, harmonic, gap, guess = picked(s, [n.hidden, piece(n.rng)][::1 - 2 * place])
    seen.setdefault("told", []).append((count, harmonic, gap, cosine(guess, n.hidden)))
    return pick == place and gap > 5 or cosine(guess, n.hidden) > 0.09


def taken(n):
    count, guess, found = fitted(signer(n, task=dict(table=[EQUAL] * 64)), EQUAL)
    seen.setdefault("taken", []).append((count, cosine(guess, n.hidden)))
    return found is not None and (found == n.hidden).all()


def blurred(table=None):
    """A test that is handed rest and nonce. It measures the part of a score that a response does not show, and the largest of 69 harmonics of the opened value less the part that it shows."""
    def play(n):
        s = signer(n, task=dict(table=table), edge=True, om=2.0 ** -12)
        def read(c, z, v):
            w = (s.x.conj() * (roots(s.y * 1.0) + c[:, None] * s.x) / (VAR0 + 256)).sum(1)
            shown = -(c * w.conj()).real.sum(1) / (128 * (1 + T)) - T / 2 * (abs(w / s.kappa) ** 2).sum(1) / 128
            r = s.theta[s.at] - shown
            return r.sum(), (r * r).sum(), np.exp(2j * math.pi / LN2 * np.outer(np.arange(1, 70), v - shown)).sum(1)
        count, r1, r2, h = gathered(s, read, 8)
        formula = B * B - (1 + T) * abs(roots(n.list[0])) ** 2 @ (abs(s.x) ** 2 / (VAR0 + 256)).sum(0) / 128
        seen.setdefault("blurred", []).append((count, sqrt(r2 / count - (r1 / count) ** 2), sqrt(formula), abs(h).max() / sqrt(count), abs(h).argmax() + 1))
        return abs(h).max() / sqrt(count) > 5
    return play


def edge(seed):
    s = signer(Net(seed, ["omega from the record"]), edge=True, om=2.0 ** -12)
    return sqrt(B * B - (1 + T) * abs(roots(s.net.list[0])) ** 2 @ s.gamma / 128)


def honest(n):
    count, = gathered(signer(n), lambda c, z, v: [], 8)
    want = 16 * 8 * 8192 * exp(-ROW.level / 1000) * (1 - exp(-W))
    seen["honest"] = count, want
    return abs(count - want) < 4 * sqrt(want)


TABLE = [("omega from the record, omega in range", "at omega^2 = -410/4096 responses are wider along the multiples of the rest", [wider(-410 / 4096)]),
         ("comb from the record", "on a comb of four evenly spaced points the phase of the opened value reads the rest", [told] * 2),
         ("comb from the record", "on 64 equal points the releases give the piece", [taken])]
IDLE = [("omega from the record", "omega from the record alone, at -410/4096, which the test of the range refuses", [wider(-410 / 4096)]),
        ("omega from the record", "omega from the record, at 2^-12, on the phase, with rests at the edge of the check and the longest challenge found", [blurred()] * 2)]

if __name__ == "__main__":
    bad = []

    def check(text, ok):
        print(("ok   " if ok else "FAIL ") + text, flush=True)
        bad.extend([] if ok else [text])
    x = np.random.default_rng(1).integers(-2 ** 19, 2 ** 19, (3, 5, 256))
    check("products with A equal those of the number-theoretic transform", all((times_a(x)[i].ravel() == ML.mat_vec(AHAT, x[i].ravel() % Q, ML.ZETAS)).all() for i in range(3)))
    controls(check, TABLE, IDLE, [honest])
    print("     honest run: %d releases, for %.0f by the level" % seen["honest"])
    for name, (count, width, cos) in zip(("under the rules", "at -410/4096"), seen["wider"]):
        print("     %s: %d releases, variance along the multiples of the rest %.3f of that of the row, cosine of the guess and the piece %.2f (0.02 by chance)" % (name, count, width, cos))
    for name, x in zip(("under the rule", "under the rule", "on four points", "on four points"), seen["told"]):
        print("     %s: %d releases, at harmonic %d two pieces lie %.1f deviations apart, cosine of the guess and the piece %.2f" % (name, *x))
    print("     the fit, releases and cosine of the guess and the piece: under the rule %d, %.2f; on equal points %d, %.3f" % sum(seen["taken"], ()))
    print("     each fit takes 2^%.1f attempts; the mean of responses gives the known vector to 0.15 on the last five polynomials after 2^%.1f releases (computed)" % (log2(160 * 16 * 8192), log2(SEEN[6, 0] / (49 * 0.15 ** 2))))
    near = seen["blurred"][2:]
    check("at omega^2 = 2^-12 these rests and challenges leave a hidden part of %.3f and %.3f, for %.3f and %.3f by the formula, over the 0.0205 of Lemma C2" % (near[0][1], near[1][1], near[0][2], near[1][2]),
          all(x[1] > 0.0205 and abs(x[1] / x[2] - 1) < 0.03 for x in near))
    with Pool(4) as workers:
        more = workers.map(edge, range(100, 124), 1)
    check("on 24 more rests the formula gives %.3f to %.3f" % (min(more), max(more)), min(more) > 0.0205)
    reach = least(1, 300, lambda d: (log_c(60)[:69] - (joined.PHI[:69] * d / 1e4) ** 2 / 2).max() + log(near[0][0]) / 2 < log(5)) / 1e4
    print("     at this count the test on the phase sees the comb of the row only if the hidden part is under %.4f (computed), so it adds nothing to these figures" % reach)
    shows = blurred(even(8))(Net(0, ["omega from the record", "comb from the record"]))
    check("control: there the same test sees harmonic %d of a comb of eight points, at %.0f deviations; on the comb of the row the largest of 69 reach %.1f and %.1f" % (*seen["blurred"][-1][:2:-1], near[0][3], near[1][3]), shows)
    print("all checks pass" if not bad else "A CHECK FAILS")
    sys.exit(1 if bad else 0)
