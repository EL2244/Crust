"""Four cheap ways to a joint nonce that give the key or leave the nonce local (the last in proofs/short-kills.md, section 2).

Run: python3 attacks-short-kills-nonces.py
Real: ML-DSA-65's ring, hashes, tests and encodings. Each signature is a stock one, and a found key must equal s1 and
sign a fresh message for a stock verifier. Ideal: the joint computation, which holds the key, forms the nonce y from the
signers' inputs, tests in secret and shows only signatures. Of 17 signers 16 are corrupt. They follow the steps, know
their own inputs, and read the public key and the signatures (c, z), where z = y + c s1.

Hidden choice. Each signer enters a piece, uniform on the standard's box, and a secret uniform index picks the piece that
  serves, once for the nonce or once for each coefficient. Move: a cheater finds its piece within beta of z, or by the
  high bits of its image, and z less the piece is c s1 there. With noise of each signer on top, the cheaters enter equal
  pieces, so z less piece and own noise is c s1 under the honest noise alone, and a mean over signatures gives s1.
  Control: the nonce is the sum of the pieces modulo the width, with a secret carry.
Lasting matrix. y = Y (u_1 + ... + u_17) for a secret short Y of 5 by 10 polynomials that serves all signatures and fresh
  u_i, with a Gaussian test on y that is exact up to 9 deviations (4.5 at narrow widths). Move: regress z on the cheaters' sum to get Y, and subtract its part.
  Control: a fresh Y for each nonce.
Monomials and rotations. A start vector that is public, or known to the cheaters if one of them draws it, is turned by
  each signer in turn: by X^e in each polynomial, or by a
  unitary matrix at each complex root, where one honest turn makes the direction uniform. Move: try the 512 monomials;
  or read 2<z, c s1> - |c s1|^2 = |z|^2 - radius^2 at each root, one linear equation per signature. Control: the start
  vector is jointly secret, which the chain was to save.
Products. Noise that fills the directions off the line through s = (s1, s2) needs the products s_i s_j* of all pairs of
  the key's 11 polynomials. Move: [A | I] times column j of the products is t s_j*. Controls: the products with i = j
  alone, and t without its low bits.
"""
from _joint_signer import *

T, WIDTH = 17, 2 * GAMMA1
box = lambda rng, *shape: rng.integers(-GAMMA1 + 1, GAMMA1 + 1, shape + (L, N))
wrap = lambda y: (y + GAMMA1 - 1) % WIDTH - GAMMA1 + 1
message = lambda rng: b"approved %d" % rng.integers(1 << 60)
exact = lambda joint, guess: int((guess == joint.key.s1).sum())


def sessions(joint, rng, count, nonce, **tests):
    """Signatures with what the cheaters entered in the attempt that passed. nonce() gives (y, known, hidden)."""
    for _ in range(count):
        m, sig = message(rng), None
        while sig is None:
            y, known, hidden = nonce()
            sig = joint.sign(m, y, **tests)
        assert openssl_accepts(joint.pk, m, sig)
        yield sig, known, hidden


# Hidden choice
def choice(rng, form, noise=0):
    def nonce():
        pieces = box(rng, T)  # piece 0 is the honest signer's
        if noise:
            pieces[2:] = pieces[1]
        top = np.clip(np.rint(rng.normal(0, noise, (L, N))), -6 * noise, 6 * noise).astype(np.int64)  # the cheaters add none
        index = rng.integers(T, size=(L, N) if form != "whole" else (1, 1)) + np.zeros((L, N), dtype=np.int64)
        y = wrap(pieces.sum(0)) if form == "sum" else np.take_along_axis(pieces, index[None], 0)[0]
        known = pieces[1:] if form != "sum" else np.concatenate([wrap(pieces[1:].sum(0))[None], pieces[1:]])  # on a sum they try their own sum too
        return y + top, known, index
    return nonce


def whole_nonce(form, count):
    rng = np.random.default_rng(1)
    joint = Joint(rng)
    A, t1, near, image, keys = expand_a(joint.pk[:32]), unpack(joint.pk[32:], 10).reshape(K, N), 0, 0, 0
    for sig, pieces, _ in sessions(joint, rng, count, choice(rng, form)):
        (c, z), h = opened(sig), sig_decode(sig)[2]
        w1 = use_hint(h, apply(A, z) - mul(c, t1 << D))
        a = [p for p in pieces if np.abs(z - p).max() <= BETA]
        b = [p for p in pieces if (high(apply(A, p)) == w1).all()]
        near, image = near + bool(a), image + bool(b)
        keys += bool(a) and found(joint, divide(z - a[0], c), rng)
    return near, image, keys


def rotations_of(c):
    """Row i gives coefficient i of c times a polynomial."""
    return zmul(c, np.eye(N, dtype=np.int64)).T


def by_coefficient(form, count):
    rng = np.random.default_rng(2)
    joint = Joint(rng)
    rows, values, own, seen, false = [[] for _ in range(L)], [[] for _ in range(L)], 0, 0, 0
    for sig, pieces, index in sessions(joint, rng, count, choice(rng, form)):
        c, z = opened(sig)
        close = np.abs(z - pieces) <= BETA
        once, gap = close.sum(0) == 1, ((z - pieces) * close).sum(0)
        own, seen = own + (index > 0).sum(), seen + once.sum()
        false += (once & (gap != zmul(c, joint.key.s1))).sum()  # counted by the judge
        for p in range(L):
            rows[p].append(rotations_of(c)[once[p]])
            values[p].append(gap[p][once[p]])
    guess = np.zeros((L, N), dtype=np.int64)
    for p in range(L):
        M, v = np.concatenate(rows[p]).astype(float), np.concatenate(values[p])
        while len(v) > N:  # drop the worst equation until all agree
            x = np.linalg.lstsq(M, v, rcond=None)[0]
            guess[p] = np.rint(x)
            if not (M @ guess[p] - v).any() or len(v) < N + 40:
                break
            basis = np.linalg.qr(M)[0]
            keep = np.arange(len(v)) != np.argmax(np.abs(M @ x - v) / np.sqrt(1.001 - (basis ** 2).sum(1)))
            M, v = M[keep], v[keep]
    return seen / (count * L * N), false, found(joint, guess, rng)


def noise_on_top(form, noise, counts):
    rng = np.random.default_rng(3)
    joint = Joint(rng)
    top, weight, kept, out, reach = np.zeros((L, N // 2), complex), np.zeros(N // 2), 0, [], 6 * noise + BETA
    for i, (sig, pieces, _) in enumerate(sessions(joint, rng, counts[-1], choice(rng, form, noise), bound=GAMMA1 - reach), 1):
        c, z = opened(sig)
        rest = z - pieces[0]
        close = np.abs(rest) <= reach
        top, weight, kept = top + np.conj(slots(c)) * slots(rest * close), weight + np.abs(slots(c)) ** 2, kept + close.mean()
        if i in counts:
            estimate = unslots(top / weight) * i / kept
            out.append((i, (estimate - joint.key.s1).std(), found(joint, np.rint(estimate).astype(np.int64), rng)))
    return out


near, image, keys = whole_nonce("whole", 170)
print(f"one index for the nonce, 170 signatures: a cheater's piece within beta of z in {near}, by the high bits in {image}; 16 in 17 would be 160")
report("event", f"one index for the nonce: each of these {near} signatures alone gives s1", keys == near > 150)
report("control", "sum with a secret carry, 40 signatures", any(whole_nonce("sum", 40)))
share, false, key = by_coefficient("each", 2)
print(f"one index for each coefficient: one piece within beta at {share:.3f} of the places, {false} of them false")
report("event", "one index for each coefficient: s1 from two signatures", key)
report("control", "sum with a secret carry, 300 signatures", by_coefficient("sum", 300)[2])
print("noise on top, error of a coefficient of s1 by the rule noise / sqrt(49 signatures 16/17):")
for noise, counts in ((30, (400, 1600)), (60, (1600, 6400))):
    runs = noise_on_top("each", noise, counts)
    for i, error, key in runs:
        print(f"  deviation {noise}, {i:,} signatures: error {error:.3f}, rule {np.sqrt((noise ** 2 + 19) / (TAU * i * 16 / 17)):.3f}")
    report("event", f"honest noise of deviation {noise} on top, equal pieces: s1 from {counts[-1]:,} signatures", runs[-1][2])
report("control", "the same on a sum with a secret carry, deviation 30, 1,600 signatures", noise_on_top("sum", 30, (1600,))[0][2])
for noise in (100, 400):
    print(f"  scaled to a deviation of {noise}, clipped at six: 2^{np.log2(noise ** 2 * 17 / (TAU * 16 * 0.12 ** 2)):.1f} signatures for an error of 0.12, and the test on z passes {(1 - (6 * noise + BETA) / GAMMA1) ** (L * N):.3f} in place of {(1 - BETA / GAMMA1) ** (L * N):.3f}")


# Lasting matrix
COLUMNS = 10


def gaussian_test(rng, precision, cap):
    """Accepts with chance exp(-<z, v> + <v, v>/2 - cap) in the metric of the nonce."""
    def test(v, z):
        vs, zs = slots(v).T, slots(z).T
        form = lambda a, b: 2 / N * np.einsum("ki,kij,kj->", np.conj(a), precision(), b).real
        return np.log(rng.random()) < -form(zs, vs) + form(vs, vs) / 2 - cap
    return test


def matrix(width, counts, lasting, level=9):
    rng = np.random.default_rng(4)
    joint, held = Joint(rng), {}
    piece = width / np.sqrt(COLUMNS * N * 20 / 3 * T)

    def renew():
        held["Y"] = rng.integers(-ETA, ETA + 1, (L, COLUMNS, N))
        held["at"] = slots(held["Y"]).transpose(2, 0, 1)
        held["precision"] = np.linalg.inv(held["at"] @ np.conj(held["at"]).transpose(0, 2, 1) * T * (piece ** 2 + 1 / 12))

    def image(at, u):
        return np.rint(unslots(np.einsum("kij,jk->ik", at, slots(u)))).astype(np.int64)

    def nonce():
        if not lasting:
            renew()
        u = np.rint(rng.normal(0, piece, (T, COLUMNS, N))).astype(np.int64)
        return image(held["at"], u.sum(0)), u[1:].sum(0), (image(held["at"], u[0]), held["Y"])

    renew()
    seen, out = list(sessions(joint, rng, counts[-1], nonce, test=gaussian_test(rng, lambda: held["precision"], level * 1000 / width))), []
    c, z = map(np.array, zip(*(opened(sig) for sig, _, _ in seen)))
    u = np.array([known for _, known, _ in seen])
    for count in counts:
        U, Z = slots(u[:count]).transpose(2, 0, 1), slots(z[:count]).transpose(2, 0, 1)
        Y = np.array([np.linalg.lstsq(a, b, rcond=None)[0].T for a, b in zip(U, Z)])
        guess = np.rint(unslots(Y.transpose(1, 2, 0))).astype(np.int64)
        out.append(int((guess != seen[count - 1][2][1]).sum()))
    at = slots(guess).transpose(2, 0, 1)
    rest = z - np.array([image(at, a) for a in u])
    shift = np.array([zmul(a, joint.key.s1) for a in c])  # the judge's values from here on
    local = all((r == hidden[0] + v).all() for r, v, (_, _, hidden) in zip(rest, shift, seen))
    slope = lambda x: ((x * shift).sum() / (shift ** 2).sum(), x.std() / np.sqrt((shift ** 2).sum()))
    estimate = unslots((np.conj(slots(c))[:, None] * slots(rest)).sum(0) / (np.abs(slots(c)) ** 2).sum(0)) * T / (T - 1)
    return out, local, z.std(), rest.std(), slope(z), slope(rest), (estimate - joint.key.s1).std()


wrong, local, whole, rest, *_ = matrix(124000, (100, 200, 500), True)
print(f"lasting matrix, nonce of deviation {whole:,.0f}: wrong entries of 12,800 after 100, 200 and 500 signatures: {wrong}")
report("event", "lasting matrix: Y from 500 signatures", wrong[-1] == 0)
report("event", f"lasting matrix: z less the cheaters' part is c s1 plus the honest part, of deviation {rest:,.0f}, in each signature", local, ("holds", "does not hold"))
wrong, local, *_ = matrix(124000, (500,), False)
report("control", f"fresh matrix, 500 signatures: {wrong[0]:,} wrong entries", wrong[0] == 0 or local)
print("what the local nonce keeps of the shift under the exact test, by the rule 16/17 = 0.941, and the error of a mean for s1, by the rule 17 width / (16 sqrt(17 49 signatures)):")
for width, count in ((2500, 1500), (5000, 3000)):
    wrong, local, whole, rest, outside, inside, error = matrix(width, (count,), True, level=4.5)
    assert local
    print(f"  width {width:,}, {count:,} signatures: z keeps {outside[0]:.2f} +- {outside[1]:.2f}, z less the cheaters' part {inside[0]:.2f} +- {inside[1]:.2f}; error {error:.2f}, rule {T * whole / (T - 1) / np.sqrt(T * TAU * count):.2f}")
print(f"  scaled to width 124,000 and an error of 0.12: 2^{np.log2(T * 124000 ** 2 / ((T - 1) ** 2 * TAU * 0.12 ** 2)):.1f} signatures")


# Monomials and rotations
def turn(v, e):
    """X^e times each polynomial, for exponents modulo 512."""
    both = np.concatenate([v, -v], -1)
    return np.take_along_axis(both, (np.arange(N) - e[..., None]) % (2 * N), -1)


def monomials(public):
    rng = np.random.default_rng(5)
    joint = Joint(rng)

    def nonce():
        start, secret = rng.integers(-GAMMA1 + 1, GAMMA1, (2, L, N))  # a range that a change of sign keeps
        y = start if public else secret
        for _ in range(T):
            y = turn(y, rng.integers(2 * N, size=L))
        return y, start, None

    sig, start, _ = next(sessions(joint, rng, 1, nonce))
    c, z = opened(sig)
    tries = np.array([turn(start, np.full(L, e)) for e in range(2 * N)])
    best = np.abs(z - tries).max(-1).argmin(0)
    return found(joint, divide(z - tries[best, np.arange(L)], c), rng)


def rotations(public, noise, counts, width=124000):
    rng = np.random.default_rng(6)
    joint = Joint(rng)
    flat = np.broadcast_to(np.eye(L) / width ** 2, (N // 2, L, L))

    def nonce():
        start, secret, way = slots(rng.normal(0, width, (3, L, N)))
        radius = np.linalg.norm(start if public else secret, axis=0)
        y = unslots(way / np.linalg.norm(way, axis=0) * radius) + rng.normal(0, noise, (L, N))
        return np.rint(y).astype(np.int64), np.linalg.norm(start, axis=0), None

    gram, right, out = np.zeros((N // 2, 11, 11)), np.zeros((N // 2, 11)), []
    for i, (sig, radius, _) in enumerate(sessions(joint, rng, counts[-1], nonce, test=gaussian_test(rng, lambda: flat, 9 * 750 / width)), 1):
        c, z = map(slots, opened(sig))
        a = 2 * np.conj(z) * c  # unknowns at a root: the real and imaginary parts of s1, and its squared length
        row = np.concatenate([a.real, -a.imag, -np.abs(c[None]) ** 2 * width / 50]).T / radius[:, None]
        value = ((np.abs(z) ** 2).sum(0) - radius ** 2 - L * N * (noise ** 2 + 1 / 12)) / radius
        gram, right = gram + row[:, :, None] * row[:, None, :], right + row * value[:, None]
        if i in counts:
            x = np.linalg.solve(gram, right[..., None])[..., 0].T
            estimate = unslots(x[:L] + 1j * x[L:2 * L])
            out.append((i, (estimate - joint.key.s1).std(), found(joint, np.rint(estimate).astype(np.int64), rng)))
    return out


report("event", "monomials on a public start: s1 from one signature, 512 tries for each polynomial, no corrupt signer", monomials(True))
report("control", "monomials on a secret start", monomials(False))
report("event", "rotations at each root: s1 from 30 signatures, no corrupt signer", rotations(True, 0, (30,))[0][2])
print("rotations with honest noise on top, error by the rule noise sqrt(10 / (49 signatures)):")
for noise, counts in ((10, (400, 1600)), (20, (1600, 6400))):
    runs = rotations(True, noise, counts)
    for i, error, key in runs:
        print(f"  deviation {noise}, {i:,} signatures: error {error:.3f}, rule {noise * np.sqrt(10 / (TAU * i)):.3f}")
    report("event", f"rotations, honest noise of deviation {noise}: s1 from {counts[-1]:,} signatures", runs[-1][2])
print(f"  scaled to a deviation of 124,000 / sqrt(17) and an error of 0.12: 2^{np.log2(10 * 124000 ** 2 / T / (TAU * 0.12 ** 2)):.1f} signatures")
report("control", "rotations on a secret radius, 1,600 signatures", rotations(False, 10, (1600,))[0][2])


# Products
def products(cross, low_bits):
    rng = np.random.default_rng(7)
    joint = Joint(rng)
    s = np.concatenate([joint.key.s1, joint.key.s2])
    given = np.array([[zmul(a, conjugate(b)) if cross or i == j else np.zeros(N, np.int64) for j, b in enumerate(s)] for i, a in enumerate(s)])
    t = joint.key.t if low_bits else joint.key.t1 << D
    A = expand_a(joint.pk[:32])
    return found(joint, np.array([conjugate(divide((apply(A, given[:L, j]) + given[L:, j])[0], t[0])) for j in range(L)]), rng)


report("event", "all products s_i s_j* and t give s1", products(True, True))
report("control", "the products with i = j alone", products(False, True))
report("control", "all products, and t without its low bits: a limit of this move", products(True, False))
