"""Varve keys: a test at degree 2f among too few honest parties lets cheaters set the opened squares unseen.

Run: python3 attacks-short-active-set.py

The steps are 5, 6, 8 and 9 of section 2 in specs/varve-keys.md, with Open of specs/varve.md, then sealing and opening.
Each active party k tests that the slices of all active parties lie on a polynomial of degree 2f and posts its value
at 0. All decode the posts at degree f into the squares of the secret values.
Left out: the premise that corrupt parties and parties off the list number at most f together. The attack: the
cheaters post last. The honest slices on the log and their own give them the true squares. Each adds to its slices the
values of polynomials of degree 2f that vanish at 2f honest parties, so that the squares become a^2 / 9 and each sign
of the key comes out as plus or minus 3. Readers that follow the rules then accept no secret, and the cheaters undo the
factor and decrypt. One factor for all signs is no secret: an outsider that tries each factor decrypts too.
Under the premise 2f + 1 active parties are honest, and the test catches the shift.
Real: the sizes of one key, ML-KEM-1024 and, as the sender, the package cryptography. Ideal: a dealer shares the values,
the zeros and the tail and draws the seed of the matrix, and posts are authentic.
"""
import hashlib

import numpy as np
from cryptography.hazmat.primitives.asymmetric import mlkem

Q, VALUES, TAIL = 3329, 8224, 205
ROOT = np.zeros(Q, dtype=np.int64)
ROOT[np.arange(1, 1665) ** 2 % Q] = np.arange(1, 1665)  # the root in [1, 1664] of each nonzero square
INVERSE = np.array([0] + [pow(x, -1, Q) for x in range(1, Q)])
FIVES = 5 ** np.arange(5)


def at(x, points):
    """The values at x of the polynomials of least degree through the points {a: vector}, modulo Q."""
    total = 0
    for a, y in points.items():
        weight = 1
        for b in points:
            weight = weight * ((x - b) * pow(a - b, -1, Q) if b != a else 1) % Q
        total = (total + weight * y) % Q
    return total


def fit(points, degree):
    """The values at 0 if all points lie on polynomials of this degree, and else None."""
    base = dict(list(points.items())[: degree + 1])
    return at(0, base) if all((at(a, base) == y).all() for a, y in points.items()) else None


def share(values, degree, parties, rng):
    line = [values] + [rng.integers(0, Q, len(values)) for _ in range(degree)]
    return {h: sum(c * pow(h, e, Q) for e, c in enumerate(line)) % Q for h in parties}


# FIPS 203 at rank 4: the transform, the matrix, the encodings and the decryption inside Decaps.
GAMMA = np.array([pow(17, 2 * int(format(i, "07b")[::-1], 2) + 1, Q) for i in range(128)])
FORWARD = np.array([[pow(int(g), j, Q) for g in GAMMA] for j in range(128)])
BACKWARD = np.array([[pow(int(g), -j, Q) * pow(128, -1, Q) % Q for j in range(128)] for g in GAMMA])
halves = lambda a, table: np.stack([a[..., 0::2] @ table % Q, a[..., 1::2] @ table % Q], -1).reshape(a.shape)
ntt, intt = lambda a: halves(a % Q, FORWARD), lambda a: halves(a % Q, BACKWARD)
centre = lambda a: (a + Q // 2) % Q - Q // 2
encode = lambda a, d: np.packbits((a.reshape(-1, 1) >> np.arange(d) & 1).astype(np.uint8), bitorder="little").tobytes()
decode = lambda b, d: np.unpackbits(np.frombuffer(b, np.uint8), bitorder="little").reshape(-1, d).astype(np.int64) @ (1 << np.arange(d))


def times(a, b):
    a0, a1, b0, b1 = a[..., 0::2], a[..., 1::2], b[..., 0::2], b[..., 1::2]
    low, high = (a0 * b0 + a1 * b1 % Q * GAMMA) % Q, (a0 * b1 + a1 * b0) % Q
    return np.stack([low, high], -1).reshape(low.shape[:-1] + (256,))


def matrix(rho):
    def entry(i, j):
        v = decode(hashlib.shake_128(rho + bytes([j, i])).digest(840), 12)
        return v[v < Q][:256]
    return np.array([[entry(i, j) for j in range(4)] for i in range(4)])


def shared_key(s, ek, ct):
    u = (decode(ct[:1408], 11) * Q + 1024 >> 11).reshape(4, 256)
    v = decode(ct[1408:], 5) * Q + 16 >> 5
    w = (v - intt(times(ntt(s), ntt(u)).sum(0))) % Q
    m = encode((4 * w + Q) // (2 * Q) % 2, 1)
    return hashlib.sha3_512(m + hashlib.sha3_256(ek).digest()).digest()[:32]


pack = lambda s: np.append(s + 2, 0).reshape(TAIL, 5) @ FIVES % Q
unpack = lambda y: ((y[:, None] // FIVES % 5).reshape(-1)[:1024] - 2).reshape(4, 256)


def reader(y, A, ek, ct):
    """Step 3 of Decrypt, and then the shared key. None is no verdict."""
    if y.max() >= 3125 or y[-1] >= 625:
        return None
    s = unpack(y)
    e = centre(intt(decode(ek[:-32], 12).reshape(4, 256) - times(A, ntt(s)).sum(1)))
    return shared_key(s, ek, ct) if np.abs(e).max() <= 2 else None


def shift(log, own, f, rows):
    """The cheaters' slices. They read the honest slices on the log and their own true ones."""
    first = list(log)[: 2 * f]
    true = {k: at(0, dict(list({h: s[k] for h, s in (log | own).items()}.items())[: 2 * f + 1])) for k in own[min(own)]}
    squares = {x: at(x, dict(list(true.items())[: f + 1])) for x in rows}
    wanted = {x: y * INVERSE[9] % Q for x, y in squares.items()}
    out = {c: {} for c in own}
    for k in true:
        step = {0: (at(k, wanted) - true[k]) % Q} | {h: 0 for h in first}
        for c in own:
            out[c][k] = (own[c][k] + at(c, step)) % Q
    return out


def run(n, active, cheaters, rng):
    f, A = (n - 1) // 3, range(1, active + 1)
    rows, width = range(-1, -f - 2, -1), -(-VALUES // (f + 1))
    a = share(rng.integers(0, Q, VALUES), f, A, rng)
    zero = share(np.zeros(VALUES, dtype=np.int64), 2 * f, A, rng)
    tail = share(rng.integers(0, Q, TAIL), f, A, rng)
    # Step 5: the slices of a^2 + zeta.
    cut = lambda v: dict(zip(rows, np.append(v, np.zeros(width * (f + 1) - VALUES, dtype=np.int64)).reshape(f + 1, width)))
    slices = {h: {k: at(k, cut((a[h] * a[h] + zero[h]) % Q)) for k in A} for h in A}
    log = {h: slices[h] for h in A if h not in cheaters}
    if cheaters:
        log |= shift(log, {c: slices[c] for c in cheaters}, f, rows)
    # Step 6: the test at degree 2f, and the decoding at degree f.
    posts = {k: fit({h: log[h][k] for h in A}, 2 * f) for k in A}
    failed = [k for k in A if posts[k] is None and k not in cheaters]
    if failed:
        return f"{len(failed)} honest parties post fail"
    assert fit(posts, f) is not None and active >= n - f
    squares = np.concatenate([at(x, dict(list(posts.items())[: f + 1])) for x in rows])[:VALUES]
    keep = np.flatnonzero(squares)[:8192]
    assert len(keep) == 8192 and ROOT[squares[keep]].all()
    # Steps 8 and 9: the secret in shares, and the opened key and offset.
    rho = rng.bytes(32)
    M = matrix(rho)
    sign = {h: a[h][keep] * INVERSE[ROOT[squares[keep]]] % Q for h in A}
    se = {h: (sign[h].reshape(-1, 4).sum(1) * INVERSE[2] % Q).reshape(2, 4, 256) for h in A}
    t = fit({h: (times(M, ntt(se[h][0])).sum(1) + ntt(se[h][1])) % Q for h in A}, f)
    off = fit({h: (pack(se[h][0].reshape(-1)) - tail[h]) % Q for h in A}, f)
    ek = encode(t, 12) + rho
    key, ct = mlkem.MLKEM1024PublicKey.from_public_bytes(ek).encapsulate()
    y = (off + fit(tail, f)) % Q  # the view opens
    got = reader(y, M, ek, ct)
    signs = sorted(set(centre(fit(sign, f)).tolist()))  # for the judge alone
    text = f"every test passes, signs {signs}, a reader {'has no verdict' if got is None else 'decrypts' if got == key else 'errs'}"
    if cheaters:
        twos = pack(np.zeros(1024, dtype=np.int64))
        undo = lambda k: ((y - twos) * INVERSE[k] + twos) % Q
        tried = [k for k in range(1, 1665) if undo(k).max() < 3125 and undo(k)[-1] < 625]
        text += f", the cheaters decrypt: {shared_key(3 * unpack(undo(3)), ek, ct) == key}"
        text += f", an outsider too: {any(shared_key(k * unpack(undo(k)), ek, ct) == key for k in tried)}"
    return text


rng = np.random.default_rng(9)
for n, active, cheaters in ((4, 4, []), (4, 3, [1]), (4, 4, [1]), (7, 5, [1]), (7, 6, [1, 2]), (7, 6, [1]), (7, 7, [1, 2])):
    f = (n - 1) // 3
    premise = "holds" if n - active + len(cheaters) <= f else "is left out"
    print(f"N = {n}, f = {f}, {active} active, {len(cheaters)} cheating, the premise {premise}: {run(n, active, cheaters, rng)}")
