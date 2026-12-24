"""A public carry in a sum of pieces gives the key (proofs/short-kills.md, section 1).

Run: python3 attacks-short-kills-carry.py          (some minutes on four cores)
Steps. Each of 17 signers enters a piece, uniform modulo the width 2^20. The sum is reduced modulo the width, its carry
opens, and the rest, moved by 2^19 - 1, is the nonce y, uniform on the standard's box. The standard's tests run in secret.
Move. The 16 cheaters enter pieces that sum to 2^19 - 1, so the carry tells whether y < 0. Where z is near zero, this is
an inequality on (c s1)_i = z_i - y_i. They fit s1 to these inequalities by a logistic loss of falling scale and round.
Real: stock ML-DSA-65 signatures, of which one in 16,384 goes to a stock verifier; a found key must equal s1 and sign a
fresh message for it. Ideal: the joint computation. Control: the test also refuses a z within beta of the threshold, as at any other edge,
which is played by leaving out the signatures that it refuses. Each signer
may be the honest one, so the test has to clear one such edge for each signer, and the last lines give the price.
"""
from multiprocessing import Pool

from _joint_signer import *
from _joint_signer import _shake256

WIDTH, REACH, CHUNK, CHUNKS = 2 * GAMMA1, 2 * BETA, 1 << 14, 48


@njit(cache=True)
def sign_many(A, s1, s2, t0, tr, seed, count, own):
    """For each place with |z| up to REACH: polynomial, place, z, carry, whether the control's test refuses, and the hash."""
    np.random.seed(seed)
    rows, hashes, n, data = np.empty((2 * count, 5), np.int64), np.empty((2 * count, 48), np.uint8), 0, np.zeros(74, np.uint8)
    data[:64] = tr
    kept = 0
    for i in range(count):
        for b in range(4):
            data[66 + b], data[70 + b] = i >> 8 * b & 255, seed >> 8 * b & 255
        mu, passed = _shake256(data, 64), False
        while not passed:
            total = np.random.randint(0, WIDTH, (L, N)) + own
            carry = total // WIDTH
            passed, ct, c, z, h = attempt(A, s1, s2, t0, mu, total - carry * WIDTH - (GAMMA1 - 1), GAMMA1 - BETA)
        near = np.abs(z).min() <= BETA  # from here on only what is published
        kept += not near
        for p in range(L):
            for j in range(N):
                if abs(z[p, j]) <= REACH:
                    rows[n], hashes[n] = np.array([p, j, z[p, j], carry[p, j], near]), ct
                    n += 1
    return rows[:n], hashes[:n], kept, data[66:], ct, z, h


@njit(cache=True)
def rows_of(hashes, places):
    """Row i gives coefficient places[i] of c times a polynomial."""
    out = np.empty((len(places), N), np.float32)
    for i in range(len(places)):
        c = ball(hashes[i])
        for k in range(N):
            out[i, k] = c[places[i] - k] if k <= places[i] else -c[N + places[i] - k]
    return out


rng = np.random.default_rng(1)
joint = Joint(rng)
tr = np.frombuffer(shake256(joint.pk, 64), dtype=np.uint8)


def job(seed, count=CHUNK):
    k = joint.key
    rows, hashes, kept, m, ct, z, h = sign_many(k.A, k.s1, k.s2, k.t0, tr, seed, count, GAMMA1 - 1)
    assert openssl_accepts(joint.pk, m.tobytes(), sig_encode(ct.tobytes(), z, h))
    return rows, hashes, kept


def fit(args):
    """s with side (z + 1/2 - <a, s>) > 0 on all rows, as near the middle as the loss puts it."""
    rows, hashes = args
    a, x, side, s = rows_of(hashes, rows[:, 1]), rows[:, 2] + 0.5, 1 - 2. * rows[:, 3], np.zeros(N)
    for scale in (16, 8, 4, 2, 1.2, 0.8):
        for _ in range(5):
            margin = side * (x - a @ s.astype(np.float32)) / scale
            use = margin < 12
            wrong = 1 / (1 + np.exp(np.minimum(margin[use], 50)))
            b = a[use] * np.sqrt(wrong * (1 - wrong) + 1e-4)[:, None].astype(np.float32)
            s -= np.linalg.solve((b.T @ b) / scale ** 2 + np.eye(N) * 0.003, a[use].T @ (side[use] * wrong).astype(np.float32) / scale + 0.003 * s)
    return np.rint(s).astype(np.int64)


def solve_all(pool, chunks, reach, eroded):
    rows, hashes = (np.concatenate([c[i] for c in chunks]) for i in (0, 1))
    use = (np.abs(rows[:, 2]) <= reach) & (rows[:, 4] == 0 if eroded else True)
    telling = (use & ((rows[:, 2] < 0) != (rows[:, 3] == 1))).sum()
    return use.sum(), telling, np.array(pool.map(fit, [(rows[use & (rows[:, 0] == p)], hashes[use & (rows[:, 0] == p)]) for p in range(L)]))


job(0, 1)
with Pool(4) as pool:
    chunks = pool.map(job, range(CHUNKS), 1)
    for count in (CHUNKS // 4, CHUNKS // 2, CHUNKS * 5 // 8, CHUNKS):
        used, telling, guess = solve_all(pool, chunks[:count], 90, False)
        print(f"{count * CHUNK:,} signatures: {used:,} places with |z| up to 90, {telling:,} where the carry differs from the sign of z; {'some coefficients are wrong' if (guess != joint.key.s1).any() else 'all coefficients are right'}")
        if count == CHUNKS * 5 // 8:
            report("event", f"public carry: s1 from {count * CHUNK:,} signatures", found(joint, guess, rng))
    used, telling, guess = solve_all(pool, chunks, REACH, True)
    kept = sum(c[2] for c in chunks)
    report("control", f"the edge cleared, {kept:,} signatures: the carry differs from the sign of z at {telling} of {used:,} places", found(joint, guess, rng))
print(f"one more edge keeps {kept / (CHUNKS * CHUNK):.3f} of the passes, and 17 keep {(kept / (CHUNKS * CHUNK)) ** 17:.1e}")
