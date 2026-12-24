"""A linear image that is shorter than the responses leaves the verifier nothing to test, so anyone forges.

Run: python3 attacks-summed-responses-unchecked.py
Models: "Summing responses under different matrices" in ideas/aggregate/obstacles.md,
with stock ML-DSA-65
keys. An aggregate holds each w1 and an image v of r polynomials, the sum of R_i z_i + S_i u_i, where
u_i = A_i z_i - c_i t1_i 2^d - 2 gamma2 w1_i. A hash of keys, message and all w1 gives R_i and S_i, with signed monomials
as entries. The verifier bounds the length of v by 1.1 times that of a true image, and in each of the 256 coordinates
it tests all rows H that cancel the columns R_i + S_i A_i: H v = - H (sum of S_i (c_i t1_i 2^d + 2 gamma2 w1_i)).
Three keys on their own matrices have responses of 15 polynomials, and leave r - 15 rows in each coordinate.
Moves, on a message that no honest key signed:
  drawn     With no key, draw each w1, and form v from short z_i and u_i that are drawn apart. It needs no row.
  solved    With no key, draw each w1, set v to zero but for one polynomial for each row, and solve the rows. The
            solved polynomials are uniform, so it needs a bound that has room for them.
  left out  R_3 and S_3 are zero, so no row reads signer 3. The holder of the other two keys signs, and draws w1_3.
Keys on one shared matrix, under one signed monomial each, give six rows on 11 polynomials for any count of signers.
There the first two moves fail until the sum of the responses wraps modulo q.
The count of rows also shows the note's claim: wherever a row exists on own matrices, the columns have full rank, so
v fixes the responses that it reads. A control shows only that these moves fail.
Ideal: the hash that gives R_i and S_i. True signatures pass the verifier of the package cryptography.
"""
import numpy as np

from _stock65 import *


def sign(key, rng, message):
    while True:
        sig = stock_attempt(key, message_hash(key.pk, message), rng.integers(-GAMMA1 + 1, GAMMA1 + 1, (L, N)))
        if sig:
            assert verify(key.pk, message, sig)
            return sig


def matrices(pks, message, w1, r, form):
    """For each signer [R | S] in the transformed domain, of shape (r, 11, 256)."""
    rng = np.random.default_rng(list(shake256(b"".join(pks) + message + pack(w1, 4), 32)))
    out = np.zeros((len(pks), r, L + K, N), dtype=np.int64)
    for i in range(len(pks) - (form == "left out")):
        if form == "shared":
            out[i, range(r), range(r), rng.integers(N)] = rng.choice([1, -1])
        else:
            rows, cols = np.indices((r, L + K))
            out[i, rows, cols, rng.integers(N, size=rows.shape)] = rng.choice([1, -1], rows.shape)
    return ntt(out)


def public_parts(pks, message, w1):
    """A_i, and c_i t1_i 2^d + 2 gamma2 w1_i."""
    for pk, high_bits in zip(pks, w1):
        c = challenge(message_hash(pk, message), high_bits)[1]
        yield expand_a(pk[:32]), (mul(c, unpack(pk[32:], 10).reshape(K, N) << D) + 2 * GAMMA2 * high_bits) % Q


def image(M, parts):
    return centre(intt(sum((m * ntt(p)[None] % Q).sum(1) for m, p in zip(M, parts)) % Q))


def aggregate(pks, message, sigs, r, form, rng):
    """The true image of the given signatures. An entry with no signature gets a drawn w1 and zeros."""
    w1, z = rng.integers(0, 16, (len(pks), K, N)), np.zeros((len(pks), L, N), dtype=np.int64)
    for i, (pk, sig) in enumerate(zip(pks, sigs)):
        ct, z[i], h = sig_decode(sig)
        w1[i] = use_hint(h, apply(expand_a(pk[:32]), z[i]) - mul(sample_in_ball(ct), unpack(pk[32:], 10).reshape(K, N) << D))
    parts = [np.concatenate([x, apply(A, x) - known]) for x, (A, known) in zip(z, public_parts(pks, message, w1))]
    return w1, image(matrices(pks, message, w1, r, form), parts)


def cancelling_rows(M):
    """A basis of the rows H with H M = 0 modulo q."""
    rows, cols = M.shape
    T, at = np.concatenate([M % Q, np.eye(rows, dtype=np.int64)], 1), 0
    for c in range(cols):
        found = at + np.flatnonzero(T[at:, c])
        if len(found):
            T[[at, found[0]]] = T[[found[0], at]]
            T[at + 1:] = (T[at + 1:] - (T[at + 1:, c] * pow(int(T[at, c]), -1, Q) % Q)[:, None] * T[at]) % Q
            at += 1
    return T[at:, cols:]


def tests(pks, message, w1, r, form):
    """For each coordinate the rows H and the value that H v must take."""
    M, parts = matrices(pks, message, w1, r, form), list(public_parts(pks, message, w1))
    columns = np.concatenate([(m[:, :L] + (m[:, L:, None] * A[None] % Q).sum(1)) % Q for m, (A, _) in zip(M, parts)], 1)
    known = sum((m[:, L:] * ntt(k)[None] % Q).sum(1) for m, (_, k) in zip(M, parts)) % Q
    for x in range(N):
        H = cancelling_rows(columns[:, :, x])
        yield H, -(H * known[:, x] % Q).sum(1) % Q


def check(pks, message, w1, v, form):
    """Whether the aggregate passes, and the count of rows H over all coordinates."""
    read = len(pks) - (form == "left out")
    square = read * (L * GAMMA1**2 + K * GAMMA2**2) / 3 / (L + K if form == "shared" else 1)  # of a true entry, in the mean
    passes, count, hat = len(w1) == len(pks) and (v.astype(float)**2).mean() <= 1.21 * square, 0, ntt(v)
    for x, (H, value) in enumerate(tests(pks, message, w1, len(v), form)):
        passes, count = passes and ((H * hat[:, x] % Q).sum(1) % Q == value).all(), count + len(H)
    return passes, count


def drawn(pks, message, r, form, rng):
    w1 = rng.integers(0, 16, (len(pks), K, N))
    parts = [np.concatenate([rng.integers(-GAMMA1 + BETA + 1, GAMMA1 - BETA, (L, N)), rng.integers(-GAMMA2, GAMMA2, (K, N))]) for _ in pks]
    return w1, image(matrices(pks, message, w1, r, form), parts)


def solved(pks, message, r, form, rng):
    w1, hat = rng.integers(0, 16, (len(pks), K, N)), np.zeros((r, N), dtype=np.int64)
    for x, (H, value) in enumerate(tests(pks, message, w1, r, form)):
        hat[r - len(H):, x] = solve(H[:, r - len(H):], value)[0]
    return w1, centre(intt(hat))


CASES = (("own", 3, 5, "drawn solved"), ("own", 3, 15, "drawn solved"), ("own", 3, 16, "solved"), ("own", 3, 23, "solved"),
         ("own", 3, 25, ""), ("own", 3, 33, ""), ("left out", 3, 22, "left out"),
         ("shared", 3, 11, ""), ("shared", 40, 11, ""), ("shared", 67, 11, "solved"))
TRUE, FALSE = b"approved", b"never approved"
for seed, (form, signers, r, works) in enumerate(CASES):
    rng = np.random.default_rng(seed)
    keys = [Key(rng) for _ in range(signers)]
    for key in keys[1:] if form == "shared" else []:
        key.rho, key.A = keys[0].rho, keys[0].A
        key.t1, key.t0 = power2round(apply(key.A, key.s1) + key.s2)
        key.pk = key.rho + pack(key.t1, 10)
    pks = [key.pk for key in keys]
    passes, rows = check(pks, TRUE, *aggregate(pks, TRUE, [sign(key, rng, TRUE) for key in keys], r, form, rng), form)
    assert passes and rows == N * (K if form == "shared" else max(0, r - L * (signers - (form == "left out"))))
    print(f"honest  | {signers} keys, {form}, {r} polynomials for {L * signers}: accepted | rows in each coordinate: {rows // N}")
    if form == "left out":
        forged = aggregate(pks, FALSE, [sign(key, rng, FALSE) for key in keys[:2]], r, form, rng)
        report("event", "  left out, with two of the three keys", check(pks, FALSE, *forged, form)[0], ("forged", "refused"))
        forged = aggregate(pks, FALSE, [sign(key, rng, FALSE) for key in keys[:2]], 33, "own", rng)
        report("control", "  the same where all signers are read, on 33 polynomials", check(pks, FALSE, *forged, "own")[0], ("forged", "refused"))
    for move in (drawn, solved) if form != "left out" else ():
        kind = "event" if move.__name__ in works else "control"
        report(kind, f"  {move.__name__}, with no key", check(pks, FALSE, *move(pks, FALSE, r, form, rng), form)[0], ("forged", "refused"))
