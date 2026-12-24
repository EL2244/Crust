"""Whiteout: a repeated draw, and a ledger that rolls back.

Run: python3 randomness-whiteout.py
Models: responses X^e y + L c F(i) under zero-sum masks that hash a pair seed and the session, at the widths of the
wide set, for 3 of 5. Challenges and rotations are drawn at random, and commitments, approvals and steering are left out.
The stock verifier checks each forgery. The counts at the end use the formulas of the specification.
The events model a copy, or a repeat on a disk that was rolled back. Mend for a plain repeat, as the specification has
it: a count that reaches the disk enters the hash of the nonce, so the nonce is new.
"""
from _mldsa65 import *

T = 3


def mono(e):
    p = np.zeros(N, dtype=np.int64)
    p[e % N] = 1 if e < N else -1
    return p


def mask(seed, session):
    return np.random.default_rng(list(shake256(seed + session, 32))).integers(0, Q, (L, N))


def eliminate(rows, sums):
    """The last unknown of the linear system at each root."""
    rows, sums, x = np.array(rows), np.array(sums), np.zeros((L, N), dtype=np.int64)
    for k in range(N):
        for p in range(L):
            got, _ = solve(rows[:, :, k], sums[:, p, k])
            x[p, k] = 0 if got is None else got[-1]
    return intt(x)


def play(seed, corrupt, hit, uses, mend=False, keyed=True):
    """Signers 1 to 3. 'hit' repeat their draw in every session, and the others that are honest draw afresh.
    The adversary reads all responses, and knows the nonces and pair seeds of the corrupt signers.
    Gives whether the sums show the key, and whether the responses of signer 1 show its share."""
    rng = np.random.default_rng(seed)
    wide = lambda width, rows: np.rint(rng.normal(0, width, (rows, N))).astype(np.int64)
    key = Key(rng, wide(64, L), wide(8, K))
    co = [key.s1 % Q] + [rng.integers(0, Q, (L, N)) for _ in range(T - 1)]
    F = {i: sum(c * i ** k for k, c in enumerate(co)) % Q for i in (1, 2, 3)}
    w = dict(zip((1, 2, 3), lagrange([1, 2, 3], 0)))
    pair = {(i, j): rng.bytes(32) for i in F for j in F if i < j}
    draw = lambda: wide(124000 / T ** 0.5, L)
    kept = {i: draw() for i in hit}
    rows, sums, own_rows, own = [], [], [], []
    for _ in range(uses):
        ct, e = rng.bytes(48), {i: int(rng.integers(512)) for i in F}
        c, m = sample_in_ball(ct), {ij: mask(s, ct if keyed else b"") for ij, s in pair.items()}
        y = {i: kept[i] if i in hit and not mend else draw() for i in F}
        z = {i: mul(mono(e[i]), y[i]) + mul(c, w[i] * F[i] % Q) + sum(m[i, j] if j > i else -m[j, i] for j in F if j != i) for i in F}
        rows.append([ntt(mono(e[i])) for i in hit] + [ntt(c)])
        sums.append(ntt(sum(z.values()) - sum(mul(mono(e[i]), y[i]) for i in corrupt)))
        unknown = [np.ones(N, dtype=np.int64)] if len(corrupt) < 2 else []  # a mask toward an honest signer, guessed to repeat
        own_rows.append(unknown + [ntt(mono(e[1])), ntt(c) * w[1] % Q])
        own.append(ntt(z[1] - sum(m[1, j] for j in corrupt)))
    s1 = centre(eliminate(rows, sums))
    return bool((s1 == key.s1).all()) and forges(key.pk, s1, rng), bool((eliminate(own_rows, own) == F[1]).all())


for seed in (1, 2):
    report("event", f"two corrupt, one repeats, two uses, seed {seed}", play(seed, [2, 3], [1], 2)[0])
    report("event", f"none corrupt, all three repeat, four uses, seed {seed}", play(seed, [], [1, 2, 3], 4)[0])
key, share = play(1, [3], [1], 4)
report("control", "one corrupt, one repeats, one good, four uses: the key from the sums", key)
report("control", "the same: the share of signer 1 from its own responses", share)
report("event", "the same with masks that leave out the session: the share of signer 1", play(1, [3], [1], 4, keyed=False)[1])
report("mend", "two corrupt, counter in the nonce, two uses", any(play(1, [2, 3], [1], 2, mend=True)))

print("T of N | sessions that one ledger allows | sessions for least squares on s2 | ledgers")
for t, n in [(3, 5), (17, 25), (67, 100)]:
    v1, v2, budget, f = 124000 ** 2, 24500 ** 2, 5900000, t - 1
    dropped = max(b for b in range(13) if 100 * t * (4 ** b // 12) <= 2 * v2)
    hide1, hide2 = (v1 - 49 * 64 ** 2) // t, (v2 - 49 * 64) // t - 4 ** dropped // 12
    dilution = max(-(-1024 * v1 // (hide1 - 9)), -(-1024 * v2 // (hide2 - 9)))
    allowance = (49 * budget - 9 * 392 * n * 3 // 2) // (n - f)
    sessions = allowance * 2 ** 24 / (64 * 256 * 49 * dilution)  # at the mean of the spectrum, an upper count
    need = (hide2 + 4 ** dropped // 12) / (49 * 0.14 ** 2)  # error 0.14 on each coefficient
    print(f"{t} of {n} | {sessions:,.0f} | 2^{np.log2(need):.1f} | {need / sessions:,.0f}")
