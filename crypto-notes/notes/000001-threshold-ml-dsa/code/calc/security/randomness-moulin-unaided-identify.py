"""Unaided Moulin with identifiable abort: two ways in which a twin shows its stored share to the coordinator.

Run: python3 randomness-moulin-unaided-identify.py
Models: the commitments to stored shares at the printed sizes (degree 8,192, moduli 2^52 - 47 and P or q), for 3 of
5. Three parties are hit in turn beside good signers, nobody is corrupt, and three shares give the key.
Play 1 (a form whose last coin is not committed): a copy answers the last step of a call on the loading under two
coins, with one first move. Under the mend the call holds a hash of the coin, and the copy refuses another coin.
Play 2: the seed of the serving set is handed to the coordinator. It opens the sheet that holds the blind of each
claim, so a call on a passed attempt shows 128 equations modulo q in the 1,280 values of the share and its 21 masks.
The record lists 21 sums of share and masks, which saves one call. The control has another seed.
The steps are those of an audit in ideas/test-hidden/moulin-unaided-identify.md. Ideal: a dealer shares the key, uniform
weights stand for the places that read the share, and the other places, pads, echoes and signatures are left out.
"""
from _mldsa65 import *

P, PX, T, DEG = 240 * Q * 2 ** 13 + 1, 2 ** 52 - 47, 3, 8192


def uniform(rng, n, m):
    return np.array([int.from_bytes(rng.bytes(16), "little") % m for _ in range(n)], dtype=object)


def shares(secret, m, rng):
    co = [np.array(secret, dtype=object).reshape(-1)] + [uniform(rng, secret.size, m) for _ in range(T - 1)]
    return {i: sum(c * i ** k for k, c in enumerate(co)) % m for i in (1, 2, 3)}


def times_short(a, s):
    """a s in Z[Y]/(Y^8192 + 1) for a >= 0 below 2^100 and s in [-4, 4]."""
    big = lambda v: int.from_bytes(b"".join(int(x).to_bytes(16, "little") for x in v), "little")
    f = (big(a) * big(s + 4)).to_bytes(32 * DEG, "little")
    f = np.array([int.from_bytes(f[i:i + 16], "little") for i in range(0, len(f), 16)], dtype=object)
    run = np.cumsum(a)
    return f[:DEG] - f[DEG:] - 4 * (2 * run - run[-1])


TWIST = np.exp(1j * np.pi * np.arange(128) / 128)[:, None]
parts = lambda v: np.asarray(v, dtype=float).reshape(128, 64)  # column k holds the part at Y^k
wave = lambda v: np.fft.fft(v * TWIST, axis=0)
back = lambda v: np.rint((np.fft.ifft(v, axis=0) / TWIST).real).astype(np.int64).reshape(-1)


signs = lambda co: np.append(1.0 - 2 * unpack(co[:4], 1), np.zeros(96))[:, None]  # the challenge of a coin


def key_from(key, got, m, rng):
    s = sum(w * got[i] for w, i in zip(lagrange(list(got), 0, m), got)) % m
    s = [int(v) if v < m // 2 else int(v - m) for v in s[:L * N]]
    return max(map(abs, s)) <= ETA and forges(key.pk, np.array(s).reshape(L, N), rng)


def rewind(seed, two_coins, mend):
    rng = np.random.default_rng(seed)
    key = Key(rng)
    sh, a, got = shares(np.concatenate([key.s1, key.s2]), P, rng), uniform(rng, DEG, PX * P), {}
    for i in sh:
        cr, ce = rng.integers(-4, 5, DEG), rng.integers(-4, 5, DEG)
        line = (times_short(a, cr) + ce + np.append(sh[i], [0] * (DEG - len(sh[i])))) % P
        co1 = rng.bytes(64)
        co2, call = rng.bytes(64) if two_coins else co1, shake256(co1, 64) if mend else None
        mask = rng.integers(-2 ** 44, 2 ** 44, (2, DEG))

        def answer(co):  # step 4 of the call, at the party and at its copy
            if call and shake256(co, 64) != call:
                return None
            return [mask[k] + back(wave(signs(co)) * wave(parts(s))) for k, s in enumerate((cr, ce))]

        first, second, d = answer(co1), answer(co2), wave(signs(co1) - signs(co2))
        assert first is not None
        if second is None or np.abs(d).min() < 1e-9:
            return False
        guess = [back(wave(parts(x - y)) / d) for x, y in zip(first, second)]
        got[i] = ((line - times_short(a, np.clip(guess[0], -4, 4)) - guess[1]) % P)[:len(sh[i])]
    return key_from(key, got, P, rng)


ROOTS = np.array([pow(1753, 2 * (2 * k + 1), Q) for k in range(128)])
FWD = np.array([[pow(int(r), j, Q) for r in ROOTS] for j in range(128)])
BWD = np.array([[pow(int(r), -j, Q) * pow(128, -1, Q) % Q for j in range(128)] for r in ROOTS])
slots = lambda v: v % Q @ FWD % Q


lifted = lambda w: slots(np.concatenate([w[..., :1], -w[..., :0:-1]], -1))  # the weights of a part, as lift reads them


def by_slot(M, rhs):
    """The solutions of one square system for each of the 128 slots, as coefficients."""
    A, n = np.concatenate([M, rhs], 1).transpose(2, 0, 1).copy(), M.shape[1]
    for c in range(n):
        A[:, c] = A[:, c] * inverse(A[:, c, c])[:, None] % Q
        f = A[:, :, c].copy()
        f[:, c] = 0
        A = (A - f[:, :, None] * A[:, None, c]) % Q
    return A[:, :, n:].transpose(2, 1, 0) @ BWD % Q


def set_stream(seed, a):
    """What the seed of a set gives for one line: the line less its values, and uniform values for 64 claim parts."""
    draw = np.random.default_rng(list(seed))
    cr, ce = draw.integers(-4, 5, DEG), draw.integers(-4, 5, DEG)
    return ((times_short(a, cr) + ce) % Q).astype(np.int64).reshape(128, 64).T, draw.integers(0, Q, (64, 128))


def claims(seed, calls, known, record):
    rng = np.random.default_rng(seed)
    key = Key(rng)
    sq, a, cw, got = shares(key.s1, Q, rng), uniform(rng, DEG, PX * Q), rng.integers(-128, 128, (21, L * N)), {}
    for i in sq:
        f, fb, serving = sq[i].astype(np.int64), rng.integers(0, Q, 21), rng.bytes(64)
        listed = (cw @ f + fb) % Q
        hide, gx = set_stream(serving, a)
        gx[:, 0] = rng.integers(0, Q, 64)  # the constant terms come from pair keys
        sheets = (hide + gx) % Q
        own, w = rng.integers(0, Q, (calls, 21)), np.zeros((calls, 11 * 128), dtype=np.int64)
        w[:, :L * N], w[:, L * N:L * N + 21] = (rng.integers(0, Q, (calls, L * N)) + own @ cw) % Q, own
        w, x = lifted(w.reshape(calls, 11, 128)), np.append(np.append(f, fb), np.zeros(107, dtype=np.int64))
        claim = ((w * slots(x.reshape(11, 128)) % Q).sum(1) + slots(gx[:calls])) % Q
        # The coordinator reads weights, sheets, claims and the record.
        rhs = (claim - slots((sheets - set_stream(serving if known else rng.bytes(64), a)[0])[:calls])) % Q
        if record:  # the share as a linear function of the 21 masks, and then the masks from the listed sums
            units = w[:10, 10][:, None] * slots(np.eye(21, 128, dtype=np.int64)) % Q
            F = by_slot(w[:10, :10], np.concatenate([rhs[:10, None], units], 1)).reshape(22, -1)
            masks = solve(np.eye(21, dtype=np.int64) - cw @ F[1:].T, listed - cw @ F[0])[0]
            got[i] = ((F[0] - (masks[:, None] * F[1:] % Q).sum(0)) % Q).astype(object)
        else:
            got[i] = by_slot(w[:11], rhs[:11, None]).reshape(-1)[:L * N].astype(object)
    return key_from(key, got, Q, rng)


for seed in (1, 2):
    report("event", f"one first move under two coins, seed {seed}", rewind(seed, True, False))
report("control", "the same coin twice", rewind(1, False, False))
report("mend", "the coin is committed in the call", rewind(1, True, True))
for seed in (1, 2):
    report("event", f"serving seed known, 11 calls, seed {seed}", claims(seed, 11, True, False))
    report("event", f"serving seed known, 10 calls and the sums in the record, seed {seed}", claims(seed, 10, True, True))
report("control", "another seed, 11 calls", claims(1, 11, False, False))
report("control", "another seed, 10 calls and the sums in the record", claims(1, 10, False, True))
