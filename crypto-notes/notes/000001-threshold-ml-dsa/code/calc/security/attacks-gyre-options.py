"""Options of Gyre with a coordinator at the sizes of ML-DSA-65: moves of Table D in proofs/gyre.md, section 10, and of B.9 in specs/gyre.md.

Run: python3 attacks-gyre-options.py
Models: members hold Shamir points modulo q and send whole vectors to the coordinator, which is the adversary beside the
corrupt members. Dealt zeros have real rows, sums over the field of q^16 and extraction. The prepared attempt, the
dealing of the tape and tags are ideal: a member counts a tag if its sender is corrupt or holds the same digest.
variants/gyre_options_inputs.py plays these rules on messages, at a small size.
The judge compares s1 with the key, and the package cryptography verifies a forgery.
"""
from pathlib import Path

from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PrivateKey, MLDSA65PublicKey

from _gyre_model import *
from _linear_mod_q import invert, solve_all, times, without


def wins(key, s1, rng):
    if s1 is None or not (centre(s1) == key.s1).all():
        return False
    message, sig = b"never approved", None
    while not sig:
        y = rng.integers(-GAMMA1 + 1, GAMMA1 + 1, (L, N)) // 2
        w1 = high(apply(key.A, y))
        ct, c = challenge(message_hash(key.pk, message), w1)
        sig = finish(key.A, key.t1, w1, ct, c, y + zmul(c, centre(s1)))
    try:
        return MLDSA65PublicKey.from_public_bytes(key.pk).verify(sig, message) is None
    except InvalidSignature:
        return False


def share(v, f, points, rng):
    co = [v % Q] + [rng.integers(0, Q, v.shape) for _ in range(f)]
    return {x: sum(pow(x, d, Q) * co[d] % Q for d in range(f + 1)) % Q for x in points}


def senders(held, corrupt, T, echo):
    """The members whose vectors leave. With the echo a member needs T tags on the digest of what it holds."""
    same = lambda i, j: shake256(pack(held[i] % Q, 23), 64) == shake256(pack(held[j] % Q, 23), 64)
    return [j for j in held if not echo or sum(i in corrupt or same(i, j) for i in held) >= T]


def off(sent, l, f):
    """How far the vector of member l lies from the polynomials through f + 1 others."""
    rest = [j for j in sent if j != l][:f + 1]
    return (sent[l] - interpolate(rest, [sent[j] for j in rest], l)) % Q if l in sent else None


def unmix(D, e):
    """s with D s = e, for a 6 by 5 matrix D in the transformed domain. None if the rows disagree."""
    W = np.concatenate([D % Q, ntt(e)[:, None]], 1)
    for c in range(L):
        if not W[c, c].all():
            return None
        W[c] = W[c] * inverse(W[c, c]) % Q
        W = np.array([r if i == c else (r - r[c] * W[c]) % Q for i, r in enumerate(W)])
    return None if W[L, L].any() else intt(W[:L, L])


def response(key, X, ch, s):
    """A member's points of psi and psi' (step 2 of A.7), from its points X of xi and x."""
    return (X + np.r_[8 * mul(ch, s), -16 * mul(ch, key.t - apply(key.A, s))]) % Q


def behind(key, e):
    """The point of s1 behind an error e in psi and psi'. For c' - c = d, twice A times the first part less the second is 16 d t, so d needs no guess."""
    d = divide((2 * apply(key.A, e[:L]) - e[L:])[0], 16 * key.t[0])
    return None if d is None else divide(e[:L], 8 * d)


def wrong_c(fault, echo, rng):
    """3 of 4. Member 1 flips one sign of c, or takes another challenge. The adversary is told neither."""
    key = Key(rng)
    a = Attempt(key, rng)
    c = a.run(b"approved")[0]
    S, X, used = share(key.s1, 1, (1, 2, 3, 4), rng), share(np.r_[a.xi, a.x], 1, (1, 2, 3, 4), rng), {j: c.copy() for j in (1, 2, 3, 4)}
    if fault == "sign":
        used[1][rng.choice(np.flatnonzero(c))] *= -1
    else:
        used[1] = sample_in_ball(rng.bytes(48))
    e = off({j: response(key, X[j], used[j], S[j]) for j in senders(used, (4,), 3, echo)}, 1, 1)
    return e is not None and wins(key, interpolate([1, 4], [behind(key, e) % Q, S[4]], 0), rng)


def flip(rho, bit):
    return (int.from_bytes(rho, "little") ^ 1 << bit).to_bytes(32, "little")


def wrong_matrix(fault, echo, rng):
    """Key generation at 3 of 4. Member 1 expands A from rho with one bit flipped, and the adversary tries the 256 bits. Or it holds one wrong entry, and the play counts the values of the error that are not 0 in the transformed domain."""
    key = Key(rng)
    S, S2, used = share(key.s1, 1, (1, 2, 3, 4), rng), share(key.s2, 1, (1, 2, 3, 4), rng), {j: key.A.copy() for j in (1, 2, 3, 4)}
    if fault == "seed":
        used[1] = expand_a(flip(key.rho, int(rng.integers(256))))
    else:
        used[1][2, 3, 100] ^= 1
    e = off({j: (apply(used[j], S[j]) + S2[j]) % Q for j in senders(used, (4,), 3, echo)}, 1, 1)
    if fault == "entry":
        return np.count_nonzero(ntt(e))
    for bit in range(256) if e is not None else ():
        mine = unmix(expand_a(flip(key.rho, bit)) - key.A, e)
        if mine is not None:
            return wins(key, interpolate([1, 4], [mine, S[4]], 0), rng)
    return False


def powers(gamma, count):
    """gamma^1 to gamma^count in F_q[X]/(X^16 - 10), as columns."""
    step = np.array([np.r_[10 * gamma[16 - i:] % Q, gamma[:16 - i]] for i in range(16)]).T
    out = [gamma]
    for _ in range(count - 1):
        out.append(step @ out[-1] % Q)
    return np.array(out).T


def zero_batch(key, S, T, f, corrupt, l, mask, rng):
    """One batch of T dealers with a dealt zero, in which member l takes a wrong challenge.
    Gives equations B x = y on the share of l, from its vector, the headers and the dealings of corrupt members."""
    P, rows, out = list(range(1, T + 1)), -(-L * N // (T - f)), T - f
    V = np.array([[pow(i, g, Q) for i in P] for g in range(out)])
    near = [l] + [j for j in P if j != l][:f + 1]
    points, header, gamma = {}, {}, {}
    for i in P:
        co = rng.integers(0, Q, (f, rows + 16))
        at = lambda x: sum(pow(x, d + 1, Q) * co[d] % Q for d in range(f)) % Q
        gamma[i] = powers(rng.integers(0, Q, 16), rows)
        header[i] = {x: ((gamma[i] * at(x)[:rows] % Q).sum(1) + mask * at(x)[rows:]) % Q for x in [P[(i + k) % T] for k in range(f)]}
        points[i] = {x: at(x)[:rows] for x in near}
    extract = lambda x, who: (sum(V[:, i - 1] * points[i][x][:, None] % Q for i in who) % Q).reshape(-1)[:L * N].reshape(L, N)
    a = Attempt(key, rng)
    c, wrong = a.run(b"approved")[0], sample_in_ball(rng.bytes(48))
    X = share(np.r_[a.xi, a.x], f, near, rng)
    seen = behind(key, off({j: response(key, X[j], wrong if j == l else c, S[j] + extract(j, P)) for j in near}, l, f))
    if seen is None:
        return np.zeros((0, L * N), np.int64), np.zeros(0, np.int64)

    # The adversary. A sum of header values counts if it reads the honest rows only through the extracted values, and reads no honest mask.
    honest = [i for i in P if i not in corrupt]
    seen = (seen - extract(l, corrupt)).reshape(-1) % Q
    sums = np.concatenate([interpolate([0, *header[i]], [0, *header[i].values()], l) for i in honest])
    weight = [pow(int(np.prod([i - k for k in honest if k != i], dtype=object)) % Q, -1, Q) for i in honest]
    used = [min(out, L * N - t * out) for t in range(rows)]
    hidden = [(t, e) for t in range(rows) for e in range(len(honest) - used[t])]
    C = np.concatenate([np.array([gamma[i][:, t] * (w * pow(i, e, Q) % Q) % Q for t, e in hidden]).T for i, w in zip(honest, weight)])
    C = np.c_[C, np.eye(len(C), dtype=np.int64)[:, :mask * len(C)]]
    A = without(np.c_[C, np.eye(len(C), dtype=np.int64)], C.shape[1])
    u = np.stack([times(A[:, 16 * k:16 * k + 16], gamma[i]) for k, i in enumerate(honest[:out])], 2)
    B = times(u.reshape(-1, out), invert(V[:, [i - 1 for i in honest[:out]]])).reshape(len(A), rows * out)[:, :L * N]
    dot = lambda M, v: (M * v % Q).sum(1) % Q
    return B, (dot(B, seen) - dot(A, sums)) % Q


def zero_mask(n, T, f, mask, rng):
    """f - 1 corrupt members, and faults at two honest ones, one in each batch. Gives the verdict, the equations of a batch and the batches."""
    key, corrupt = Key(rng), list(range(T - f + 2, T + 1))
    S, found, batches = share(key.s1, f, range(1, n + 1), rng), {}, 0
    for l in (1, 2):
        B, y = zero_batch(key, S, T, f, corrupt, l, mask, rng)
        each, batches = len(y), batches + 1
        while each and len(y) < L * N:
            more, batches = zero_batch(key, S, T, f, corrupt, l, mask, rng), batches + 1
            B, y = np.concatenate([B, more[0]]), np.concatenate([y, more[1]])
        if not each:
            return False, 0, batches
        found[l] = solve_all(B, y[:, None]).reshape(L, N)
    return wins(key, interpolate([1, 2, *corrupt], [found[1], found[2], *[S[j] for j in corrupt]], 0), rng), each, batches


def flipped_bits(flip_, rng):
    """Import at 3 of 4. The members take d with all bits of s2 flipped, and open A s1 + s2 from their points."""
    key = Key(rng)
    v = np.concatenate([key.s1, key.s2]) + 4
    top = (v == 8).astype(np.int64)
    b, r = np.array([(v - top) & 1, (v - top) >> 1 & 1, (v - top) >> 2, top]), rng.integers(0, 2, (4, L + K, N))
    d, R = b ^ r, share(r, 1, (1, 2), rng)
    d[:, L:] ^= flip_
    value = lambda x: (x[0] + 2 * x[1] + 4 * x[2] + x[3] - 4) % Q
    points = [value(d + (1 - 2 * d) * R[j]) for j in (1, 2)]
    opened = interpolate([1, 2], [(apply(key.A, x[:L]) + x[L:]) % Q for x in points], 0)
    return wins(key, unmix(key.A, (opened + key.t) * pow(2, -1, Q) % Q), rng)


def stock_key(seed):
    """ML-DSA.KeyGen_internal (Algorithms 6 and 33): the key and K."""
    x = shake256(seed + bytes([K, L]), 128)
    nibbles = lambda b: np.stack([b & 15, b >> 4], 1).reshape(-1)
    s = [nibbles(np.frombuffer(shake256(x[32:96] + bytes([r, 0]), 544), np.uint8).astype(np.int64)) for r in range(L + K)]
    s = np.array([ETA - z[z < 9][:N] for z in s])

    class Seeded:
        bytes = staticmethod(lambda n: x[:32])
    return Key(Seeded, s[:L], s[L:]), x[96:]


def expand_mask(k, rnd, mu, count):
    """The nonce of pass number count (Algorithms 7 and 34)."""
    seed = shake256(k + rnd + mu, 64)
    return GAMMA1 - np.array([unpack(shake256(seed + (L * count + r).to_bytes(2, "little"), 640), 20) for r in range(L)])


def with_k(hedged, rng):
    """The holder's K and one stock signature. The deterministic one is a test case of common/mldsa."""
    lines = [x.split() for x in (Path(__file__).resolve().parents[2] / "common/mldsa/vectors/cases.txt").read_text().splitlines()]
    case = next(x for x in lines if x[:3] == ["sign", "65", "wycheproof-seed-1"])
    seed, message = bytes.fromhex(next(x[2] for x in lines if x[:2] == ["key", case[3][3:]])), bytes.fromhex(case[5])
    key, k = stock_key(seed)
    assert key.pk == MLDSA65PrivateKey.from_seed_bytes(seed).public_key().public_bytes_raw()
    mu, rnd = message_hash(key.pk, message), rng.bytes(32) if hedged else bytes(32)
    sig = next(x for x in (stock_attempt(key, mu, expand_mask(k, rnd, mu, i)) for i in itertools.count()) if x)
    assert hedged or "#" + hashlib.sha3_256(sig).hexdigest() == case[7]
    ct, z, _ = sig_decode(sig)
    for i in range(814):
        gap = z - expand_mask(k, bytes(32), mu, i)
        if np.abs(gap).max() <= BETA:
            return wins(key, divide(gap, sample_in_ball(ct)), rng)
    return False


R = lambda: np.random.default_rng(1)
for fault, text in (("sign", "one sign of c flipped"), ("other", "another challenge")):
    report("event", f"3 of 4, {text} at one member, no echo on c", wrong_c(fault, False, R()))
    report("mend", "the same with the echo on c", wrong_c(fault, True, R()))
report("event", "3 of 4, key generation, one bit of rho flipped at one member, no echo on the matrix", wrong_matrix("seed", False, R()))
report("mend", "the same with the echo on the matrix", wrong_matrix("seed", True, R()))
print(f"count   | one wrong entry of A, no echo | the error shows {wrong_matrix('entry', False, R())} of the 1280 values of the share")
for n, T, f, mask, kind, wanted in ((7, 5, 2, 0, "control", 0), (25, 17, 8, 0, "event", 10), (25, 17, 8, 1, "mend", 0), (84, 82, 2, 0, "event", 1280), (84, 82, 2, 1, "mend", 0)):
    got, each, batches = zero_mask(n, T, f, mask, R())
    assert each == wanted
    report(kind, f"{T} of {n}, f = {f}, {f - 1} corrupt, {-(-L * N // (T - f))} rows of zeros, sum {'under its' if mask else 'with no'} mask: {each} equations a batch on the share" + f", {batches} batches with a fault" * bool(each), got)
report("event", "import, d with all bits of s2 flipped", flipped_bits(1, R()))
report("control", "import, the true d", flipped_bits(0, R()))
report("event", "K and one deterministic stock signature", with_k(False, R()))
report("control", "K and one hedged stock signature", with_k(True, R()))
