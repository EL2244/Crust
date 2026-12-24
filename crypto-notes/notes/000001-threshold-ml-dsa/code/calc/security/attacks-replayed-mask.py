"""Gyre's import of a stock key: masked bits whose signature names no batch can be replayed into other batches.

Run: python3 attacks-replayed-mask.py

The steps are 2 to 4 of the import in specs/gyre.md, section B.9. A batch shares four random bits r for each
coefficient of the key. The holder signs d = b xor r for the bits b of its key, the members form shares of b from d,
and they open A s1 + s2 before they compare it with t.
Left out: the name of the batch under the holder's signature. The attack: the coordinator alone runs eight batches,
keeps each signed d, and hands the first one to the members of the seven others. These then hold b xor delta for a
known delta, and each opened vector gives 1,536 linear equations in b. The rule: the holder signs the name of the batch
with d, and a member tests the signature on the name of its own batch.
Real: key, matrix and sizes of ML-DSA-65, Shamir shares modulo q among four members at degree 1, the holder's ML-DSA-87
signature, and the verifier of the package cryptography as the judge. Ideal: a dealer makes the bits of a batch and
hands them to the holder, one random string stands for sid and V, and echo and opening carry no tags.
The attacker uses linear algebra alone, so the count of equations says when this method ends and not what is hidden.
"""
import numpy as np
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric import mldsa

from _mldsa65 import GAMMA1, K, L, N, Q, Key, apply, centre, challenge, expand_a, finish, high, interpolate, intt
from _mldsa65 import message_hash, unpack, zmul

WEIGHTS = np.array([1, 2, 4, 1])  # a + 4 = b0 + 2 b1 + 4 b2 + b3, and b3 = 1 only for a = 4
MEMBERS, BITS = (1, 2, 3, 4), 4 * (L + K) * N


def statement(named, name, rho, t, d):
    return (name if named else b"") + rho + t.tobytes() + d.astype(np.uint8).tobytes()


class Holder:
    def __init__(self, key, named, rng):
        self.key, self.named = key, named
        self.identity = mldsa.MLDSA87PrivateKey.from_seed_bytes(rng.bytes(32))

    def mask(self, name, r):
        """Step 3 at the holder: the masked bits and their signature."""
        w = np.concatenate([self.key.s1, self.key.s2]).reshape(-1) + 4
        top = (w == 8).astype(np.int64)
        w = w - top
        d = np.stack([w & 1, w >> 1 & 1, w >> 2 & 1, top], 1).reshape(-1) ^ r
        return d, self.identity.sign(statement(self.named, name, self.key.rho, self.key.t, d))


class Member:
    def __init__(self, name, points, rho, t, identity, named):
        self.name, self.points, self.rho, self.t, self.identity, self.named = name, points, rho, t, identity, named

    def take(self, d, signature):
        """Steps 3 and 4 at a member: its share of A s1 + s2, or None if it refuses d."""
        if self.points is None or len(d) != BITS or not np.isin(d, (0, 1)).all():
            return None
        try:
            self.identity.verify(signature, statement(self.named, self.name, self.rho, self.t, d))
        except InvalidSignature:
            return None
        b, self.points = (d + (1 - 2 * d) * self.points) % Q, None
        s = ((b.reshape(-1, 4) @ WEIGHTS - 4) % Q).reshape(L + K, N)
        return (apply(expand_a(self.rho), s[:L]) + s[L:]) % Q


def batch(holder, rng):
    """Step 2: the members with their points of fresh bits, and the holder's answer, which the coordinator relays."""
    name, r, slope = rng.bytes(64), rng.integers(0, 2, BITS), rng.integers(0, Q, BITS)
    public = (holder.key.rho, holder.key.t, holder.identity.public_key(), holder.named)
    return [Member(name, (r + j * slope) % Q, *public) for j in MEMBERS], holder.mask(name, r)


def opened(members, signed):
    shares = [m.take(*signed) for m in members]
    return None if any(x is None for x in shares) else interpolate(MEMBERS[:2], shares[:2], 0)


# The attacker. It reads rho, t, the signed values d and the opened vectors.
def echelon(M):
    """The reduced echelon form modulo q of a small matrix, and its pivot columns."""
    M, pivots = M % Q, []
    for c in range(M.shape[1]):
        top = len(pivots)
        rows = np.flatnonzero(M[top:, c])
        if len(rows):
            M[[top, top + rows[0]]] = M[[top + rows[0], top]]
            M[top] = M[top] * pow(int(M[top, c]), -1, Q) % Q
            factor = M[:, c].copy()
            factor[top] = 0
            M = (M - factor[:, None] * M[top]) % Q
            pivots.append(c)
        if len(pivots) == M.shape[0]:
            break
    return M, pivots


def product(a, b):
    """a b modulo q. Centred entries have 22 bits, so 256 terms stay exact in a double."""
    out = np.rint(centre(a).astype(float) @ centre(b).astype(float)).astype(np.int64)
    return out % Q


def solve(M, y, step=256):
    """The solution of the first rows of M x = y by elimination in blocks, if the spare rows agree."""
    n, A = M.shape[1], np.concatenate([M, y[:, None]], 1).astype(np.int32)
    for at in range(0, n, step):
        end = min(at + step, n)
        form, pivots = echelon(np.concatenate([A[at:end, at:end], np.eye(end - at, dtype=np.int64)], 1))
        if pivots != list(range(end - at)):
            return None
        A[at:end, end:] = product(form[:, end - at :], A[at:end, end:])
        for low in range(end, len(A), 1024):
            rows = slice(low, low + 1024)
            A[rows, end:] = (A[rows, end:] - product(A[rows, at:end], A[at:end, end:])) % Q
    if A[n:, -1].any():
        return None
    x = A[:n, -1].astype(np.int64)
    for at in reversed(range(0, n, step)):
        end = min(at + step, n)
        x[:at] = (x[:at] - product(A[:at, at:end], x[at:end, None])[:, 0]) % Q
    return x


def attack(rho, vectors, deltas, rng):
    """s1 from vectors A s1' + s2' on the bits b xor delta, with the counts of equations and of unknowns."""
    polys = intt(expand_a(rho))
    turn = lambda a: np.array([np.concatenate([-a[N - j :], a[: N - j]]) for j in range(N)]).T % Q  # column j is a X^j
    A = np.block([[turn(polys[i, j]) for j in range(L)] for i in range(K)])
    deltas = np.array(deltas).reshape(len(vectors), -1, 4)
    sign = (1 - 2 * deltas) * WEIGHTS  # b xor delta = delta + (1 - 2 delta) b
    known = deltas @ WEIGHTS - 4
    rhs = (np.array(vectors).reshape(len(vectors), -1) - known[:, L * N :] - (known[:, : L * N] @ A.T) % Q) % Q
    # The bits of one coefficient of s1 show only through the rows of their signs, so independent columns suffice.
    columns = [(j, c) for j in range(L * N) for c in echelon(sign[:, j].copy())[1]]
    owner = np.array([j for j, _ in columns])
    S = np.array([sign[:, j, c] for j, c in columns]).T % Q
    # Combinations of the vectors that clear the four bits of one coefficient of s2.
    rows = []
    for i in range(K * N):
        form, pivots = echelon(np.concatenate([sign[:, L * N + i], np.eye(len(vectors), dtype=np.int64)], 1))
        rows += [(i, form[r, 4:]) for r, c in enumerate(pivots) if c >= 4]
    counts = f"{len(rows)} equations, {len(columns)} unknowns"
    if len(rows) < len(columns):
        return None, counts
    pick = [rows[r] for r in rng.permutation(len(rows))[: len(columns) + 32]]
    M = np.empty((len(pick), len(columns)), dtype=np.int32)
    for at in range(0, len(pick), 512):
        part = pick[at : at + 512]
        M[at : at + 512] = product(np.array([n for _, n in part]), S) * A[[i for i, _ in part]][:, owner] % Q
    x = solve(M, np.array([(n * rhs[:, i] % Q).sum() % Q for i, n in pick]))
    if x is None:
        return None, counts
    s1 = np.full(L * N, -4, dtype=np.int64)
    np.add.at(s1, owner, S[0] * x % Q)  # the first vector is t, with delta = 0
    return centre(s1).reshape(L, N), counts


def signs(pk, s1, rng, message=b"never approved"):
    """The judge: s1 and the public key sign a fresh message for the stock verifier."""
    if s1 is None or np.abs(s1).max() > 4:
        return False
    A, t1, mu = expand_a(pk[:32]), unpack(pk[32:], 10).reshape(K, N), message_hash(pk, message)
    for _ in range(300):
        y = rng.integers(-GAMMA1 + 1, GAMMA1 + 1, (L, N)) // 2
        w1 = high(apply(A, y))
        ct, c = challenge(mu, w1)
        if signature := finish(A, t1, w1, ct, c, y + zmul(c, s1)):
            try:
                mldsa.MLDSA65PublicKey.from_public_bytes(pk).verify(signature, message)
                return True
            except InvalidSignature:
                return False
    return False


def play(seed, named, replays):
    rng = np.random.default_rng(seed)
    key = Key(rng)
    holder = Holder(key, named, rng)
    batches = [batch(holder, rng) for _ in range(replays + 1)]
    first = batches[0][1]
    vectors, deltas = [key.t], [0 * first[0]]
    for members, own in batches[1:]:
        if (vector := opened(members, first)) is not None:
            vectors.append(vector)
            deltas.append(first[0] ^ own[0])
    s1, counts = attack(key.rho, vectors, deltas, rng)
    true = s1 is not None and bool((s1 == key.s1).all())
    honest = bool((opened(*batches[0]) == key.t).all())
    return (f"{len(vectors) - 1} of {replays} replays open, {counts}, s1 found: {true}, "
            f"forgery passes: {signs(key.pk, s1, rng)}; the first batch opens t on its own d: {honest}")


for seed, named, replays in ((1, False, 7), (2, False, 7), (1, False, 6), (1, True, 7)):
    print(f"key {seed}, d names {'its batch' if named else 'no batch'}: {play(seed, named, replays)}", flush=True)
