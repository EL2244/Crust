"""Keys with no noise, and relaxed trust that gives the key (the first in proofs/short-kills.md, section 3).

Run: python3 attacks-short-kills-trust.py
Real: ML-DSA-65's ring, hashes, tests and encodings. Signatures are stock ones, and a found key must equal s1 and sign a
fresh message for a stock verifier. Ideal: the joint computation that tests in secret, and dealers. z = y + c s1.
Where a count at full width is too large to run, noise is narrower, and the rule of the count is checked at two widths.

Rows with no noise. s2 = 0 on some rows. t is given with its low bits, which experiments/t0-recovery finds from the
  standard's signatures. Move: solve the exact rows for s1 at each root. Controls: a stock s2; the low bits unknown.
Refreshed shares. 17 of 25 sign on Shamir shares and local pieces, with no test that cancels c s1. An epoch allows a
  fixed count of signatures, and then the shares are refreshed. Move: 16 cheaters subtract their pieces from z and average
  over all epochs. Control: the count holds for the life of the key.
A basis of nonces. y = b_1 Y_1 + ... + b_k Y_k + e for secret wide Y_i that serve many sessions, public hashed b_i and
  a fresh e. Move: an onlooker projects the b out of the responses and averages. Control: a new basis after k sessions.
A rejecting party drawn at random. In each epoch s1 = R + F with a fresh short F to which all parties add, and a party
  drawn among 25 holds R and tests on it, so that an epoch with an honest one shows nothing of R. Move: a corrupt one
  shows R, and the cheaters add their parts of F and average. No signing is played.
  Control: an outside party that breaks in eight epochs at most.
A helper with no key. It adds a wide piece h to the nonce, gets the score <h, c s1> under noise from a call, and
  rejects by it. The challenge of each attempt is public. Move: a broken helper solves least squares on its pieces,
  challenges and scores. Control: the call shows the verdict alone, which tells far less in as many attempts.
Covert preprocessing in the wrapped circuit (ideas/test-opened/wrapped-response.md). A shared bit is (a/r + 1)/2 for the
  root r of an opened square, 23 bits make xi, and psi = xi + 8 c s1 opens in each attempt. An audit opens all shares
  of an item, which is then spent, and other items get no check. Move: the cheaters speak last and open a^2/k^2 with k = 4096/2^i at bit i, so that each bit adds a
  known value and 2048 of either sign, and psi modulo 4096 shows 8 c s1. Controls: the item is audited; true openings.
Values posted under a lasting key. Signers hold shares of a short k of six polynomials. Fresh uniform values are posted
  as LWE encryptions (a, b) under k, xi = b - <a, k> is taken on shares with no rounding, and psi = xi + 8 c s1 opens in
  each attempt. Move: an onlooker solves b - psi = <a, k> - 8 c s1 at each root. The same holds for xi = <a, k> with a
  hashed from a label. Control: a dealt xi, fresh in each attempt.
Nonces shared among keys with one matrix. Move: z - z' = c s1 - c' s1'. The owner of one key solves for the other, and an
  onlooker solves for both from two nonces. Control: a fresh nonce for each signature.
"""
from _joint_signer import *

T = 17
normal = lambda rng, dev, *shape: np.rint(rng.normal(0, dev, shape + (L, N))).astype(np.int64)
message = lambda rng: b"approved %d" % rng.integers(1 << 60)
mean_of = lambda c, rest: unslots((np.conj(c)[:, None] * rest).sum(0) / (np.abs(c) ** 2).sum(0))
whole = lambda x: np.rint(x).astype(np.int64)


def show(rule, runs):
    for width, count, error, _ in runs:
        print(f"  deviation {width}, {count:,}: error {error:.3f}, rule {rule(width, count):.3f}")


def score(joint, estimate, rng):
    return (estimate - joint.key.s1).std(), found(joint, whole(estimate), rng)


# Rows with no noise
def exact_rows(rows, low_bits):
    rng = np.random.default_rng(1)
    s2 = rng.integers(-ETA, ETA + 1, (K, N))
    s2[:rows] = 0
    joint = Joint(rng, Key(rng, s2=s2))
    A, t = expand_a(joint.pk[:32]), ntt(joint.key.t if low_bits else joint.key.t1 << D)
    last = centre(intt((t[0] - (A[0, :4] * ntt(joint.key.s1[:4]) % Q).sum(0)) % Q * inverse(A[0, 4]) % Q))  # the judge enters four polynomials
    guess = np.array([solve(A[:L, :, k], t[:L, k])[0] for k in range(N)]).T
    return found(joint, centre(intt(guess)), rng), bool((last == joint.key.s1[4]).all())


report("event", "a key by rounding alone, with the low bits of t: s1", exact_rows(6, True)[0])
report("event", "five rows with no noise: s1", exact_rows(5, True)[0])
report("event", "one row with no noise: the fifth polynomial of s1 follows from the four that the judge enters", exact_rows(1, True)[1], ("holds", "does not hold"))
report("control", "a stock s2, either gain", any(exact_rows(0, True)))
report("control", "a key by rounding alone, low bits unknown, by the same move", any(exact_rows(6, False)))


# Refreshed shares
def refreshed(width, epoch, epochs):
    rng = np.random.default_rng(2)
    joint, points = Joint(rng), range(1, 26)
    share = lambda v: sum(co * power(np.array(points), k)[:, None, None] % Q for k, co in enumerate([v] + list(rng.integers(0, Q, (T - 1, L, N))))) % Q
    held, weights, cs, rests = share(ntt(joint.key.s1)), np.array(lagrange(list(points)[:T], 0)), [], []
    for _ in range(epochs):
        for _ in range(epoch):
            m, sig = message(rng), None
            while sig is None:
                pieces = normal(rng, width, T)
                sig = joint.sign(m, pieces.sum(0))
            c, z = opened(sig)
            assert openssl_accepts(joint.pk, m, sig)
            if len(cs) % 50 == 0:  # the response is the sum of the answers on the shares of this epoch
                assert (centre(pieces.sum(0) + intt((held[:T] * weights[:, None, None] % Q * ntt(c) % Q).sum(0))) == z).all()
            cs.append(slots(c))
            rests.append(slots(z - pieces[1:].sum(0)))
        held = (held + share(np.zeros((L, N), np.int64))) % Q
    return (width, len(cs)) + score(joint, mean_of(np.array(cs), np.array(rests)), rng)


print("refreshed shares, signatures over 16 epochs, error of a coefficient of s1 by the rule deviation / sqrt(49 signatures):")
runs = [refreshed(30, 100, 16), refreshed(60, 400, 16)]
show(lambda w, n: w / np.sqrt(TAU * n), runs)
report("event", "refreshed shares: s1 at both widths", all(r[3] for r in runs))
report("control", "one epoch for the life of the key, deviation 30, 100 signatures", refreshed(30, 100, 1)[3])
print(f"  scaled to pieces of deviation 124,000 / sqrt(17) and an error of 0.12: 2^{np.log2(124000 ** 2 / T / (TAU * 0.12 ** 2)):.1f} signatures")


# A basis of nonces
def basis(k, width, count, renew):
    rng = np.random.default_rng(3)
    joint, b, cs, zs = Joint(rng), np.zeros((count, k * (count // k if renew else 1))), [], []
    for i in range(count):
        if i == 0 or renew and i % k == 0:
            Y = normal(rng, 124000 / (16 * k ** 0.5), k)
        m, sig = message(rng), None
        while sig is None:
            weights = whole(rng.normal(0, 16, k))
            sig = joint.sign(m, np.tensordot(weights, Y, 1) + normal(rng, width))
        assert openssl_accepts(joint.pk, m, sig)
        at = i // k * k if renew else 0
        b[i, at:at + k] = weights
        c, z = opened(sig)
        cs.append(slots(c))
        zs.append(slots(z).ravel())
    span, sizes, _ = np.linalg.svd(b, full_matrices=False)
    span = span[:, sizes > 1e-6]
    hints = count - span.shape[1]
    off = lambda x: x - span @ (span.T @ x) if hints else x  # with no hint, the plain mean
    return (width, hints) + score(joint, mean_of(off(np.array(cs)), off(np.array(zs)).reshape(count, L, -1)), rng)


print("a basis of 8 and of 200 nonces, hints (sessions less the basis), error by the rule deviation of e / sqrt(49 hints):")
runs = [basis(8, 30, 1608, False), basis(200, 30, 400, False), basis(200, 60, 6600, False)]
show(lambda w, n: w / np.sqrt(TAU * n), runs)
report("event", "a basis of nonces: s1 from 1,600 hints at deviation 30 and 6,400 at 60, with no corrupt signer", runs[0][3] and runs[2][3])
_, hints, _, key = basis(8, 30, 1608, True)
report("control", f"a new basis after 8 sessions, 1,608 sessions, {hints} hints", key)


# A rejecting party drawn at random
def looks(corrupt, among, epochs, limit=None):
    """Parties 0 to corrupt - 1 are corrupt, and the rejecting party is drawn among the first 'among'."""
    rng = np.random.default_rng(4)
    joint, total, broken = Joint(rng), np.zeros((L, N)), 0
    for _ in range(epochs):
        parts = rng.integers(-2, 3, (25, L, N))
        R, holder = joint.key.s1 - parts.sum(0), rng.integers(among)
        if holder < corrupt and broken != limit:
            total, broken = total + R + parts[:corrupt].sum(0), broken + 1
    return (broken,) + score(joint, total / broken, rng)


for f, epochs in ((16, 1600), (8, 3000)):
    always, drawn = looks(f, f, epochs), looks(f, 25, epochs * 25 // f)
    print(f"a rejecting party, {f} of 25 corrupt: error {always[1]:.3f} after {epochs:,} epochs if each is broken, and {drawn[1]:.3f} after N/f times as many by the draw, {drawn[0]:,} of them broken")
    report("event", f"a rejecting party drawn among 25, {f} corrupt: s1 after {epochs * 25 // f:,} epochs", always[2] and drawn[2])
report("control", "an outside party that breaks in eight of 2,500 epochs, 16 corrupt", looks(16, 16, 2500, 8)[2])


# A helper with no key
def helper(noise, count, verdict_only=False, width=124000):
    rng = np.random.default_rng(5)
    joint, rows, seen = Joint(rng), np.empty((count, L * N)), np.empty(count)
    k, mu = joint.key, np.frombuffer(message_hash(joint.pk, b"approved"), dtype=np.uint8)
    for i in range(count):
        h = normal(rng, width)
        c = attempt(k.A, k.s1, k.s2, k.t0, mu, h + normal(rng, 1000), GAMMA1 - BETA)[2]
        value = (h * times(c, k.s1)).sum() / width ** 2 + rng.normal(0, noise)  # the call, in nats
        seen[i] = value if not verdict_only else np.log(rng.random()) < -value - 0.05 - 9 * noise
        rows[i] = times(conjugate(c), h).ravel() / width ** 2
    sign = -1 if verdict_only else 1
    return (noise, count) + score(joint, sign * np.linalg.lstsq(rows, seen - verdict_only * seen.mean(), rcond=None)[0].reshape(L, N), rng)


report("event", "a broken helper, exact scores: s1 from 1,300 attempts", helper(0, 1300)[3])
print("a broken helper, noise on the score in nats, attempts, error by the rule 124,000 noise / sqrt(49 (attempts - 1,280)):")
runs = [helper(0.00025, 2880), helper(0.0005, 7680)]
show(lambda w, n: 124000 * w / np.sqrt(TAU * (n - L * N)), runs)
report("event", "a broken helper, noisy scores: s1 at both sizes", all(r[3] for r in runs))
report("control", "the verdict alone, 2,880 attempts", helper(0.00025, 2880, True)[3])
print(f"  scaled to a noise of 0.25 nat, which costs a factor e^2.25 in attempts at nine deviations: 2^{np.log2((124000 * 0.25) ** 2 / (TAU * 0.12 ** 2)):.1f} attempts")


# Covert preprocessing in the wrapped circuit
half = np.arange(1, Q // 2 + 1)
ROOT = np.zeros(Q, np.int32)
ROOT[half * half % Q] = half


def wrapped(lie, audited):
    rng = np.random.default_rng(6)
    joint = Joint(rng)
    split = lambda v: (lambda r: np.array([(v - r) % Q, r]))(rng.integers(0, Q, v.shape))  # the honest share, and the cheaters' sum
    key = split(joint.key.s1)
    xi, known, two = np.zeros((2, L, N), np.int64), 0, pow(2, -1, Q)
    for i in range(23):
        a = rng.integers(1, Q, (L, N))
        part, square = split(a), split(a * a % Q)  # an ideal product
        k = 4096 * pow(2, -i, Q) % Q if lie else 1
        true = square.sum(0) % Q
        said = true * pow(k, -2, Q) % Q  # the cheaters hear the honest share first and send the difference
        if audited and (part.sum(0) ** 2 % Q != said).any():
            return "caught"
        bit = part * inverse(ROOT[said]) % Q * two % Q
        bit[0] = (bit[0] + two) % Q
        xi, known = (xi + (bit << i)) % Q, known + (two << i)
    c = challenge(message_hash(joint.pk, b"approved"), high(apply(joint.key.A, xi.sum(0) % Q // 8 - Q // 16)))[1]  # the rounding and the range test are left out
    psi = (xi + 8 * mul(c, key)).sum(0) % Q
    shift = centre(centre(psi - known) - 23 * 2048, 4096)
    return found(joint, divide(shift // 8, c), rng)


report("event", "covert preprocessing: one item with false openings and no audit gives c s1, then s1, in one attempt", wrapped(True, False))
report("control", "the item is audited", wrapped(True, True) != "caught", ("passes", "caught"))
report("control", "true openings pass the audit, and are read in the same way", wrapped(False, True))


# Values posted under a lasting key
def posted(form, attempts):
    rng = np.random.default_rng(8)
    joint, small = Joint(rng), lambda *shape: ntt(rng.integers(-ETA, ETA + 1, shape + (N,)))
    k, M = small(6), rng.integers(0, Q, (6, 6, N))  # all values at the roots of the ring
    B, rows, right = ((M * k % Q).sum(1) + small(6)) % Q, [], []
    for _ in range(attempts):
        r, fresh = small(L, 6), rng.integers(0, Q, (L, N))
        a, b = ((r[:, :, None] * M % Q).sum(1) + small(L, 6)) % Q, ((r * B % Q).sum(1) + small(L) + fresh) % Q
        if form == "label":
            a, b = rng.integers(0, Q, (L, 6, N)), np.zeros((L, N), np.int64)
        xi = fresh if form == "dealt" else (b - (a * k % Q).sum(1)) % Q
        c = ntt(challenge(message_hash(joint.pk, b"approved"), high(apply(joint.key.A, intt(xi) // 8 - Q // 16)))[1])
        psi = (xi + 8 * c * ntt(joint.key.s1)) % Q
        rows.append(np.concatenate([a, -8 * c * np.eye(L, dtype=np.int64)[:, :, None]], 1))
        right.append(b - psi)
    rows, right = np.concatenate(rows), np.concatenate(right)
    solved = [solve(rows[..., j], right[:, j])[0] for j in range(N)]
    if any(x is None for x in solved):
        return False
    return bool((np.array(solved).T[:6] == k).all()) and found(joint, centre(intt(np.array(solved).T[6:])), rng)


report("event", "values posted under a lasting key: k and s1 from three attempts, with no corrupt signer", posted("posted", 3))
report("event", "values hashed from a label under a lasting key: k and s1 from three attempts", posted("label", 3))
report("control", "a dealt xi, three attempts", posted("dealt", 3))


# Nonces shared among keys
def shared(same):
    rng = np.random.default_rng(7)
    first, second = Key(rng), Key(rng)
    second.rho, second.A = first.rho, first.A
    second.t = (apply(second.A, second.s1) + second.s2) % Q
    second.t1, second.t0 = power2round(second.t)
    second.pk = second.rho + pack(second.t1, 10)
    pair, got = [Joint(rng, first), Joint(rng, second)], []
    while len(got) < 2:
        y, m = rng.integers(-GAMMA1 + 1, GAMMA1 + 1, (2, L, N)), message(rng)
        sigs = [j.sign(m, y[0 if same else i]) for i, j in enumerate(pair)]
        if all(sigs):
            assert all(openssl_accepts(j.pk, m, s) for j, s in zip(pair, sigs))
            got.append([opened(s) for s in sigs])
    ((a, z), (b, w)), ((c, u), (d, v)) = got
    owner = found(pair[0], divide(z - w + zmul(b, second.s1), a), rng)
    det = mul(b, c) - mul(a, d)  # a s - b s' = z - w and c s - d s' = u - v
    both = found(pair[0], divide(mul(b, u - v) - mul(d, z - w), det), rng) and found(pair[1], divide(mul(a, u - v) - mul(c, z - w), det), rng)
    return owner, both


owner, both = shared(True)
report("event", "one nonce under two keys: the owner of one key finds the other", owner)
report("event", "two nonces under two keys: an onlooker finds both keys from four signatures", both)
report("control", "fresh nonces, either gain", any(shared(False)))
