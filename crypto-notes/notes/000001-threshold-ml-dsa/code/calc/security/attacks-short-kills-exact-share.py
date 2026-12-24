"""Decryption shares and verdicts that read a decryption key
(ideas/across/obstacles.md#short-arguments-near-the-main-open-problem).

Run: python3 attacks-short-kills-exact-share.py
The signer holds s1 encrypted in a public table. It adds c times the table to an encrypted nonce, and 17 signers open z
by decryption shares. Real: the ciphertexts, shares, floods and checks, and stock ML-DSA-65 signatures; a found key must
equal s1 and sign a fresh message for a stock verifier. Ideal: the challenge and the tests on the nonce, a dealer for a
ternary key K in additive shares, and the right plaintext against which a check compares. The ring has degree 256 and
modulus 2^64, far too small for security, and no move uses this. A ciphertext (c0, c1) has the phase c0 + c1 K. Under
all rules a signer answers only for ciphertexts that it computed from checked uploads, and floods its share c1 K_i.

Flood inside. The evaluation adds the flood to c0 and the shares are exact. Move: divide the opened phase less c0, or
  one share, by c1. Control: each signer floods its own share.
Covert uploads. Each signer uploads its piece of the nonce, and a coin audits an upload now and then. Move: add (0, u)
  to one upload, with u above the flood and under half a step of the plaintext. The signature is valid, and the phase
  shows u K. Controls: the upload is audited; the upload is honest.
Tests on a foreign ciphertext. One signer evaluates a block, and the others test in secret whether it decrypts to the
  right plaintext, at one place picked by a public coin after the block is sent (turns) or at all places (shared
  evaluation). The verdict shows. Move: add
  half a step less a threshold to c0 and a multiple u to c1, so that the verdict compares an entry of u K with the
  threshold. With a stop at the first failure and a second evaluation with chance eps before each test, lower the
  threshold on five entries of K, read as one of 243 values, until the test fails. Each honest party has one such life.
  Controls: signers test only what they evaluated; eps = 1; true blocks.
"""
from _joint_signer import *

T, STEP, FLOOD = 17, np.uint64((1 << 64) // Q), 2.0 ** 28
word = lambda a: np.asarray(a, dtype=np.int64).view(np.uint64)
signed = lambda a: a.view(np.int64)


@njit(cache=True)
def ring(a, b):
    """The product modulo X^256 + 1 and 2^64."""
    out = np.zeros(N, np.uint64)
    for i in range(N):
        if a[i]:
            for j in range(N - i):
                out[i + j] += a[i] * b[j]
            for j in range(N - i, N):
                out[i + j - N] -= a[i] * b[j]
    return out


def invert(a):
    """1/a, if a(1) is odd: a^255 modulo 2, lifted by Newton's steps."""
    if a.sum() % np.uint64(2) == 0:
        return None
    v = a
    for _ in range(7):
        v = ring(ring(v, v), a)
    two = word(2 * (np.arange(N) == 0))
    for _ in range(6):
        v = ring(v, two - ring(a, v))
    return v


def decode(phase):
    high_, low = phase >> np.uint64(32), phase & np.uint64(0xFFFFFFFF)
    return centre(signed((high_ * np.uint64(Q) + (low * np.uint64(Q) >> np.uint64(32)) + np.uint64(1 << 31)) >> np.uint64(32)))


class Group:
    def __init__(self, seed, table=True):
        self.rng = rng = np.random.default_rng(seed)
        self.K = word(rng.integers(-1, 2, N))
        self.shares = rng.integers(0, 1 << 64, (T, N), dtype=np.uint64)
        self.shares[0] += self.K - self.shares.sum(0)  # signer 0 is honest
        self.a = rng.integers(0, 1 << 64, N, dtype=np.uint64)
        self.b = word(rng.integers(-4, 5, N)) - ring(self.a, self.K)
        if table:
            self.joint = Joint(rng)
            self.table = [self.encrypt(p, rng.bytes(16)) for p in self.joint.key.s1]

    def encrypt(self, m, coins):
        r, e0, e1 = word(np.random.default_rng(list(coins)).integers(-1, 2, (3, N)))
        return np.array([ring(r, self.b) + e0 + STEP * word(m), ring(r, self.a) + e1])

    def flood(self):
        return word(np.rint(self.rng.normal(0, FLOOD, N)))

    def answers(self, ct, local):
        """Each signer's decryption share, with its own flood if 'local' is set. The cheaters add none."""
        return [ring(ct[1], s) + (self.flood() if local and i == 0 else word(np.zeros(N))) for i, s in enumerate(self.shares)]

    def release(self, inside=False, bend=None, audited=False):
        """One signature. Gives the ciphertext of z's first polynomial, the shares for it, and z; or None if an audit fails."""
        rng, sig, m = self.rng, None, b"approved"
        while sig is None:
            pieces = np.rint(rng.normal(0, 124000 / T ** 0.5, (T, L, N))).astype(np.int64)
            sig = self.joint.sign(m, pieces.sum(0))
        coins = [[rng.bytes(16) for _ in range(L)] for _ in range(T)]
        uploads = np.array([[self.encrypt(p, k) for p, k in zip(*pair)] for pair in zip(pieces, coins)])
        if bend is not None:
            uploads[1, 0, 1] += bend
        if audited and any((uploads[1, p] != self.encrypt(pieces[1, p], coins[1][p])).any() for p in range(L)):
            return None
        c = word(opened(sig)[0])
        cts = [uploads[:, p].sum(0) + np.array([ring(c, x) for x in self.table[p]]) for p in range(L)]
        if inside:
            cts = [ct + np.array([self.flood(), word(np.zeros(N))]) for ct in cts]
        shares = [self.answers(ct, not inside) for ct in cts]
        z = np.array([decode(ct[0] + sum(d)) for ct, d in zip(cts, shares)])
        assert (z == opened(sig)[1]).all() and openssl_accepts(self.joint.pk, m, sig)
        return cts, shares, z

    def test(self, ct, right, places):
        """The secret test of a ciphertext against the right plaintext. Only the verdict shows."""
        return bool((decode(ct[0] + sum(self.answers(ct, True)))[places] == right[places]).all())

    def judge(self, K):
        """The guess for K opens the table, and the result is the signing key."""
        return K is not None and found(self.joint, np.array([decode(ct[0] + ring(ct[1], K)) for ct in self.table]), self.rng)


def by_division(inside, seed):
    g = Group(seed)
    while True:
        cts, shares, _ = g.release(inside)
        for ct, d in zip(cts, shares):
            v = invert(ct[1])
            if v is not None:
                return g.judge(ring(v, sum(d))), bool((ring(v, d[0]) == g.shares[0]).all())


for seed in (1, 2):
    key, share = by_division(True, seed)
    report("event", f"flood inside, seed {seed}: K from one opened phase, then s1, with no corrupt signer", key)
    report("event", f"flood inside, seed {seed}: the honest share from one answer", share)
report("control", "flood on each share, key or share", any(by_division(False, 1)))


def covert(bent, audited, seed):
    g, u = Group(seed), 1 << 37
    got = g.release(bend=word(u * (np.arange(N) == 0)) if bent else None, audited=audited)
    if got is None:
        return "caught"
    cts, shares, z = got
    return g.judge(word(np.rint(signed(cts[0][0] + sum(shares[0]) - STEP * word(z[0])) / u)))


for seed in (1, 2):
    report("event", f"covert uploads, seed {seed}: one bent upload that no audit meets gives K and s1, beside a valid signature", covert(True, False, seed))
report("control", "the bent upload is audited", covert(True, True, 1) != "caught", ("passes", "caught"))
report("control", "an honest upload, read in the same way", covert(False, False, 1))


def block(g):
    right = g.rng.integers(-1000, 1000, N)
    return g.encrypt(right, g.rng.bytes(16)), right


def bent(ct, u, step, threshold, places):
    """The test fails at a place exactly if the entry of u K there, in units of step, reaches the threshold."""
    return ct + np.array([word((int(STEP) // 2 + step // 2 - step * threshold) * places), word(step * u)])


g, passed = Group(3), 0
for _ in range(2000):
    ct, right = block(g)
    ct[0, 7] += STEP * np.uint64(5)
    passed += g.test(ct, right, g.rng.integers(N))
print(f"turns: a false value at one of 256 places passes the test at a random place in {passed} of 2000 blocks; 255 in 256 would be 1992")


def turns(own):
    g, one, low, top, tests = Group(4), np.arange(N) == 0, np.full(N, -1), np.full(N, 1), 0
    while (low < top).any() and tests < 6000:
        ct, right = block(g)
        threshold = np.maximum(top, low + 1)
        sent, place, tests = bent(ct, one, 1 << 36, threshold, np.ones(N, np.int64)), g.rng.integers(N), tests + 1
        if own and (sent != ct).any():  # the testers evaluated the block themselves and refuse other bytes
            continue
        if low[place] < top[place]:
            if g.test(sent, right, place):
                top[place] = threshold[place] - 1
            else:
                low[place] = threshold[place]
    return tests, g.judge(word(low))


tests, key = turns(False)
report("event", f"turns, no stop: each test shows a bit of K, and {tests:,} tests give K and s1", key)
report("control", "signers test only what they evaluated, and refuse each of 6,000 bent blocks", turns(True)[1])


def life(g, eps, digits=5, place=0):
    """True if the evaluator names the value of some entries of K when the honest signer has stopped."""
    u, top = np.zeros(N, np.int64), 3 ** digits // 2
    u[0], u[N - digits + 1:] = 1, -3 ** np.arange(digits - 1, 0, -1)  # a place j of u K is the sum of 3^i K_(j + i)
    for threshold in range(top, -top, -1):
        ct, right = block(g)
        sent = bent(ct, u, 1 << 32, threshold, np.arange(N) == place)
        if g.rng.random() < eps and (sent != ct).any() or not g.test(sent, right, slice(None)):
            break
    else:
        threshold = -top
    return threshold == sum(3 ** i * int(signed(g.K)[place + i]) for i in range(digits))


def two_lives(seed):
    g = Group(seed, table=False)
    first = life(g, 1 / 4, 3)
    g.shares = g.rng.integers(0, 1 << 64, (T, N), dtype=np.uint64)  # another signer set, with another honest party
    g.shares[0] += g.K - g.shares.sum(0)
    return life(g, 1 / 4, 3, 3) and first


print("shared evaluation with a stop: chance to name one of 243 values, times 243, by the rule min(243, about 1/eps)")
for eps, lives in ((1 / 16, 1500), (1 / 64, 600)):
    factor = 243 * sum(life(Group((7, seed), table=False), eps) for seed in range(lives)) / lives
    rule = sum((1 - eps) ** j for j in range(243))
    print(f"  eps = 1/{round(1 / eps)}, {lives:,} lives: factor {factor:.0f}, rule {rule:.1f}, {np.log2(rule):.1f} bits a life, scaled to nine honest parties {9 * np.log2(rule):.0f}")
    report("event", f"eps = 1/{round(1 / eps)}: the factor is within a quarter of the rule", abs(factor / rule - 1) < 0.25, ("holds", "does not hold"))
factor = 729 * sum(two_lives((10, seed)) for seed in range(4000)) / 4000
report("event", f"two honest parties in turn on one K, eps = 1/4, 27 values each: factor {factor:.0f}, rule 16", abs(factor / 16 - 1) < 0.25, ("holds", "does not hold"))
hits = sum(life(Group((8, seed), table=False), 1) for seed in range(3000))
report("control", f"eps = 1, 3,000 lives: {hits} named, where a guess names 12", hits > 25, ("above a guess", "a guess"))



def left(false):
    """Party 0 evaluates for each other party in turn, while 17 of 25 can still meet. A failed test names nobody."""
    g, able = Group(9, table=False), 25
    for party in range(1, 25):
        ct, right = block(g)
        ct[0] += STEP * np.uint64(false)
        able -= able >= T and not g.test(ct, right, slice(None))
    return able


report("event", f"one cheater sends false blocks, nine parties stop for good, and {left(True)} of 25 are left where 17 sign", left(True) < T, ("the key ends", "the key lives"))
report("control", f"true blocks leave {left(False)} of 25", left(False) < T, ("the key ends", "the key lives"))
