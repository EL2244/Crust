"""Nonces drawn from a shuffled urn give the key (ideas/across/obstacles.md#short-arguments-near-the-main-open-problem).

Run: python3 attacks-short-kills-urn.py
An urn holds each of the M = 2^20 values of the standard's box once, in a secret order. Each attempt takes the next
1,280 values as its nonce, and a new urn comes when a fixed share is drawn. Real: stock ML-DSA-65 signatures; a found
key must equal s1 and sign a fresh message for a stock verifier. Ideal: the shuffle and the joint computation.
The count of attempts is public, so the urn of each signature is known. Move, by an onlooker: two coefficients of one urn never have equal nonces, so near z_i - (c s1)_i the other responses are
a little rarer. Sum an odd weight over the neighbours of z_i and regress it on c. Then subtract the estimate of c s1
from each response, narrow the weight and repeat. Control: draws with replacement.
"""
from math import lgamma, log

from _joint_signer import *

M = 2 * GAMMA1


def signatures(share, count, again, seed):
    rng = np.random.default_rng(seed)
    joint, urns, total = Joint(rng), [], 0
    while total < count:
        urn, got = rng.integers(M, size=M) if again else rng.permutation(M), []
        for at in range(0, int(share * M) - L * N + 1, L * N):
            m = b"approved %d" % (total + len(got))
            sig = joint.sign(m, urn[at:at + L * N].reshape(L, N) - GAMMA1 + 1)
            if sig:
                assert openssl_accepts(joint.pk, m, sig)
                got.append(opened(sig))
        urns.append([np.array(x) for x in zip(*got)])
        total += len(got)
    return joint, urns, total, rng


@njit(cache=True)
def neighbours(x, width):
    """For each entry, the sum of u exp(-u^2 / 2 width^2) over its distances u to the others. Zero near the ends of the box."""
    reach, out = int(4 * width) + 1, np.zeros(len(x))
    counts = np.zeros(M + 2000, np.float32)
    for v in x:
        counts[v + GAMMA1 + 1000] += 1
    u = np.arange(-reach, reach + 1)
    weight = (u * np.exp(-u * u / (2 * width * width))).astype(np.float32)
    for i in range(len(x)):
        if abs(x[i]) < GAMMA1 - 3 * BETA:
            at = x[i] + GAMMA1 + 1000
            out[i] = -(counts[at - reach:at + reach + 1] * weight).sum()
    return out


def estimate(urns, rounds):
    """The estimates after each round, and the error that the rule gives for the first."""
    guess, left, out = np.zeros((L, N)), 20 / 3, []
    for _ in range(rounds):
        dev, top, bottom, info = np.sqrt(TAU * left + 1 / 12), 0, 0, 0
        for c, z in urns:
            at, density = slots(c), z.size / (2 * (GAMMA1 - BETA))
            rest = z - np.rint(unslots(at[:, None] * slots(guess))).astype(np.int64)
            r = neighbours(rest.ravel(), dev * 2 ** 0.5).reshape(z.shape)
            top, bottom = top + (np.conj(at)[:, None] * slots(r)).sum(0), bottom - density / 8 ** 0.5 * (np.abs(at) ** 2).sum(0)
            info += len(c) * TAU * density / (4 * np.pi ** 0.5 * (dev * 2 ** 0.5) ** 3)
        out.append((guess + unslots(top / bottom), info ** -0.5))
        guess, left = guess + unslots(top / bottom) * info * left / (1 + info * left), max(left / (1 + info * left), left / 4, 0.02)
    return out


for m in (1024, 1280):
    print(f"{m:,} draws from one urn: chi-square from independent draws {np.expm1(m * log(M) - lgamma(M + 1) + lgamma(M - m + 1)):.2f}, exp(m^2 / 2M) - 1 = {np.expm1(m * m / (2 * M)):.2f}")
print("a share 1/sqrt(M) is 1,024 values, less than one nonce")
print("first round, error of a coefficient of s1 by the rule 1 / sqrt(49 signatures p / (4 sqrt(pi) 25.6^3)), p being the density of seen values:")
for share, count in ((1, 1000), (1, 2000), (1, 4000), (1 / 4, 8000), (1 / 4, 16000)):
    joint, urns, total, rng = signatures(share, count, False, 1)
    rounds = estimate(urns, 8)
    print(f"  share {share} drawn, {total:,} signatures from {len(urns)} urns: error {(rounds[0][0] - joint.key.s1).std():.2f}, rule {rounds[0][1]:.2f}; after eight rounds {'some coefficients are wrong' if (np.rint(rounds[-1][0]) != joint.key.s1).any() else 'all coefficients are right'}")
    if count * share == 4000:
        report("event", f"share {share} drawn: s1 from {total:,} signatures, with no corrupt signer", found(joint, np.rint(rounds[-1][0]).astype(np.int64), rng))
joint, urns, total, rng = signatures(1, 4000, True, 1)
report("control", f"draws with replacement, {total:,} signatures", found(joint, np.rint(estimate(urns, 8)[-1][0]).astype(np.int64), rng))


def one_nonce(count, again):
    """The slope of the first estimate on s1, with its error, when each nonce has an urn of its own."""
    rng = np.random.default_rng(2)
    joint, top, bottom = Joint(rng), 0, 0
    for i in range(count):
        m, sig = b"approved %d" % i, None
        while sig is None:
            sig = joint.sign(m, rng.choice(M, L * N, replace=again).reshape(L, N) - GAMMA1 + 1)
        c, z = opened(sig)
        r = neighbours(z.ravel(), (2 * TAU * 20 / 3) ** 0.5).reshape(L, N)
        top, bottom = top + np.conj(slots(c)) * slots(r), bottom - L * N / M / 8 ** 0.5 * np.abs(slots(c)) ** 2
    first, s1 = unslots(top / bottom), joint.key.s1
    return (first * s1).sum() / (s1 * s1).sum(), first.std() / np.sqrt((s1 * s1).sum())


slope, error = one_nonce(24000, False)
report("event", f"one nonce from each urn, 24,000 signatures: the first estimate has the slope {slope:.2f} +- {error:.2f} on s1", abs(slope - 1) < 3 * error, ("as by the rule", "not by the rule"))
slope, error = one_nonce(12000, True)
report("control", f"draws with replacement, 12,000 signatures: slope {slope:.2f} +- {error:.2f}", slope > 3 * error, ("a leak", "no leak"))
print(f"scaled to one nonce from each urn, p = 1,280 / 2^20: an error of 1.75 in the first round, as in the runs that found s1, after 2^{np.log2(4 * np.pi ** 0.5 * (2 * TAU * 20 / 3) ** 1.5 * M / (1280 * TAU * 1.75 ** 2)):.1f} signatures, since leaks add up over urns")
