"""Rime with several challenges on one nonce: public accept bits give the share (proofs/rime-variants.md, 10.3; ideas/test-split/obstacles.md#smaller-ideas).

Run: python3 attacks-rime-crossed-commitments.py        (about six minutes on four cores)
The row is 2 of 3 of suite 1, with signers 1 and 2, on a key from the reference's key generation.
The rule: each nonce meets one challenge. *Crossed* pairs each of K commitments of one signer with each of the other's, so that a
nonce meets K challenges. The signer gives an accept bit for each, on fresh coins, and answers at most one. *In turn* tests a
second challenge after a refusal, and answers it on a pass.
The move. Let v_b = c_b s for the share s. A bit tilts the nonce: its mean is -v_b after a 1 and v_b / (M - 1) after a 0. With
g = 1 or -1 / (M - 1), the mean of g_b times the response is -v_b / (M - 1). The co-signer asks for challenge 0, takes off the
mask, and forms the second part of the response from the opened cells as cells - A z + c t(1), with t(1) the image of the share.
It sums g_b conj(c_b) times this part and divides by the sum of c_b conj(c_b). It takes off the piece that it holds, rounds, and
solves A s1 = t_U - s2 on the 1,290 coefficients that lie nearest an integer. With this piece it has the key.
The rule of scale: after n responses the error has variance (V + 8184^2 / 12)(M - 1) / (49 (K - 1) n). So only n (K - 1) counts,
and parts 3 and 5 reach the count for K = 4 with larger K at the true widths.
A coordinator with no corrupt signer has the opened sums, the bits and the summed response. It forms the second part of that
sum, makes one estimate for each signer's share and adds them, at four times the variance. It solves A s1 = t - s2.
Real in part 1: nonces, cells, Steer, hashes, Accept and masks of the reference. In parts 2 to 5 nonces are normal values,
the part of a nonce that the attacker does not read enters the test as one normal vector with its exact covariance, challenges
are rotations of 16,384 draws that pass Filter, the cells' rounding is uniform noise, and Accept runs in floating point.
Part 1 ties these to the reference. Judge: the key equals the true key and signs for the package cryptography.
Control: the move pairs each bit with the nonce of another row, which gives each row the distribution of the specified form.
"""
from math import exp, log2, sqrt
from multiprocessing import Pool

import numba
import numpy as np

import _mldsa65 as ml
from _rime_play import *

KEY, S, BATCH, BASES = born(1, 2, 3), (1, 2), 2048, 16384
P, G = KEY.P, KEY.g
V, LN_M = P.places[0].V, P.places[0].lnMZ / P.places[0].Z
M, CELL = exp(LN_M), 8184
SIGMA = np.repeat([sqrt(32 * V), sqrt(V)], [1280, 1536])


def unscaled(i):
    x = core.share(P, KEY.shares[i].pieces, i, S)
    return np.concatenate([x[:1280] / P.L, x[1280:] / (4 * P.L)])


def turns(p):
    """The matrix whose column k is X^k p, for each polynomial of p in turn."""
    return np.array([core.rotate(p, k) for k in range(256)]).T


def auto(c):
    return np.real(np.fft.ifft(abs(np.fft.fft(c * TWIST)) ** 2) / TWIST)


TWIST = np.exp(1j * np.pi * np.arange(256) / 256)
rng0, pool_ = np.random.default_rng(0), []
while len(pool_) < BASES:
    c = np.zeros(256)
    c[rng0.choice(256, 49, replace=False)] = rng0.choice([-1, 1], 49)
    if (np.rint(auto(c))[1:128] ** 2).sum() <= P.filter:
        pool_.append(c)
POOL = np.array(pool_)
PLACE, SIGN, AUTO = np.array([np.flatnonzero(c) for c in POOL]), np.array([c[c != 0] for c in POOL], np.float32), np.rint(auto(POOL))


class Signer:
    """The honest test. u holds the inner products of a nonce with X^k s, and half holds |c s|^2 / 2, both in the nonce's metric."""

    def __init__(self, i):
        self.s = unscaled(i)
        self.plain = turns(self.s).astype(np.float32)
        self.weighted = (turns(self.s) / SIGMA[:, None] ** 2).astype(np.float32)
        self.gram = (turns(self.s) / SIGMA[:, None] ** 2).T @ self.s
        self.half = AUTO @ self.gram / 2
        scaled = (turns(self.s) / SIGMA[:, None])[:1280]
        self.unread = np.linalg.cholesky(scaled.T @ scaled).T.astype(np.float32)


@numba.njit(cache=False)
def bits(u, apart, half, base, turn, coins, place, sign, ln_m, m, in_turn, wanted):
    """Bits for each row. With apart, challenge b of a row is tested on the nonce of another row. Gives c_0, whether it is answered, and the sum of g_b c_b."""
    n, k = base.shape
    first, total, answer, square = np.zeros((n, 256), np.float32), np.zeros((n, 256), np.float32), np.zeros(n, np.bool_), np.zeros((n, k), np.float32)
    at, signs = np.zeros(49, np.int64), np.zeros(49, np.float32)
    for a in range(n):
        for b in range(k):
            x, row = 0.0, u[(a + b * apart) % n]
            for j in range(49):
                p = place[base[a, b], j] + turn[a, b]
                at[j], signs[j] = p & 255, sign[base[a, b], j] * (1 - 2 * (p >> 8 & 1))
                x += signs[j] * row[at[j]]
            bit = np.log(coins[a, b]) < -x - half[base[a, b]] - ln_m
            g = 1.0 if bit else -1 / (m - 1)
            if b == 0:
                answer[a] = bit
            elif in_turn and bit:
                answer[a] = False
            for j in range(49):
                if b == 0:
                    first[a, at[j]] = signs[j]
                else:
                    total[a, at[j]] += g * signs[j]
            square[a, b] = g * g
            if not wanted[a] or wanted[a] == 2 and not answer[a]:  # rows that the caller does not read
                break
    return first, answer, total, square


def respond(signer, rng, k, form, wanted=np.ones(BATCH, np.int8), first=None):
    """A batch of nonces. Gives the answered rows, c_0, the second part of each nonce and what the bits add up to."""
    y = rng.standard_normal((BATCH, 1536), np.float32) * np.float32(sqrt(V))
    u = y @ signer.weighted[1280:] + rng.standard_normal((BATCH, 256), np.float32) @ signer.unread
    base, turn = rng.integers(0, BASES, (BATCH, k)), rng.integers(0, 512, (BATCH, k))
    if first:
        base[:, 0], turn[:, 0] = first
    c, answer, total, square = bits(u, int("specified" in form), signer.half, base, turn, rng.random((BATCH, k)),
                                    PLACE, SIGN, LN_M, M, "in turn" in form, wanted)
    return answer, c, y, total, base, turn, square


def fold(outer):
    """The sum of conj(a) b over rows, from the sums of a_i b_j."""
    out = np.zeros((outer.shape[1] // 256, 256))
    for i in range(256):
        out += core.rotate(outer[i], 512 - i if i else 0).reshape(-1, 256)
    return out


def co_signer(job):
    """The sums that a co-signer keeps over this many responses of signer 1, and those that anyone keeps from the bits alone."""
    k, form, count, seed = job
    rng, signer, n, nonces = np.random.default_rng(seed), Signer(1), 0, 0
    outer, own, used, squares = np.zeros((256, 1536)), np.zeros((256, 256)), np.zeros(BASES), np.zeros(BASES)
    while n < count:
        answer, c, y, total, base, _, square = respond(signer, rng, k, form)
        rows = np.flatnonzero(answer)[:count - n]
        seen = y[rows] + c[rows] @ signer.plain[1280:].T + (rng.random((len(rows), 1536), np.float32) - 0.5) * CELL
        outer += total[rows].T @ seen
        used += np.bincount(base[rows, 1:].ravel(), square[rows, 1:].ravel() * (M - 1) if "in turn" in form else None, BASES)
        own += total.T @ total
        squares += np.bincount(base[:, 1:].ravel(), square[:, 1:].ravel(), BASES)
        n, nonces = n + len(rows), nonces + BATCH
    return fold(outer), used @ AUTO, fold(own)[0] - squares @ AUTO, nonces


def coordinator(job):
    k, form, count, seed = job
    rng, signers, n = np.random.default_rng(seed), (Signer(1), Signer(2)), 0
    outer, used = np.zeros((2, 256, 1536)), np.zeros((2, BASES))
    while n < count:
        one = respond(signers[0], rng, k, form, np.full(BATCH, 2, np.int8))
        two = respond(signers[1], rng, k, form, 2 * one[0].astype(np.int8), (one[4][:, 0], one[5][:, 0]))
        rows = np.flatnonzero(one[0] & two[0])[:count - n]
        seen = sum(x[2][rows] + x[1][rows] @ s.plain[1280:].T + (rng.random((len(rows), 1536), np.float32) - 0.5) * CELL for x, s in zip((one, two), signers))
        for i, x in enumerate((one, two)):
            outer[i] += x[3][rows].T @ seen
            used[i] += np.bincount(x[4][rows, 1:].ravel(), None, BASES)
        n += len(rows)
    return np.array([fold(x) for x in outer]), used @ AUTO


def quotient(top, bottom):
    return -(M - 1) * np.real(np.fft.ifft(np.fft.fft(top * TWIST) / np.fft.fft(bottom * TWIST)) / TWIST)


def short_root(x, image, top):
    """The s1 with A s1 + s2 = image, from an estimate x of s2, and the rounded s2."""
    s2 = np.clip(np.rint(x), -top, top).astype(np.int64)
    surest = np.argsort(abs(x - s2))[:1290]
    A = np.concatenate([turns(fips.ntt_inverse(fips.expand_a(65, G.rho)[:, column]).ravel()) for column in range(5)], 1)
    s1, agree = ml.solve(A[surest], (image - s2)[surest])
    return core.centred(s1) if agree else None, s2


def whole_key(job):
    """s1 of the key, from an estimate of s2 or, for signer 2 with its pieces, of the second part of signer 1's share."""
    estimate, alone = job
    if alone:
        s1, s2 = short_root(estimate.ravel(), G.t, 12)
        return s1, int((s2 == secret(KEY)[1280:]).sum())
    mine = KEY.shares[2].pieces
    lacked = next(U for U in G.images if U not in mine)
    s1, s2 = short_root(estimate.ravel() - mine[next(U for U in mine if 1 not in U)][1280:] / 2, G.images[lacked], 4)
    return None if s1 is None else s1 + sum(mine.values())[:1280], int((s2 == pieces(KEY)[lacked][1280:]).sum())


def tie(count, k=4):
    """Crossed attempts on the reference."""
    a, signer, mu = KEY.shares[1], Signer(1), fips.message_hash(G.pk, b"", b"approved")
    share, worst, errors, passed = core.share(P, a.pieces, 1, S), 0, [], 0
    draw = lambda i, j: core.sample(P, KEY.shares[i].key, core.NONCE, core.H(P, b"nonce", [fresh(f"{i}/{j}", 64), le(0, 2)]), (32 * V, 1), (V, 1))
    for j in range(count):
        y, label = draw(1, j), fresh(f"label/{j}", 64)
        cells = core.top_bits(P, core.image(P, G.rho, y))
        for b in range(k):
            theirs = core.top_bits(P, core.image(P, G.rho, draw(2, f"{j}/{b}")))
            c = core.steer(G, mu, core.opened(P, cells + theirs, [0 * cells])[0]).c
            fast = c @ (y.astype(np.float32) @ signer.weighted) + np.rint(auto(c)) @ signer.gram / 2 + LN_M
            worst = max(worst, abs(core.exponent(P, P.places[0], c, share, y)[0] / P.places[0].Z - fast))
            passed += sum(core.accept(P, c, share, y, list(map(core.num, split(fresh(f"coins/{j}/{b}/{r}", 512), 8)))) for r in range(20))
        sent = (y[:1280] + core.times(c, share[:1280]) * pow(P.L, -1, q) + core.mask(P, a.pair[2], 1, 2, core.H(P, b"mask", [label, le(0, 2)]))) % q
        z = unmasked({2: KEY.shares[2]}, 1, S, label, 0, sent)
        image = core.share_image(P, G.images, 1, S) * pow(P.L, -1, q) % q
        seen = ((2 * cells + 1) * q >> 11) - core.image(P, G.rho, np.concatenate([z, 0 * cells])) + core.times(c, image)
        true = y[1280:] + core.times(c, share[1280:] // 4) * pow(P.L, -1, q)
        errors.append(core.centred(P.L * (seen - true)) / P.L)
    print(f"  {count * k} challenges, each on 20 sets of coins: {passed / (20 * count * k):.3f} accepted (1/M = {1 / M:.3f}); the fast exponent is within {worst:.0e} of the reference's; "
          f"the second part that signer 2 forms is off by {np.std(errors):.0f} in the mean square (model {CELL / sqrt(12):.0f}), at most {abs(np.array(errors)).max():.0f}")


if __name__ == "__main__":
    print("1. The fast model against the reference")
    tie(32)
    s, key1 = unscaled(1), core.centred(secret(KEY)[:1280])
    rule = lambda k, n, weight=M - 1: sqrt((V + CELL**2 / 12) * weight / (49 * (k - 1) * n))
    fit = lambda got, true: f"slope {got @ true / (true @ true):.2f}, error {np.std(got - true):.3f}"
    with Pool(4) as pool:
        def run(who, k, form, count, seed, parts=16):
            return pool.map(who, [(k, form, count // parts, [seed, k, i]) for i in range(parts)])
        print("2. A co-signer at K = 4: the estimate of the second part of the share against the true part")
        for form, n in (("crossed", 2**15), ("crossed", 2**17), ("crossed", 2**19), ("specified", 2**17)):
            got = [sum(x) for x in zip(*run(co_signer, 4, form, n, n))]
            print(f"  {'control, ' * (form == 'specified')}{form}, 2^{log2(n):.0f} responses: {fit(quotient(*got[:2]).ravel(), s[1280:])}, rule {rule(4, n):.3f}")
        print("3. A co-signer at larger K: responses, the equal count at K = 4, and the key")
        lines, pairs = [], []
        for k, form, steps in ((512, "crossed", (24, 25, 26)), (256, "crossed", (25,)), (512, "specified", (25,))):
            each = int(2 ** max(steps) * 3 / (k - 1)) // 64
            parts = run(co_signer, k, form, 64 * each, 1, 64)
            for step in steps:
                some = parts[:64 >> max(steps) - step]
                lines.append((k, form, each * len(some), quotient(sum(x[0] for x in some), sum(x[1] for x in some))))
            pairs.append((form, sum(x[3] for x in parts) * (k - 1) * (k - 2) / 2, sum(x[2] for x in parts)))
        for (k, form, n, estimate), (found, right) in zip(lines, pool.map(whole_key, [(x[3], False) for x in lines], 1)):
            won = found is not None and (found == key1).all() and signs_alone(G, found)
            print(f"  {'control, ' * (form == 'specified')}{form}, K = {k}, {n} responses, as 2^{log2(n * (k - 1) / 3):.1f} at K = 4: {fit(estimate.ravel(), s[1280:])}, "
                  f"rule {rule(k, n):.3f}; {right} of 1536 round rightly; {'key found, forgery accepted' if won else 'no key'}")
        print("  The bits alone: products of two bits on one nonce estimate the autocorrelation of the share")
        for form, count, total in pairs:
            near = [np.corrcoef(total[1:128], Signer(i).gram[1:128])[0, 1] for i in S]
            print(f"  {'control, ' * (form == 'specified')}{form}, 2^{log2(count):.1f} pairs: correlation {near[0]:.2f} with that of signer 1, {near[1]:.2f} with that of signer 2")
        print("4. In turn: responses after a refusal")
        for form, n in (("in turn", 2**16), ("in turn", 2**18), ("in turn, specified", 2**16)):
            got = [sum(x) for x in zip(*run(co_signer, 2, form, n, n))]
            print(f"  {'control, ' * ('specified' in form)}2^{log2(n):.0f} responses: {fit(quotient(*got[:2]).ravel(), s[1280:])}, rule {rule(2, n, (M - 1)**2):.3f}")
        print("5. A coordinator with no corrupt signer: the estimate of s2 of the key")
        lines = []
        for k, form, n, cuts in ((4, "crossed", 2**17, (1,)), (1024, "crossed", int(2**27.5 * 3 / 1023) // 64 * 64, (8, 1)), (1024, "specified", 2**14, (1,))):
            parts = run(coordinator, k, form, n, n, 64)
            for cut in cuts:
                top, bottom = (sum(x) for x in zip(*parts[:64 // cut]))
                lines.append((k, form, n // cut, sum(quotient(top[i], bottom[i]) for i in (0, 1))))
        for (k, form, n, estimate), (found, right) in zip(lines, pool.map(whole_key, [(x[3], True) for x in lines], 1)):
            won = found is not None and (found == key1).all() and signs_alone(G, found)
            print(f"  {'control, ' * (form == 'specified')}{form}, K = {k}, {n} signatures, as 2^{log2(n * (k - 1) / 3):.1f} at K = 4: {fit(estimate.ravel(), secret(KEY)[1280:])}, "
                  f"rule {2 * rule(k, n):.3f}; {right} of 1536 round rightly; {'key found, forgery accepted' if won else 'no key'}")
    print("Counts by the rule for an error of 1/7, where nearly all coefficients round rightly: "
          f"co-signer at K = 4 2^{log2(rule(4, 1)**2 * 49):.1f}, in turn 2^{log2(rule(2, 1, (M - 1)**2)**2 * 49):.1f}, coordinator at K = 4 2^{log2(4 * rule(4, 1)**2 * 49):.1f}")
