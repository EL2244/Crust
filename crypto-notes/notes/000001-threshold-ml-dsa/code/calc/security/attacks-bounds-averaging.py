"""Averaging under blinded nonces, a hidden t0, refreshes and mixed nonces (proofs/lower-bounds/leak.md and two-votes.md).

Run: python3 attacks-bounds-averaging.py   (about four minutes on four cores)

A look is x = y + c s with no test. The reader sees c and x.
1. Blinded nonces (Theorem 3). A share 1 - g of the nonces is huge. The plain mean drowns, and the clipped score finds s. Narrower ranges, then scaled.
2. s1 alone forges on old nonces (Theorem 3), at full size. Control: s1 with one wrong coefficient.
3. t0 is not public. With w = A y + y' open, the look is on s2 - t0. On a narrow y' one pass of the mean fails where two passes or least squares find it,
   and the key signs. A line scales the rules to the full width.
4. Refreshed short shares (Theorem 7), at full size and within 7 deviations. Each epoch deals fresh shares, or shares that keep half of their variance
   in one lasting sharing of zero. The reader misses a random party in each epoch. Control: it misses one fixed party, whose lasting part stays hidden.
   Under refreshes that add sharings of zero it misses two parties in turn. Control: it misses one fixed party, and takes the first epoch, the best one.
5. A leader picks, among J challenges, the one that is largest at one root. The errors of least squares follow from the mean powers at the roots.
   The error falls at this root alone, and rounding the key gets no faster.
6. K nonces are mixed by random monomials, and r answers show in a view. Least squares that knows the monomials gains r (K - 1) / (K - r) looks,
   a little under K r / (K - r).

Ideal: a seeded generator stands for the hash, but for part 2. Part 3 checks the look on real commitments in a sample and then draws it directly.
"""
from math import log, log2, sqrt
from multiprocessing import Pool

import numba
from scipy.special import erfcinv

from _bounds_plays import *

margin = lambda n: sqrt(2) * erfcinv(1 - 0.5 ** (1 / n))  # n coefficients all round right with chance 1/2 at an error of 1 / (2 margin)


# Part 1.
@numba.njit
def clipped(c, x, cut, scores):
    """Adds clip(c_e x_(i + e) - a) over all looks, for the guesses a = -3.5 .. 3.5."""
    for j in range(len(c)):
        for e in range(N):
            if c[j, e]:
                for i in range(N):
                    look = c[j, e] * x[j, i + e] if i + e < N else -c[j, e] * x[j, i + e - N]
                    for g in range(2 * ETA):
                        scores[g, i] += min(max(look - (g - ETA + 0.5), -cut), cut)


def blinded(job):
    bound, g, attempts, seed = job
    s, rng = np.random.default_rng(1).integers(-ETA, ETA + 1, (1, N)), np.random.default_rng(seed)
    sums, scores = Sums(1), np.zeros((2 * ETA, N))
    while sums.count < attempts:
        c = challenges(rng, 2048)
        reach = np.where(rng.random(2048) < g, bound, Q // 2 - BETA - 1)[:, None, None]
        x = rng.integers(-reach, reach + 1, (2048, 1, N)) + times(c, s)
        sums.add(c, x)
        clipped(c, x[:, 0].astype(np.float64), bound + BETA + 1.0, scores)
    return sums.top, scores, sums.count, s


def part_one(pool):
    print("1. Range B of good nonces; share g; attempts; error of the score over the rule; right coefficients of 256 by the score and by the mean; log2 of the"
          " counts by the rule and by the theorem")
    rule = lambda b, g: sqrt((1 - g) * (b + BETA + 1) ** 2 + g * (b * b / 3 + 48 * 20 / 3)) / g
    for bound, g, times_rule in ((256, 0.5, 1.6), (512, 0.5, 1.6), (256, 0.25, 1.6), (256, 0.5, 0.1)):
        need = (2 * margin(N) * rule(bound, g)) ** 2 / TAU
        got = pool.map(blinded, [(bound, g, int(times_rule * need / 4), (bound, int(8 * g), i)) for i in range(4)])
        scores, count, s = sum(x[1] for x in got), sum(x[2] for x in got), got[0][3][0]
        error = (scores[ETA] / (TAU * count * g) + 0.5 - s).std() * sqrt(TAU * count) / rule(bound, g)
        right = int(((scores > 0).sum(0) - ETA == s).sum()), int((np.rint(coefficients(sum(x[0] for x in got))[0] / (TAU * count)) == s).sum())
        proved = 8 * (bound + 2 * BETA + 1) ** 2 * log(4 * N) / (TAU * g * g)
        check(f"{'control, too few; ' * (times_rule < 1)}{bound}; {g}; {count}; {error:.2f}; {right[0]}, {right[1]}; {log2(need):.1f}, {log2(proved):.1f}",
              abs(error - 1) < 0.15 and (right[0] == N) == (times_rule > 1) and right[1] < 30 and need < proved)
    full = [log2((2 * margin(L * N) * rule(GAMMA1, g) * g) ** 2 / TAU) for g in (1, 0.5, 0.01)]
    check("scaled to B = 2^19 and five polynomials, log2 of the count times g^2 at g = 1, 1/2, 1/100: " + ", ".join(f"{x:.1f}" for x in full)
          + ", under the proved 38.5", max(full) < 38.5)


def part_two():
    print("2. 300 shown responses of a signer with stock nonces and no test")
    rng = np.random.default_rng(2)
    key = Key(rng)
    y = rng.integers(-GAMMA1 + 1, GAMMA1 + 1, (300, L, N))
    w1 = high(apply_many(key.A, y))
    hashed = [challenge(message_hash(key.pk, b"approved %d" % j), w1[j]) for j in range(300)]
    shown = [(c, y[j] + zmul(c, key.s1)) for j, (_, c) in enumerate(hashed)]
    own = sum(finish(key.A, key.t1, w1[j], ct, c, shown[j][1]) is not None for j, (ct, c) in enumerate(hashed))
    wrong = key.s1.copy()
    wrong[0, 0] += 1
    won = []
    for s1 in (key.s1, wrong):
        count = 0
        for j, (c, z) in enumerate(shown):
            message = b"never approved %d" % j
            ct, fresh = challenge(message_hash(key.pk, message), w1[j])
            sig = finish(key.A, key.t1, w1[j], ct, fresh, z - zmul(c, s1) + zmul(fresh, s1))
            count += bool(sig) and verify(key.pk, message, sig)
        won.append(count)
    check(f"valid among the shown responses {own}; forgeries on old nonces {won[0]}; control, one wrong coefficient: {won[1]}",
          abs(won[0] - own) < 45 and won[0] > 100 and won[1] == 0)


def hidden_low_bits(job):
    secret, start, width, attempts, seed = job
    rng, sums = np.random.default_rng(seed), Sums(K)
    while sums.count < attempts:
        c = challenges(rng, 1024)
        x = np.rint(rng.normal(0, width, (1024, K, N))).astype(np.int64) + times(c, secret)
        sums.add(c, x - times(c, start))
    return sums


def part_three(pool):
    print("3. Deviation of y'; attempts; errors of one pass, two passes and least squares, over width / sqrt(49 attempts); forgeries by the three")
    rng = np.random.default_rng(3)
    key = Key(rng)
    y, y2, c = rng.integers(-200000, 200001, (64, L, N)), np.rint(rng.normal(0, 300, (64, K, N))).astype(np.int64), challenges(rng, 64)
    look = centre(apply_many(key.A, y) + y2 - apply_many(key.A, y + times(c, key.s1)) + np.array([mul(x, key.t1 << D) for x in c]))
    check("on 64 real commitments w - (A z - c t1 2^13) is y' + c (s2 - t0)", (look == y2 + times(c, key.s2 - key.t0)).all())

    def gather(start, width, attempts, tag):
        got = pool.map(hidden_low_bits, [(key.s2 - key.t0, start, width, attempts // 4, (width, tag, i)) for i in range(4)])
        for g in got[1:]:
            got[0].top, got[0].bottom, got[0].count = got[0].top + g.top, got[0].bottom + g.bottom, got[0].count + g.count
        return got[0]

    for width in (300, 500):
        attempts, zero = int(1.7 * (2 * margin(K * N) * width) ** 2 / TAU), np.zeros((K, N), dtype=np.int64)
        once, first = gather(zero, width, attempts, 0), gather(zero, width, 16384, 1)
        start = np.rint(first.mean()).astype(np.int64)
        second = gather(start, width, attempts - 16384, 2)
        found = (once.mean(), start + second.mean(), once.least_squares())
        errors = [(e - key.s2 + key.t0).std() * sqrt(TAU * once.count) / width for e in found]
        won = [forges(key.pk, key_from(key.pk, np.rint(e)), rng) for e in found]
        expected = sqrt(1 + 48 * (key.s2 - key.t0).var() / width**2)
        check(f"{width}; {once.count}; {errors[0]:.0f} (rule {expected:.0f}), {errors[1]:.2f}, {errors[2]:.2f}; {won}",
              won == [False, True, True] and abs(errors[0] / expected - 1) < 0.15 and abs(errors[2] - 1) < 0.1)
    low = 48 * (key.s2 - key.t0).var()
    scaled = [log2((2 * margin(K * N)) ** 2 * (width**2 + extra) / TAU) for width in (24500, 24500 / sqrt(17)) for extra in (low, 0)]
    check("scaled, log2 of the attempts for one pass and for two: {:.1f} and {:.1f} at 24,500, {:.1f} and {:.1f} for 16 insiders of 17,".format(*scaled)
          + " under the bounds 31.6, 29.7, 31.2 and 25.7 of leak.py", all(x < y for x, y in zip(scaled, (31.6, 29.7, 31.2, 25.7))))


# Part 4.
def zero_sharing(rng, T, deviation):
    """Integers that sum to zero over the parties, each of about this deviation."""
    e = np.rint(rng.normal(0, deviation / sqrt(2), (T, K, N))).astype(np.int64)
    return e - np.roll(e, 1, axis=0)


def epochs(job):
    """The first stop at which the key signs, the deviation of the shares there, the error times the root of the epochs at the last stop, and the
    largest share in deviations. t0 is public."""
    refresh, reader, T, deviation, stops, seed = job
    rng = np.random.default_rng(seed)
    key = Key(rng)
    even = np.array([(key.s2 + i) // T for i in range(T)])  # integers that sum to s2
    lasting = zero_sharing(rng, T, deviation / sqrt(2))
    shares, total, last, largest, won, width = even, np.zeros((K, N)), None, 0, 0, 0
    for epoch in range(1, stops[-1] + 1):
        if refresh == "lasting":
            shares = even + lasting + zero_sharing(rng, T, deviation / sqrt(2))
        else:
            shares = (even if refresh == "fresh" else shares) + zero_sharing(rng, T, deviation)
        largest = max(largest, np.abs(shares).max())
        missed = {"random": rng.integers(T), "fixed": 0, "in turn": epoch % 2}[reader]
        seen = {i: shares[i] for i in range(T) if i != missed}
        if reader == "in turn":
            total += 0 if last is None else last + seen[1 - missed]  # the share that was missed before, as it stands now
            last = sum(seen.values())
            estimate = total / max(epoch - 1, 1)
        elif refresh != "added" or epoch == 1:
            total += sum(seen.values())
            estimate = total / epoch * T / (T - 1)
        if epoch in stops and not won and forges(key.pk, key_from(key.pk, np.rint(estimate) - key.t0), rng):
            won, width = epoch, shares.std()
    return won, width, (estimate - key.s2).std() * sqrt(stops[-1]), largest / shares.std()


def part_four(pool):
    print("4. Refresh; reader; T; deviation; epochs until a forgery in eight runs; deviation of the shares there; error times the root of the epochs, and the rule")
    for refresh, reader, T, deviation, stops in (
            ("fresh", "random", 5, 3, range(100, 1501, 50)), ("fresh", "random", 5, 10, range(1000, 12001, 500)), ("lasting", "random", 5, 10, range(1000, 15001, 500)),
            ("lasting", "fixed", 5, 10, [15000]), ("added", "in turn", 5, 3, range(100, 1001, 50)), ("added", "in turn", 5, 10, range(1000, 8001, 250)),
            ("added", "fixed", 5, 3, [1000])):
        event = reader != "fixed"
        got = pool.map(epochs, [(refresh, reader, T, deviation, list(stops), (T, deviation, i)) for i in range(8 if event else 4)])
        wins, error, rule = sorted(g[0] for g in got), np.mean([g[2] for g in got]), deviation * (1 if refresh == "added" else T / (T - 1))
        if event:
            check(f"{refresh}; {reader}; {T}; {deviation}; {wins}; {np.mean([g[1] for g in got]):.0f}; {error:.1f}, {rule:.1f}",
                  all(wins) and abs(error / rule - 1) < (0.25 if refresh == "lasting" else 0.05) and (refresh == "added" or max(g[3] for g in got) < 7))
        else:
            check(f"control, {refresh}; {reader}; {T}; {deviation}; none in {stops[-1]}", not any(wins))
    proved = (8 * 10**2 + 4 * 70) * log(4 * K * N) / 0.8**2
    print(f"   The theorem asks {proved:.0f} epochs for all of s2 at a deviation of 10, and a forgery needs five rows of six. Under added sharings the epochs grow"
          " as the square of the deviation of one sharing, so the deviation of the shares at the forgery is in proportion to the epochs.")


def part_five():
    print("5. J; mean of |c|^2 / 49 at the chosen root, and the harmonic sum; at the other roots; error of least squares at the chosen root and in all, over no pick")
    rng = np.random.default_rng(5)
    for J in (9, 34):
        power = np.abs(values(challenges(rng, 20000 * J).reshape(20000, J, N))) ** 2 / TAU
        picked = power[np.arange(20000), power[:, :, 40].argmax(1)].mean(0)
        others = np.delete(picked, 40).mean()
        harmonic = sum(1 / i for i in range(1, J + 1))
        check(f"{J}; {picked[40]:.2f}, {harmonic:.2f}; {others:.3f}; {picked[40] ** -0.5:.2f}, {sqrt((1 / picked).mean()):.3f}",
              abs(picked[40] / harmonic - 1) < 0.05 and 0.97 < others < 1 and (1 / picked).mean() >= 1)


def mixed(job):
    """Views with count nonces of deviation width / sqrt(count) and r answers. Sums for least squares with the covariance of each view, root by root."""
    count, r, width, views, seed = job
    rng, s = np.random.default_rng(seed), np.random.default_rng(6).integers(-ETA, ETA + 1, (1, N))
    root = values(np.eye(N)[1])
    top, bottom, plain = np.zeros(N // 2, complex), np.zeros(N // 2), Sums(1)
    for _ in range(views):
        y, power, c = np.rint(rng.normal(0, width / sqrt(count), (count, N))), rng.integers(0, 2 * N, (r, count)), challenges(rng, r)
        M = root[:, None, None] ** power
        z = np.rint(coefficients((M @ values(y).T[:, :, None])[:, :, 0].T)) + times(c, s)[:, 0]
        weights = np.linalg.solve(M @ M.conj().transpose(0, 2, 1) / count, values(c).T[:, :, None])[:, :, 0]
        top += (weights.conj() * values(z).T).sum(1)
        bottom += (weights.conj() * values(c).T).sum(1).real
        plain.add(c[:1], z[:1, None])
    return top, bottom, plain.top, plain.bottom, s


def part_six(pool):
    print("6. K; r; width; views; looks gained in a view, and r (K - 1) / (K - r); error over width / sqrt(49 views looks); right coefficients of 256 from all answers, and from one")
    for count, r, width, views in ((18, 9, 200, 2400), (18, 9, 400, 9600), (68, 34, 200, 640), (18, 1, 200, 2400)):
        got = pool.map(mixed, [(count, r, width, views // 4, (count, r, width, i)) for i in range(4)])
        top, bottom, one, ones = (sum(g[i] for g in got) for i in range(4))
        s, looks = got[0][4][0], 1 / (TAU * views / bottom).mean()
        estimate = coefficients(top / bottom)
        error = (estimate - s).std() * sqrt(TAU * views * looks) / width
        right = int((np.rint(estimate) == s).sum()), int((np.rint(coefficients(one / ones)[0]) == s).sum())
        check(f"{'control, one answer; ' * (r == 1)}{count}; {r}; {width}; {views}; {looks:.1f}, {r * (count - 1) / (count - r):.1f}; {error:.2f}; {right[0]}, {right[1]}",
              abs(looks * (count - r) / (r * (count - 1)) - 1) < 0.02 and abs(error - 1) < 0.15 and (right[0] == N) == (r > 1) and right[1] < 200)


if __name__ == "__main__":
    with Pool(4) as pool:
        part_one(pool)
        part_two()
        part_three(pool)
        part_four(pool)
        part_five()
        part_six(pool)
    done()
