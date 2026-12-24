#!/usr/bin/env python3
"""Bytes and bits under Theorems 41, 43 and 44, in Appendix B. The output is in rerun_bits.out.

Bits are the x at which a bound reaches 1/2 for an attacker with Q = 2^x queries and time 2^x. Proofs have the
shape of the row proof of the cross-prover batcher, from row_proof.py. Errors are kept as -log2."""

import sys
from functools import lru_cache
from math import comb, e as E, log2

sys.dont_write_bytecode = True
from row_proof import blocks, f, lc, rows, smallest

W_FULL = 254.5  # work factor for collisions of the 512-bit hash, against expected time
W_256 = 126.5  # and of a 256-bit hash


def solve(bound):
    lo, hi = 1.0, 128.0
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if bound(mid) <= 0.5 else (lo, mid)
    return lo


def work_multi(sigma, k):
    """log2 of W_k in Assumption (multicollision level), and the birthday value at k = 2."""
    return sigma / 2 - 1.5 if k == 2 else log2(k / (2 * E)) + (sigma * (k - 1) - 2) / k


# Theorem 41 and Proposition 42


def linked(roles, k, extra, sigma=256, grind=(0, 0, 0, 16), final=128):
    """The bound of Theorem 41 at the worst role. T is four times the attacker's time, for asking rounds in order."""
    K = k - 1

    def one(s, x):
        Q, T, M = 2.0**x, 4 * 2.0**x, 4 * (s.points + 1)
        Qp = Q * sum(2.0**-b for b in grind)
        return (
            2 * K * Q * sum(2.0 ** (-a - b) for a, b in zip(s.errors, grind))
            + T * (1 + K * Qp) / 2 ** work_multi(sigma, k)
            + T * (1 + (M + 1) * K * Qp) / 2**W_FULL
            + T * T / 2 ** (sigma + 1)
            + T * T / 2**257
            + Q / 2**final
            + extra(Q, T, T * (1 + (M + 1) * K * Qp))
        )

    return solve(lambda x: max(one(s, x) for s in roles))


def salted(N, strength, seeded=0, qs=2.0**64):
    """The term of Proposition 42(b) for 32-byte salts, at the best delta = sqrt(N t1 / 2^strength)."""
    return lambda Q, T, t1: (
        N * qs * Q / 2**256
        + (Q + N * qs) * N * qs / 2**384
        + 2 * (N * t1 / 2**strength) ** 0.5
        + seeded * N * Q / 2**256
    )


def linked_releases(host_calls=112, device_calls=3, signed_calls=2300, N=2.0**30):
    print(
        'Theorem 41: a host of %d calls (%d under (c)), devices of %d calls, 2^30 devices'
        % (host_calls, signed_calls, device_calls)
    )
    for rounds in 12, 24:
        host, device, signed = (smallest(c, rounds) for c in (host_calls, device_calls, signed_calls))
        for name, s in ('host', host), ('device', device), ('host under (c)', signed):
            print(
                '  %d rounds, %s: m %d, r %d, t %d, errors before grinding %s, upload %.1f kB, calls to check %d'
                % (rounds, name, s.m, s.r, s.t, ' '.join('%.1f' % a for a in s.errors), s.upload / 1000, s.calls)
            )
        print(
            '  %d rounds, (d) with two devices: digests %d bytes, upload %.1f kB, calls to check %d'
            % (rounds, 3 * 128, (host.upload + 2 * device.upload) / 1000, host.calls + 2 * device.calls)
        )
        for name, roles, extra in (
            ('(d)', [host, device], lambda Q, T, t1: N * (Q + 1) / 2**256),
            ('(c), 256-bit scheme', [signed], lambda Q, T, t1: N * T / 2**256),
            ('(c), 128-bit scheme', [signed], lambda Q, T, t1: N * T / 2**128),
            ('(b), 256-bit scheme', [signed], salted(N, 256)),
            ('(b), 256-bit scheme, salts from a seed', [signed], salted(N, 256, 1)),
            ('(b), 128-bit scheme', [signed], salted(N, 128)),
        ):
            print(
                '  %d rounds, %s: bits at k = 12: %.1f, at k = 2: %.1f'
                % (rounds, name, linked(roles, 12, extra), linked(roles, 2, extra))
            )
        x = linked([signed], 12, salted(N, 256))
        t1 = 4 * 2.0**x * (1 + (4 * signed.points + 5) * 11 * 2.0**x * (3 + 2.0**-16))
        print("  %d rounds, (b), 256-bit scheme: log2 of the forger's time %.1f" % (rounds, log2(t1 * 2**256 / N) / 2))


# Theorem 43


def tag_game(n, t, R, tau):
    """e of Lemma (tag game) for O a uniform t-subset and C a uniform R-subset of O."""
    total, e = comb(n, R) * comb(n - R, t - R), 0.0
    for i in range(R + 1):  # points of C' in C
        for j in range(min(t - R, R - i) + 1):  # points of C' in O outside C
            ways = comb(R, i) * comb(t - R, j) * comb(n - t, R - i - j)
            for l in range(min(R - i, t - R) + 1):  # points of O' outside C' that lie in C
                rest = comb(R - i, l) * comb(n - R - (R - i), t - R - l)
                e += ways * rest / total * 2.0 ** (-tau * ((R - i - l) + (R - i - j)) / 2)
    return e


def tag_game_strata(n, t, R, tau):
    """The same when O has one point in each of t equal strata, as in the row proof."""
    p, e = 1 / (n // t), 0.0
    hit = lambda a: sum(comb(a, h) * p**h * (1 - p) ** (a - h) * 2.0 ** (-tau * (a - h) / 2) for h in range(a + 1))
    for i in range(R + 1):  # strata that C and C' share
        e += comb(R, i) * comb(t - R, R - i) / comb(t, R) * (p + (1 - p) * 2.0**-tau) ** i * hit(R - i) ** 2
    return e


def one_run(
    calls=95,
    core=4600,
    n=2**16,
    t=14,
    R=6,
    tau=32,
    m=256,
    words=16,
    digests=(50, 50, 50, 49),
    grind=(16, 16, 16, 19),
    final=128,
):
    print('Theorem 43: %d calls, of which %d encrypt a core of %d bytes' % (calls, blocks(32 + core), core))
    e, k, points = tag_game_strata(n, t, R, tau), 2 * m, t * (n // t)
    print(
        '  tag game, log2 e: uniform sets %.2f, at t = R %.2f, guessing C %.2f, strata %.2f'
        % (log2(tag_game(n, t, R, tau)), log2(tag_game(n, R, R, tau)), -log2(comb(n, R)), log2(e))
    )
    print('  kept: digests %d + shares %d = %d bytes' % (sum(digests), 2 * words * R, sum(digests) + 2 * words * R))
    for rounds in 12, 24:
        w0, m1, mq = rows(calls, m, rounds)
        w0 += words + f // 16  # the key rows and the mask U'
        first = lambda r: (
            (r + 1) * (64 - log2(w0)) - lc(n, k + 2 * r + 1) + lc(max(k + 3 * r, k + 2 * f + r) - r - 1, k + r)
        )
        r = next(r for r in range(1, n) if first(r) >= 128)
        a = max(k + 3 * r, k + 2 * f + r)
        second = max(16 * r + m1 + 33, m1 + mq + m + 2 * r + 2, 1909 * calls / 52) + words * (r + 1)
        eps = [first(r), f - log2(second), f - log2(66 * r + 2 * m + 2), t * log2(points / (a - 1))]
        depth = (n // t - 1).bit_length()
        leaf, msgs = 32 + 2 * w0 + 8 + tau // 8, [8 * (k + r), 16 * (2 * m - 1), 6 * (k + 2 * f), 16 * (t + 1)]
        upload = sum(digests) + 32 + 24 + t * (leaf + 64 * depth) + sum(msgs) + 32 + core
        check = t * (blocks(leaf) + depth) + t - 1 + sum(map(blocks, msgs)) + blocks(32 + core) + 4

        def bits(slow):
            def bound(x):
                Q = [2.0 ** (x - b) for b in grind]
                col = lambda s: 2 * slow * 2.0 ** (x - (s / 2 - 1.5))
                return (
                    sum(q * 2.0**-b for q, b in zip(Q, eps))
                    + Q[3] * e
                    + sum((q * col(8 * s)) ** 0.5 for q, s in zip(Q, digests))
                    + (Q[0] * 2 * n * col(512)) ** 0.5
                    + (2 * 16 * 2.0**x * col(512)) ** 0.5
                    + 2.0 ** (x - final)
                    + 2.0 ** (2 * x - 256)
                )

            return solve(bound)

        print(
            "  %d rounds: rows %d, r %d, errors before grinding %s, upload %.1f kB, calls to check %d, "
            "bits at T' = 8T: %.1f, at 64T: %.1f"
            % (rounds, w0, r, ' '.join('%.1f' % x for x in eps), upload / 1000, check, bits(8), bits(64))
        )


# Theorem 44


@lru_cache(None)
def schedule(a0, l, t, cap):
    """(S, kappa): keep from each rerun the most entries whose miss has probability at most 2^-cap."""
    a, S, kappa, per = t, 0, 0.0, l // t * t
    miss = lambda a, j: lc(t, t - j + 1) + (t - j + 1) * log2(a / per)
    while a < a0:
        j = 1
        while j < min(t, a0 - a) and miss(a, j + 1) <= -cap:
            j += 1
        kappa += 2.0 ** miss(a, j)
        a, S = a + j, S + 1
    return S, kappa


def nested_batches(leaves=1024, target=100, nu=2.0**20, slow=0, scale=1, fixed=None):
    """T is 2^slow Q, and W_s is 2^(s/2 - scale). The digest width is the least that meets the target, or fixed."""
    r, t, l = 93, 16, 2**16
    eps = max(2.0**-x for x in (201.0, f - log2(1909), f - log2(64 * r + 512 + 188), 16 + t * log2(l / 860)))
    high = 2.0**-112.95  # round errors of the batch and the final proof
    L, T0, K0 = 229376, 224, 114688  # the batch's first tree: entries, reads, dimension
    best = None
    leaf_plans = [schedule(512 + 2 * r, l, t, cap) for cap in range(88, 106, 2)]
    for part in (16, 24, 32, 48, 64, 96, 128):
        e = K0 // part
        for cap in range(88, 104, 2):
            Sb, kb = schedule(K0 + 2 * e, L, T0, cap)
            A = min(Sb, (K0 + 2 * e) / (e + 1))
            Xb = (Sb + 2) * 2.0**-20  # times are in units of QT
            C = leaves * Xb
            for Sl, kl in leaf_plans:
                t0, Xl = 1 + 5 * C, (Sl + 2) * (2.0**-16 + C)

                def bound(x, width, statement=0):
                    Q = 2.0**x
                    QT, small = Q * Q * 2**slow, nu * Q * 2**slow
                    leaf = (
                        Q * eps
                        + Q * 2.0**-16 * kl
                        + 2 * (t0 * QT + small) / 2 ** (4 * width - scale)
                        + (1 + Sl) * 4 * (small + QT * (l + 1 + (t + 2) * C)) / 2**W_FULL
                    )
                    batch = (
                        Q * high
                        + Q * 2.0**-20 * kb
                        + (2 + A) * 2 * (QT + small) / 2**255
                        + (1 + A) * (4 * (small + QT * 2 * (L + 1)) / 2**W_FULL + Q * high)
                    )
                    final = Q * high + 1.5 * QT / 2**224 + 4 * QT / 2**256
                    return leaf + batch + final + statement * (Xl + Xb) * QT / 2**W_256

                width = fixed or next((w for w in range(32, 65) if bound(target, w) <= 0.5), None)
                if width:
                    cand = (
                        width,
                        -solve(lambda x: bound(x, width)),
                        Sl,
                        Sb,
                        e,
                        A,
                        t0,
                        solve(lambda x: bound(x, width, 1)),
                        log2(Xl + Xb),
                    )
                    best = min(best or cand, cand)
    width, bits, Sl, Sb, e, A, t0, counted, time = best
    print(
        'Theorem 44: two levels, %d leaves, T = 2^%d Q, W_s = 2^(s/2 - %g), %s'
        % (leaves, slow, scale, 'width fixed' if fixed else 'target %d bits' % target)
    )
    print(
        '  reruns: leaf %d, batch %d (e %d, A %.1f); t0 / QT %.1f; log2 of the extractor time / QT %.1f'
        % (Sl, Sb, e, A, t0, time)
    )
    print('  digests of %d bytes give %.1f bits; with 256-bit hashes in the statement %.1f' % (width, -bits, counted))
    for name, size in ('12 rounds', 61900), ('24 rounds', 87700):
        print(
            '  kept per leaf, %s: %d + %.0f = %.0f bytes' % (name, 4 * width, size / leaves, 4 * width + size / leaves)
        )


if __name__ == '__main__':
    linked_releases()
    one_run()
    nested_batches()
    nested_batches(scale=1.5)
    nested_batches(slow=10, fixed=52)
    nested_batches(slow=10)
