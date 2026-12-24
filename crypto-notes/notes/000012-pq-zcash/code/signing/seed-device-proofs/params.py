# Round errors, tweak and call counts, proof bytes and the random-oracle bounds of the three parameter sets.
from math import ceil, comb, factorial, log2, sqrt
from fractions import Fraction as Fr


def lg(x):
    "log2 of a positive rational of any size"
    f = lambda n: log2(n) if n < 2**60 else n.bit_length() - 60 + log2(n >> (n.bit_length() - 60))
    return f(x.numerator) - f(x.denominator)


q = 2**192  # size of the challenge field
g = 10  # bits of proof of work
p = 2.0**-256
calls = {32: 9034, 33: 9269, 36: 9973}  # calls in a session, with 2^g tries of the nonce (device/measure.out)
for t in (32, 33, 36):
    k = t + 45
    N = 32 * t
    best = None
    for a in range(k - 1, 200):  # the threshold a_0 that minimizes the round error (Lemmas 3 and 4)
        f, r = divmod(a, t)
        P = Fr((f + 1) ** r * f ** (t - r), 32**t)
        e1 = Fr(comb(N, k + 1) * 12**3, q**3 * max(1, comb(a, k)))
        e2 = (P + Fr(3, q)) / 2**g
        e = max(e1, e2, Fr(255, q))
        if best is None or e < best[0]:
            best = (e, a, e1, e2, P)
    e = best[0]
    ch = 5 + 2 * t + -(-9 * k // 8) + -(-3 * k // 8) + 51
    nu = 5 * N + N // 2 + ch
    kv = ch + 3 + 7 * t
    size = 320 + 128 * t + 72 * k + 24 * 84 + 24 * k + 240 + 8 + 384 * t
    print(
        't',
        t,
        'k',
        k,
        'N',
        N,
        'a0',
        best[1],
        'eps1 %.2f openings %.2f eps %.2f' % (lg(best[2]), lg(best[4]), lg(e)),
        'chain',
        ch,
        'tweaks',
        nu,
        'kV',
        kv,
        'bytes',
        size,
    )
    print(
        '  sets in Lemma 3: %.1f; 2^64 sessions charged eps for each tweak: %.1f'
        % (lg(Fr(comb(N, k + 1))), 64 + log2(nu) + lg(e))
    )
    # Theorem 5: the terms without queries
    for s in (30, 64, 94, 104):
        S = 2**s
        c = Fr(nu * S * S, 2**256)
        w = Fr(17 * S, q) + Fr(30 * S * S, 2**256)
        print('  classical S=2^%d: Lemma 5 %.2f Lemma 7 %.2f sum %.2f' % (s, lg(c), lg(w), lg(c + w)))
    # least work (Q+S) over the oracle terms times 256/255; f=2 is Proposition 6 with 256 bits of fresh randomness
    for s, f in ((0, 1), (64, 1), (104, 1), (64, 2), (104, 2)):
        S = f * 2**s if s else 0
        A = lambda Q: (
            Q * e + Fr(Q * Q, 2**257) + Fr(7 * Q * S + (nu + 30) * S * S + (f - 1) * 4**s, 2**256) + Fr(17 * S, q)
        ) * Fr(256, 255)
        print(
            '  classical S=2^%d f=%d: least work/advantage %.2f'
            % (s, f, min(log2(Q + S // f) - lg(A(Q)) for Q in [2 * kv] + [2**l for l in range(11, 129)]))
        )
    # opened accounts: the other sessions' calls, without the tries of the nonce, count as queries in Lemma 7
    n = calls[t] - 2**g
    S = 2**104
    A = lambda Q: (
        Q * e + Fr(Q * Q, 2**257) + Fr(7 * Q * S + (nu + 30 + 2 * n) * S * S, 2**256) + Fr(17 * S, q)
    ) * Fr(256, 255)
    print(
        '  opened accounts, S=2^104: calls per session %.2f, added term %.2f, least work/advantage %.2f'
        % (
            log2(n),
            lg(Fr(2 * n * S * S, 2**256)),
            min(log2(Q + S) - lg(A(Q)) for Q in [2 * kv] + [2**l for l in range(11, 129)]),
        )
    )
    # Theorem 7
    ef = 2.0 ** lg(e)
    L8 = lambda Q, S: 6 * (Q * sqrt(ef + (Q / 2 + 2 * S) * p) + nu * S * sqrt((Q + 2 * S) * p)) ** 2 + 8 * kv * p
    L9 = lambda Q, S: 32 * Q * sqrt(S * p) + (4 * kv + 28) * sqrt(Q * S * p) + (kv + 7) * S * S * p + 34 * S / q
    for s in (None, 30, 64, 70):
        S = 2.0**s if s else 0.0
        B = lambda l: L8(2.0**l, S) + L9(2.0**l, S)
        half = next(x / 10 for x in range(100, 900) if B((x + 1) / 10) > 0.5)
        print(
            '  quantum S=%s: at 2^64 queries Lemma 8 %.1f Lemma 9 %s; at 2kV queries %.1f; sum reaches 1/2 at %.1f'
            % (
                '2^%d' % s if s else '0',
                log2(L8(2.0**64, S)),
                '%.1f' % log2(L9(2.0**64, S)) if s else '-',
                log2(B(log2(2 * kv))),
                half,
            )
        )
    print(
        '  quantum, 2kV queries: sum reaches 1/2 at S=2^%.1f'
        % next(
            x / 10 for x in range(100, 1280) if L8(2 * kv, 2 ** ((x + 1) / 10)) + L9(2 * kv, 2 ** ((x + 1) / 10)) > 0.5
        )
    )
    U = 2**11
    Q = S1 = 2.0**64
    S = U * S1
    opened = (
        U * (L9(Q, S1) + (4 * kv + 28) * (sqrt((Q + calls[t] * S) * S1 * p) - sqrt(Q * S1 * p))) + 2 * n * S * S * p
    )
    print(
        '  quantum, opened accounts, U=2^11 with 2^64 sessions each, 2^64 queries: in place of Lemma 9 %.1f'
        % log2(opened)
    )
    # the cost of recording (Lemma 6 of the quantum tower theorem), for 832-bit inputs and 256-bit values
    T = Q + calls[t] * S1
    mu = ceil(log2(T))
    a = 832
    r = 3 * mu + 28
    kk = r - mu
    W = kk + a + 257
    nb = next(b for b in range(1, 999) if factorial(b) >= 2 ** (2 * mu + 27))
    sq = 2 * a * r + 2 * nb * (r * r + 4 * r) + nb * (20 * kk + 8 * W + 40) + 3 * mu + 2 * a + 11 * 256 + kk + 64
    print(
        '  quantum S=2^64: database %.1f; recording in gates: quantum RAM %.1f (calls of 2^15 gates %.1f), plain %.1f'
        % (log2(T), log2(T * sq), log2(T * sq) - 15, log2((11 * a + 256 + 20) * T * T))
    )
    for s in (2, 3, 4):
        print('  distinct columns in', s, 'proofs %.1f' % (N * (1 - (31 / 32) ** s)))
print('no nonce works: %.1f' % (2**17 * log2(1 - 2**-10)))
print('bits in the stop index %.2f, sessions for 256 bits %.1f' % (log2(28), 256 / log2(28)))
print('192 compared bits at 182 nodes: classical %.1f, quantum %.1f' % ((192 - log2(182)) / 2, (192 - log2(182)) / 3))
width = lambda nodes: next(w for w in range(192, 257) if nodes * 8 / 3 * 2.0 ** (192 - w) < 2**-5)
print('least width with (8/3) q^3 / 2^w below 2^-5 at q=2^64: %d, or %d with a factor of 182' % (width(1), width(182)))
