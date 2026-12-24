"""Checks the statements of writeup/signing-time.md and prints the probabilities that the loops of ML-DSA reach their limits."""
import os, random, sys
from fractions import Fraction
from math import comb, log2

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../vectors'))
from rare import SETS, Key, Q as q, ball, centred, dot, split, wide as spread

random.seed(1)
decompose = lambda r, gamma2: split(r % q, gamma2)
bits = lambda p: log2(p.numerator) - log2(p.denominator)
fewer = lambda n, p: sum(comb(n, j) * p ** j * (1 - p) ** (n - j) for j in range(256))


def ball_short(length, tau):
    """The probability that SampleInBall needs more than length bytes."""
    left = [Fraction(0)] * tau + [Fraction(1)]
    for _ in range(length - 8):
        left = [left[n] * Fraction(max(n - 1, 0), 256) * (n > 0) + (left[n + 1] * Fraction(256 - n, 256) if n < tau else 0) for n in range(tau + 1)]
    return sum(left[1:])


for N, (k, l, eta, tau, gamma1, m, omega, tilde) in SETS.items():
    gamma1, gamma2, beta = 2 ** gamma1, (q - 1) // m, tau * eta
    assert all(sum(abs(y + e) < gamma1 - beta for y in range(1 - gamma1, gamma1 + 1)) == 2 * (gamma1 - beta) - 1 for e in (-beta, 0, beta))
    near = {(j * gamma2 + e) % q for j in range(m + 1) for e in range(-2 * beta - 2, 2 * beta + 3)}
    for e in range(-beta, beta + 1):
        for w in near if abs(e) in (0, 1, beta - 1, beta) else random.sample(sorted(near), 500):
            (w1, w0), (r1, r0) = decompose(w, gamma2), decompose(w - e, gamma2)
            assert (abs(w0 - e) < gamma2 - beta) == (abs(r0) < gamma2 - beta)
            assert abs(r0) >= gamma2 - beta or (r1, r0) == (w1, w0 - e)

    # The outcomes of an attempt in which z passes, as the code computes them and from z, c and t alone.
    key = Key(N, bytes(32))
    A, s, t0 = key.A, key.s1 + key.s2, key.t0
    t = [spread(dot(A[i] + [1], s[:l] + [s[l + i]])) for i in range(k)]
    for _ in range(40):
        c = [spread(ball(random.randbytes(tilde), tau))]
        z = [[random.randint(beta + 1 - gamma1, gamma1 - beta - 1) for _ in range(256)] for _ in range(l)]
        y = [spread(x - e for x, e in zip(z[j], dot(c, [s[j]]))) for j in range(l)]
        for i in range(k):
            parts, ct = [decompose(x, gamma2) for x in dot(A[i], y)], [centred(x) for x in dot(c, [t0[i]])]
            low = [p[1] - centred(e) for p, e in zip(parts, dot(c, [s[l + i]]))]
            r = [x - e for x, e in zip(dot(A[i], map(spread, z)), dot(c, [t[i]]))]
            passes = max(map(abs, low)) < gamma2 - beta
            assert passes == all(abs(decompose(x, gamma2)[1]) < gamma2 - beta for x in r)
            assert not passes or all((x + e > gamma2 or x + e < -gamma2 + (p[0] != 0)) == (decompose(v, gamma2)[0] != decompose(v + e, gamma2)[0])
                                     for p, x, e, v in zip(parts, low, ct, r))

    # The last two checks, for low bits uniform on the accepted values, and t0 uniform as in a generated key or at random ends of its range.
    def passes_late(values):
        c = [spread(ball(random.randbytes(tilde), tau))]
        ct = [abs(centred(x)) for _ in range(k) for x in dot(c, [spread(random.choices(values, k=256))])]
        hints = [1] + [0] * omega  # the distribution of their number, up to omega
        for p in (max(e - beta - 1, 0) / (2 * (gamma2 - beta) - 1) for e in ct):
            hints = [a * (1 - p) + b * p for a, b in zip(hints, [0] + hints)]
        return sum(hints) * (max(ct) < gamma2)

    usual, extreme = (sum(passes_late(values) for _ in range(1000)) / 1000 for values in (range(-4095, 4097), (-4095, 4096)))

    pz, pr = Fraction(2 * (gamma1 - beta) - 1, 2 * gamma1) ** 256, Fraction(m // 2 * (2 * (gamma2 - beta) - 1), q) ** 256
    print(f'ML-DSA-{N}: a polynomial fails with probability {float(1 - pz):.3f} (z), {float(1 - pr):.3f} (low bits); an attempt '
          f'{float(1 - pz ** l):.3f}, {float(1 - pr ** k):.3f}, and {1 - usual:.3f} after both')
    early = float(pz ** l * pr ** k)
    for name, ours, least, p in (
            ('bytes for an entry of A', 1008, 894, lambda n: bits(fewer(n // 3, Fraction(q, 2 ** 23)))),
            ('bytes for an entry of s', 544, 481, lambda n: bits(fewer(2 * n, Fraction(15 if eta == 2 else 9, 16)))),
            ('bytes for the challenge', 272, 221, lambda n: bits(ball_short(n, tau))),
            ('attempts, t0 uniform', 1024, 814, lambda n: n * log2(1 - early * usual))):
        print(f'  {ours} {name}: 2^{p(ours):.0f}; {least} (FIPS 204, appendix C): 2^{p(least):.0f}')
    print(f'  1024 attempts, t0 at random ends of its range: 2^{1024 * log2(1 - early * extreme):.1f}')
    assert (1 - early * usual) ** 1024 < 2 ** -319 and (1 - early * extreme) ** 1024 > 2 ** -23
    assert 1025 * l + 16 < 2 ** 16
