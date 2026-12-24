# Round errors of each parameter set, in bits after grinding (exact binomials, sums of logarithms),
# the side conditions, and the other figures that follow from the parameters alone.
from math import comb, factorial, log2, gcd, ceil
from fractions import Fraction as Fr
from sets import SETS, irreducible, cap, opening_threshold

GP = 12  # grinding bits of the pin and projection rounds


def lg(x):
    return log2(x.numerator) - log2(x.denominator)


def lsum(xs):
    m = max(xs)
    return m + log2(sum(2 ** (x - m) for x in xs))


def weight(L, n, s, u):
    return -2 * L * (s + u) + u * log2(n) - log2(factorial(u)) + lg(1 + Fr(2 * n, 4 ** L))


def heavy_norm(L, n, t0, m):
    return max([s for s in range(t0) for u in range(t0 - s) if weight(L, n, s, u) > -m], default=0)


def pin_and_projection(lam, L, D, k, r, n, a, t, t0, m):
    """log2 of the two errors of Theorem 1, the second with the factor of Theorem 2."""
    Q, d, mu, mp = 2 ** L, k - 1, Fr(1, 2 ** m), Fr(4, 2 ** lam)
    cn = {j: comb(n, j) for j in range(d, a + 1)}
    terms = []
    for u in range(t0):
        for s in range(t0 - u):
            c = (s + 1) * L - log2(Q - 1) + log2(cn[k + s]) - log2(comb(a - u, k + s))
            if a - u >= k + 2 * s:
                c = min(c, log2(cn[k + 2 * s]) - log2(comb(a - u, k + 2 * s)))
            terms.append(c + min(0, weight(L, n, s, u) + m))
    pin = lsum([1 - L * t / 2, 2 * lsum(terms) + log2(k + 2 * t0 - 3 + r - 1) - L * t,
                log2(r - 1) - L * t - lg(mp) + log2(comb(n, 2)) + log2(sum(cn[d + j] for j in range(t0)))])
    proj = Fr(cn[d] * comb(n, t0), comb(a, d) * Q ** (2 * t0)) + mp + Fr(162, 100) * mu + (1 + Fr(2 * n, Q * Q)) / Q ** (2 * D)
    return pin, lg(proj / (1 - Fr(2, Q)))


if __name__ == '__main__':
    for name, st, calls, lam, nl, L, D, k1, k2, r, n0, h, q, a, t, t0, m in SETS:
        n, k0, kap, nu = n0 << h, k1 * k2, L * D, (calls - 1).bit_length()
        k, e0, s0 = k0 + q + 1, q // k2 + 1, heavy_norm(L, n, t0, m)
        pin, proj = pin_and_projection(lam, L, D, k, r, n, a, t, t0, m)
        thr = lambda c: min(2 ** 64, (15 << (60 + kap - lam)) // c)
        fold = 2 * k1 - 2 + e0 + s0
        alg = min(64 - log2(thr(c)) + kap - log2(c) + log2(1 - 2 * 2. ** (-kap / 2)) for c in (1, 2, nu + 1, fold))
        gr = 64 - log2(opening_threshold(lam, n, q, a))
        opening = gr + log2(comb(n, q)) - log2(comb(a - 1, q))
        # The page's side conditions, and two more: 64 < kappa <= 128 gives seven Frobenius rounds, and when
        # gcd(t, L) = 1 an irreducible binary polynomial of degree t stays irreducible over F.
        side = (k - 1 + t0 <= a and t0 <= t and k1 >= 2 * D and k1 % D == 0 and (k1 - D) * (k2 - 3) >= q and
                2 * (k0 + 1) >= t and n <= 2 ** L and s0 < D and 64 < kap <= 128 and gcd(t, L) == 1)
        ok = side and min(GP - pin, GP - proj, alg, opening) >= lam + .09
        sib, passing, mean = cap(n0, h, q)
        guess = log2(comb(n, q)) - log2(comb(k - 1, q))
        print(name, 'calls', calls, 'lambda', lam, 'n', n, 'k', k, 'r', r, 'q', q, 's0', s0, '| registered', ok)
        print('  errors: pin %.2f projection %.2f algebraic %.2f opening %.2f | grinding: opening %.2f fold %.1f steps 2-4 up to %.1f'
              % (GP - pin, GP - proj, alg, opening, gr, 64 - log2(thr(fold)), 64 - log2(thr(max(2, nu + 1)))))
        print('  polynomial candidates 2^%.0f | Johnson a %.0f, openings %d | interpolation 2^%.1f | without t, k in the transcript %.1f bits'
              % (log2(comb(n, k)) - log2(comb(a, k)), (n * k) ** .5, ceil((lam + .1 - gr) / (.5 * log2(n / k))), gr + guess,
                 log2(comb(q, 2)) + 2 * log2(n / k)))
        Q, low = 2 ** L, sorted(e for e in range(k0) if e % k2 > 2)[:q]
        abort = log2(2 * t / Q + q * (1 / Q + 1 / Q ** 2) / (1 - 2 / Q))
        print('  an attempt aborts with probability below 2^%.1f | rank of the positions fails below 2^%.1f | (G) at xi fails below 2^%d'
              % (abort, log2(sum(low) / (n - q)), 1 + L * (2 * max(0, t - k0 - 1) - 1 - t)))
        print('  hiding 2^%.1f | singular T 2^%.1f | bound on (G) 2^%.1f | digests: cap %d, admits %.2f, mean %.1f'
              % ((3 + log2(n) - 256) / 2, log2(q) - L, log2(2 * t) - L, sib, passing, mean), flush=True)
    print('X^256+X^10+X^5+X^2+1 irreducible', irreducible(256, [10, 5, 2]))
