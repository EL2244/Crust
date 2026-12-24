#!/usr/bin/env python3
"""The parameter sets of Section I: digest bounds, widths, thresholds, errors and sizes."""

from decimal import Decimal, getcontext
from functools import cache
from math import ceil, comb, exp, lgamma, log, log2, pi, sqrt

q = 2**51 - 45055
nu = 3072  # total dimension
s_x, b0, x_G = 5.5, 2**30, 130 * log(2)
g = ceil(sqrt(q))

eta, s_star = 2.37, 3.19  # constants of Section A
eps = 4.01 * exp(-2 * pi**2 * eta**2)
s0_2 = s_star**2 + 1 / (eta**-2 - s_star**-2)
sp_2 = 1 / (1 / s0_2 - s_x**-2)
r = sqrt(sp_2 / (1 - eta**2 / sp_2))

# name, d, L, C, then the chosen k, b, log2 Delta_c, log2 Delta_K, and the bits stored per entry of a column
SETS = [
    ('first', 1024, 1, 128, 9, 5.64e7, 4, 11, 34),
    ('second', 256, 2, 128, 10, 6.71e7, 4, 10, 32),
    ('third', 1024, 2, 64, 14, 6.71e7, 4, 10, 34),
    ('fourth', 1024, 2, 128, 13, 5.64e7, 3, 8, 34),
]


@cache
def upsilon(a, x):
    lo, hi = 1, 100
    for _ in range(80):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if a / 2 * (mid - 1 - log(mid)) < x else (lo, mid)
    return hi


def gs(a):
    return s_x * sqrt(upsilon(a, x_G) * a)


def rd(delta, a, x_R):
    return sqrt(a * (1 + delta / q) * (delta**2 + 2) / 12 + delta**2 / 4 * sqrt(a * x_R / 2))


def digest_bounds(d, L, k, b):
    """B_v, B_lambda and B_M of Lemma 7."""
    bb, dp = ceil(q / b), 2 * d - 1
    pv, pl = dp * (bb * bb + b + 1) / 4, L * dp * (b * b + b) / 4 + b0 * b0 / 4
    T, x = L * nu * pv + nu * pl, log(6 * (2 * d) ** L)
    return (
        sqrt(upsilon(L * nu, x) * L * nu * pv),
        sqrt(upsilon(nu, x) * nu * pl),
        32 / 31 * sqrt(upsilon(T / (k * max(pv, pl)), x + k * log(9)) * T),
    )


def scheme(d, L, C, k, b, lc, lk, u=3, x_R=24 * log(2), sigma=1):
    """Theorem 1: the width s_f, the threshold, the false-alarm terms and the message length."""
    Bv, Bl, Bm = digest_bounds(d, L, k, b)
    kw, nw = k + u - 1, 2 * (C + u - 1)
    nk, Bw = nw * kw, sqrt(2 * C) * (g + 1) / 2
    sf = r * sqrt(Bm**2 + u**2 * Bw**2)
    beta = (
        sigma * ((gs(L * nu) + rd(2**lc, L * nu, x_R)) * Bv + gs(nu) * Bl)
        + sigma * (gs(nk) + rd(2**lk, nk, x_R)) * sqrt(u) * Bw
        + sf * sqrt(2 * (x_G + log(2 * k)))
    )
    first = L * log2(2 * d) + k * log2((2 * beta + 1) / q)
    parts = L * nu * (51 - lc), nk * (51 - lk), 51 * k
    return dict(
        B=(Bv, Bl, Bm),
        sf=sf,
        beta=beta,
        first=first,
        alarm=log2(2**first + 2 * exp(-x_R)),
        parts=parts,
        bytes=ceil(sum(parts) / 8),
        masks=ceil(nw / (d // kw)),
        draws=(1 + L) * nu + nk,
    )


def overflow(rows, mean, C):
    """First term of p_0 in Lemma 10, for a set of rows * mean members."""
    N, p = rows * mean, 1 / rows
    term = lambda j: exp(lgamma(N + 1) - lgamma(j + 1) - lgamma(N - j + 1) + j * log(p) + (N - j) * log(1 - p))
    return rows * sum(term(j) for j in range(C, C + 400))


def table_distance():
    """Statistical distance from exact of the sampler in ring.h, whose table holds Pr[|x| >= i] to 63 bits."""
    getcontext().prec = 60
    mass = [(2 if i else 1) * (-Decimal(i * i) / (2 * Decimal(s_x) ** 2)).exp() for i in range(200)]
    tail = [sum(mass[i:]) / sum(mass) for i in range(201)]
    error = [(t * 2**63).to_integral_value() / 2**63 - t for t in tail]
    return float(sum(abs(error[i] - error[i + 1]) for i in range(200)) / 2)


def shortest(d, L, C, target, **kw):
    """Shortest message with false alarms below 2^-target, over k, b = 2^(i/4) and powers of two for the roundings."""
    best = None
    for k in range(4, 60):
        for i in range(100, 108):
            for lc in range(1, 8):
                for lk in range(4, 16):
                    s = scheme(d, L, C, k, round(2 ** (i / 4)), lc, lk, **kw)
                    if s['beta'] < q / 2 and s['alarm'] < -target and (best is None or s['bytes'] < best):
                        best = s['bytes']
    return best


if __name__ == '__main__':
    print('log2 epsilon %.2f, s_0 %.2f, r %.2f' % (log2(eps), sqrt(s0_2), r))
    print('root %d bytes' % ceil(nu * log2(q / b0 + 1) / 8))
    dist = table_distance()
    print('63-bit table of width s_x: log2 distance from exact %.1f' % log2(dist))
    stored = {}
    for name, d, L, C, k, b, lc, lk, bits in SETS:
        s, rows, n = scheme(d, L, C, k, b, lc, lk), (2 * d) ** L, nu // d
        mean = max(m for m in range(1, C) if overflow(rows, m, C) < 0.01)
        row_bytes = (nu * bits + 3 * C * 51) / 8
        stored[name] = rows * mean, rows * row_bytes, s['bytes']
        a = (n + L * n + s['masks']) * d
        print(
            '%s set: rows 2^%d, mean tags %d, members 2^%.1f, mask columns %d'
            % (name, log2(rows), mean, log2(rows * mean), s['masks'])
        )
        print(
            '  B_v, B_lambda, B_M / 1e10: %.2f, %.2f, %.2f; s_f / 1e12 %.3f; 2 beta / q %.3f'
            % (*(x / 1e10 for x in s['B']), s['sf'] / 1e12, 2 * s['beta'] / q)
        )
        print(
            '  log2: first term of eps_c %.2f, eps_c %.2f, (3a + 2k) eps %.1f, overflow %.1f, second term of p_0 %.1f, false input %.1f'
            % (
                s['first'],
                s['alarm'],
                log2((3 * a + 2 * k) * eps),
                log2(overflow(rows, mean, C)),
                log2(rows * mean**2 / (2 * q)),
                log2(mean / q**3),
            )
        )
        print(
            '  message %d bytes (row %d, tag %d, D %d); matrices %.0f kB; stored %.0f bytes per member, %.2f GB in all'
            % (
                s['bytes'],
                *(ceil(p / 8) for p in s['parts']),
                (L * n + s['masks']) * nu * 51 / 8e3,
                row_bytes / mean,
                rows * row_bytes / 1e9,
            )
        )
        print(
            '  values of width s_x %d, log2 distance per message %.1f; at 2^-142 per value, log2 of all statistical terms %.2f'
            % (
                s['draws'],
                log2(s['draws'] * dist),
                log2(4 * exp(-x_G) + (3 * a + 2 * k) * eps + (s['draws'] + k) * 2.0**-142),
            )
        )
    print('Shortest message in kB, by set')
    for label, target, kw in (
        ('as above', 20, {}),
        ('u = 5', 20, dict(u=5)),
        ('false alarms 2^-40', 40, dict(x_R=44 * log(2))),
        ('slack sqrt(337/30)', 20, dict(sigma=sqrt(337 / 30))),
        ('slack sqrt(337/25)', 20, dict(sigma=sqrt(337 / 25))),
    ):
        print(
            '  %s: %s' % (label, ', '.join('%.1f' % (shortest(d, L, C, target, **kw) / 1e3) for _, d, L, C, *_ in SETS))
        )
    members, table, message = stored['fourth']
    epoch, year = 4096 * 75, 365.25 * 86400
    print(
        'At 100 transactions per second: 2^%.1f values (%.1f GB) per epoch; %.0f epochs and %.1f MB of messages per year'
        % (log2(900 * epoch), 900 * epoch * 32 / 1e9, year / epoch, round(year / epoch) * message / 1e6)
    )
    tables = ceil(200 * year / members)
    print(
        '  a year of static nullifiers: 2^%.1f values, %d tables, %.1f MB of messages, %.1f TB stored'
        % (log2(200 * year), tables, tables * message / 1e6, tables * table / 1e12)
    )
