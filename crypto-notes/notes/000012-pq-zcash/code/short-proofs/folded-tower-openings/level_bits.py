#!/usr/bin/env python3
"""Bits of every opening round of the folded towers (Section 6 and Appendix A).

Usage: level_bits.py [levels.tsv]

For each level it chooses a, j and D, or a certificate, and computes the errors of
Theorem 1. Errors are exact fractions, and the targets are asserted on them. Floats
only steer the searches and print. Printed bits are rounded down.
"""
import sys
from collections import namedtuple
from fractions import Fraction
from math import comb, isqrt, log2

Q128 = 2 ** 128       # the field of the batch, block and wallet proofs
Q192 = 2 ** 192       # the field of the history proof and the recursive design
ROOTS = 2             # roots of a sumcheck round
SCALE = 1 << 40       # q * eta is held in units of 1 / SCALE, rounded up


def bits(x):
    """-log2(x), for a fraction of any size."""
    x = Fraction(x)
    shift = x.numerator.bit_length() - x.denominator.bit_length()
    return -(shift + log2(float(x / Fraction(2) ** shift)))


def down(x, digits):
    """x rounded down to the given number of digits, as text."""
    return '%.*f' % (digits, int(x * 10 ** digits + 1e-7) / 10 ** digits)


def ceil_div(a, b):
    return -(-a // b)


def ceil_root(a, b, i):
    """The least integer u with u^i >= a/b."""
    lo, hi = 0, 1
    while hi ** i * b < a:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid ** i * b >= a:
            hi = mid
        else:
            lo = mid
    return hi


def johnson(n, k, a):
    """Johnson's bound J on the list at agreement a, or None if a^2 <= n(k-1)."""
    gap = a * a - n * (k - 1)
    return n * (a - k + 1) // gap if gap > 0 else None


def points_error(n, A, t, merging):
    return Fraction(A - 1, n) ** t + merging


def points_bits(n, A, t, g, merging):
    return g + bits(points_error(n, A, t, merging))


def one_line(n, a, j, coarse):
    """c of Lemma 1, or the coarser n/(j+1) of the circuit file's Lean development."""
    return Fraction(n, j + 1) if coarse else 1 + (n - a) // (j + 1)


# Way (i): values (Lemma 3).

Values = namedtuple('Values', 'A a j D J eta fold_error')


def least_agreement(n, k, list_size):
    """The least a with J <= list_size."""
    lo, hi = isqrt(n * (k - 1)), n
    while hi - lo > 1:
        a = (lo + hi) // 2
        J = johnson(n, k, a)
        if J is not None and J <= list_size:
            hi = a
        else:
            lo = a
    return hi


def way_values(q, R, l, n, k, tau, budget, roots, coarse):
    """The least A = a + (R-1)j with D + c + roots + q*eta <= budget, over grids of J and D."""
    best = None
    for list_size in sorted({int(2 ** (x / 5)) for x in range(5, 110)}):
        a = least_agreement(n, k, list_size)
        J = johnson(n, k, a)
        for D in sorted({max(1, int(budget / 2 ** (x / 5))) for x in range(3, 60)}):
            # Skip D if the term i = R of eta is already over the budget.
            if 3 * log2(J / D) + tau * log2(l - 1) + log2(q) * (3 - tau) > R * (log2(budget) - log2(q)):
                continue
            eta = sum(ceil_root((q * J) ** 3 * (l - 1) ** tau * (q * SCALE) ** i, D ** 3 * q ** tau, i)
                      for i in range(1, R + 1))
            room = (budget - D - roots) * SCALE - eta      # what is left for c
            if room < 2 * SCALE:
                continue
            j = ceil_div(n * SCALE, room) - 1 if coarse else (n - a) // (room // SCALE)
            c = one_line(n, a, j, coarse)
            assert (D + c + roots) * SCALE + eta <= budget * SCALE
            A = a + (R - 1) * j
            if a >= k + (R + 1) * j and A < n and (not best or A < best.A):
                eta = Fraction(eta, SCALE * q)
                best = Values(A, a, j, D, J, eta, (D + c + roots) / Fraction(q) + eta)
    return best


# Way (ii): unique decoding (Lemma 4).

def way_unique(R, n, k, budget, roots, form):
    """(A, a, j, bad challenges). Form 0 is Lemma 4, form 1 has the weaker constants,
    and form 2 is Theorem 4.9(2) of Arnon, Boneh and Fenzi."""
    def threshold(a):
        if form == 1:
            return 1 + (4 * n - a) // (2 * a - n - k + 1)
        if form == 2:
            return n * (a - k) // ((n - a) * max(2 * a - n - k, 1))
        return 3 * n // (2 * a - n - k + 1)

    a = (n + k + 1) // 2
    while threshold(a) + roots > budget:
        a += 1
    j = 0
    while one_line(n, a, j, form == 1) + roots > budget:
        j += 1
    assert a >= k + (R + 1) * j
    return a + (R - 1) * j, a, j, max(threshold(a), one_line(n, a, j, form == 1))


# Way (iii): the count (Lemma 5).

def is_certificate(n, k, a, omega, d1, d2):
    d0 = k - 1
    unknowns = sum((omega * a - d0 * i) * (d2 + 1 - i) for i in range(d1 + 1))
    equations = n * sum((omega - i) * (d2 + 1 - i) for i in range(omega))
    return omega * a > d0 * d1 and d2 >= max(d1, omega - 1) and unknowns > equations


def lemma5_count(n, k, a, d1, d2):
    """N_0 + d_1 c at j = 0: the bad challenges of a fold in way (iii)."""
    d0 = k - 1
    return 2 * d1 * d2 + Fraction(n - d0, a - d0) * d1 * (1 + 4 * d0 * d2) + d1 * (n - a + 1)


def best_certificate(n, k, a, omega_limit=400):
    """(count, (omega, d1, d2)) for the certificate with the least count that the search finds."""
    d0 = k - 1
    best = None
    for omega in range(1, omega_limit):
        if best and omega > 2 * best[1][0] + 2:
            break
        # unknowns - equations = slope * (d2 + 1) - offset
        slope = omega * a - n * comb(omega + 1, 2)
        offset = -n * comb(omega + 1, 3)
        for d1 in range(1, (omega * a - 1) // d0 + 1):
            term = omega * a - d0 * d1
            slope += term
            offset += term * d1
            if slope > 0:
                d2 = max(d1, omega - 1, offset // slope)
                count = lemma5_count(n, k, a, d1, d2)
                if not best or count < best[0]:
                    best = count, (omega, d1, d2)
    if best:
        assert is_certificate(n, k, a, *best[1])
    return best


# Published bounds: Dao, Kominers and Thaler.

def published_count(n, k, a, d1, d2):
    """The count of their Lemma 5.3, in the exact form of their equation (68)."""
    d0 = k - 1
    psi = 1 + (2 * d0 - 1) * (2 * d1 - 1) + 2 * max(d1 - 2 * d0 - 1, 0)
    return (2 * d1 - 1) * d2 + Fraction(n - d0, a - d0) * (d1 + d2 * psi) + (n - d0 - 1) * d1


def closed_form_omega(n, k, a):
    """The least omega >= 3 with a >= (1 + 1/(2 omega)) sqrt(n(k-1))."""
    return next(w for w in range(3, 10 ** 4) if 4 * w * w * a * a >= (2 * w + 1) ** 2 * n * (k - 1))


def closed_form_count(n, k, a):
    """Their Theorem 5.12: the count at the degrees that the closed form gives."""
    d0 = k - 1
    chi_squared = (2 * closed_form_omega(n, k, a) + 1) ** 2 * n      # chi^2 times 4 d0
    d1 = ceil_root(chi_squared, 4 * d0, 2) - 1
    d2 = ceil_div(chi_squared, 12 * d0) - 1
    return published_count(n, k, a, d1, d2)


# The same level without the values. No list is charged to the claim protocol or the merging.

def balance(n, k, t, g_points, fold_bits, step):
    """Bisect on a until folds and points meet. Returns the best weaker figure and its a."""
    root = isqrt(n * (k - 1))
    lo, hi = root + root // 40, min(n, 4 * root)
    best, best_a = 0, None
    while hi - lo > step:
        a = (lo + hi) // 2
        fold = fold_bits(a)
        points = points_bits(n, a, t, g_points, Fraction(1, Q128))
        if min(fold, points) > best:
            best, best_a = min(fold, points), a
        if fold < points:
            lo = a
        else:
            hi = a
    return best, best_a


def cited_bits(n, k, t, g_points, g_folds):
    """The better of unique decoding, with n bad challenges, and Theorem 5.12."""
    unique = min(g_folds + bits(Fraction(n + ROOTS, Q128)),
                 points_bits(n, (n + k + 1) // 2, t, g_points, Fraction(1, Q128)))
    closed, _ = balance(n, k, t, g_points,
                        lambda a: g_folds + bits((closed_form_count(n, k, a) + ROOTS) / Q128), 1)
    return max(unique, closed)


def list_fold_bits(n, k, a, count, q):
    """A fold on way (iii): count bad challenges, and the sumcheck's roots for each candidate."""
    return bits((count + ROOTS * johnson(n, k, a)) / q)


def lemma5_alone(n, k, t, g_points, g_folds):
    """Bits by Lemma 5 alone, and the agreement that gives them."""
    return balance(n, k, t, g_points,
                   lambda a: g_folds + list_fold_bits(n, k, a, best_certificate(n, k, a, 60)[0], Q128),
                   1 + isqrt(n * (k - 1)) // 4000)


def extra_value_bits(next_list, k, q):
    """The challenge zeta of Theorem 1: k is that of the level above the list."""
    return bits(Fraction(comb(next_list, 2) * (k - 1), q))


# Reports.

class Ranges(dict):
    """The least and greatest value seen under each label."""

    def note(self, label, value):
        least, greatest = self.get(label, (value, value))
        self[label] = min(least, value), max(greatest, value)


def report_wallet(name, k, n, w, seed_pairs, A, t, g, mu, c):
    """The formulas of "Wallet proofs" in Section 5, with H = k/mu and k_2 = k + c*mu - 1."""
    r = seed_pairs - 1
    H = k // mu
    assert A >= k + 3 * r
    seeds = bits(Fraction(w ** seed_pairs * comb(n, k + 2 * r + 1),
                          2 ** (64 * seed_pairs) * comb(A - r - 1, k + r)))
    g_zeta = 4 + (r + H - 1).bit_length()
    # For V the figure lies just below 133, and the margin keeps it from printing as 133.00.
    zeta = g_zeta + bits(Fraction(H + r - 1, Q128 - 2 ** 64)) - 2e-7
    points = points_bits(n, max(A, k + c * mu - 1 + r), t, g, Fraction(t, Q128))
    at_johnson = points_bits(n, isqrt(n * (k - 1)) + 1, t, g, 0)
    print('leaf', name, 'seeds', down(seeds, 2), 'zeta', down(zeta, 2), 'points', down(points, 2),
          'Johnson', down(at_johnson, 1))


def meets_target(n, A, t, g):
    """Do t columns give the points 132 bits?"""
    return points_error(n, A, t, Fraction(1, Q128)) <= Fraction(2 ** g, 2 ** 132)


def report_values_level(name, level, R, l, n, k, t, g_points, g_folds, tau, k_above, ranges):
    """One level on way (i). Returns whether one column fewer would do."""
    budget = 1 << (g_folds - 4)          # bad challenges allowed at 132 bits
    merging = Fraction(1, Q128)
    chosen = way_values(Q128, R, l, n, k, tau, budget, ROOTS, False)
    # The circuit file's development charges four roots at level 0 of the block proof.
    coarse = way_values(Q128, R, l, n, k, tau, budget, 4 if R == 8 else ROOTS, True)
    assert meets_target(n, chosen.A, t, g_points) and meets_target(n, coarse.A, t, g_points)
    assert chosen.fold_error <= Fraction(2 ** g_folds, 2 ** 132)

    alone, a = lemma5_alone(n, k, t, g_points, g_folds)
    count, certificate = best_certificate(n, k, a, 60)
    J = johnson(n, k, a)
    figures = {
        'samples': g_folds + bits(chosen.eta),
        'fold': g_folds + bits(chosen.fold_error),
        'points': points_bits(n, chosen.A, t, g_points, merging),
        'coarse': points_bits(n, coarse.A, t, g_points, merging),
        't-1': points_bits(n, chosen.A, t - 1, g_points, merging),
        'cited': cited_bits(n, k, t, g_points, g_folds),
        'onlyC': alone,
        'ratio': chosen.A / (n * k) ** .5,
        'cap of the 1.5 Johnson radius': g_points + t * log2(n / k) / 3,
        'list': J,
        'foldC': g_folds + list_fold_bits(n, k, a, count, Q128),
        'fold5.3': g_folds + list_fold_bits(n, k, a, published_count(n, k, a, *certificate[1:]), Q128),
    }
    figures['fold5.3 - foldC'] = figures['fold5.3'] - figures['foldC']
    if k_above:                          # level 0 has no extra value
        figures['value'] = extra_value_bits(J, k_above, Q128)
    for label, value in figures.items():
        ranges.note(label, round(value, 4))

    print('|', name, level, '|', R, '|', l, '|', n.bit_length() - 1, '|', k, '|', t, '|', g_points, g_folds,
          '|', tau, '|', chosen.a, chosen.j, chosen.D, chosen.J,
          '|', *(down(figures[x], 2) for x in ('samples', 'fold', 'points')),
          '| coarse', down(figures['coarse'], 2), 't-1', down(figures['t-1'], 2),
          'cited', down(figures['cited'], 1), 'onlyC', down(alone, 1), 'ratio', down(figures['ratio'], 4),
          '| a', a, 'cert', certificate, 'list', J,
          'value', down(figures['value'], 1) if k_above else 'none',
          'foldC', down(figures['foldC'], 2), 'fold5.3', down(figures['fold5.3'], 2))
    return meets_target(n, chosen.A, t - 1, g_points)


def report_unique_level(name, level, R, n, k, t, g_points, g_folds):
    """One level on way (ii), in three forms. Returns whether one column fewer would do in form 0."""
    cited = cited_bits(n, k, t, g_points, g_folds)
    spare = []
    for form in (0, 1, 2):
        chosen = way_unique(R, n, k, 1 << (g_folds - 4), ROOTS, form)
        A, bad = chosen[0], chosen[3]
        assert meets_target(n, A, t, g_points)
        points = [points_bits(n, A, t - fewer, g_points, Fraction(1, Q128)) for fewer in (0, 1, 2)]
        print('|', name, level, 'U form', form, chosen,
              'fold', down(g_folds + bits((bad + ROOTS) / Fraction(Q128)), 3), 'points', down(points[0], 3),
              't-1', down(points[1], 2), 't-2', down(points[2], 2), 'cited', down(cited, 1))
        spare.append(meets_target(n, A, t - 1, g_points))
    return spare[0]


History = namedtuple('History', 'level n k t g a certificate')


def report_history(levels):
    for i, (level, n, k, t, g, a, certificate) in enumerate(levels):
        last = i == len(levels) - 1
        next_list = 1 if last else johnson(levels[i + 1].n, levels[i + 1].k, levels[i + 1].a)
        merging = Fraction((t + 1) * next_list, Q192)
        assert is_certificate(n, k, a, *certificate)
        count = lemma5_count(n, k, a, *certificate[1:])
        assert points_error(n, a, t, merging) <= Fraction(2 ** g, 2 ** 140)
        assert (count + ROOTS * johnson(n, k, a)) / Q192 <= Fraction(1, 2 ** 140)
        best_count, best = best_certificate(n, k, a)
        closed = closed_form_count(n, k, a)
        print('history', level, 'n', n, 'k', k, 'a', a, 'list', johnson(n, k, a), 'cert', certificate,
              'lgN', down(-bits(count), 2), 'fold', down(list_fold_bits(n, k, a, count, Q192), 1),
              '(best cert %s %s)' % (best, down(list_fold_bits(n, k, a, best_count, Q192), 1)),
              'value', 'none' if last else down(extra_value_bits(next_list, k, Q192), 1),
              'points', down(points_bits(n, a, t, g, merging), 2),
              't-1', down(points_bits(n, a, t - 1, g, 0), 2),
              '| closed form: omega', closed_form_omega(n, k, a), 'lgN', down(-bits(closed), 2),
              'fold', down(list_fold_bits(n, k, a, closed, Q192), 1),
              '| unique decoding', down(points_bits(n, (n + k + 1) // 2, t, g, 0), 1),
              'ratio', down(a / (n * k) ** .5, 3))


def tune(x, count, lo, step):
    """Lower a from the listed agreement until the folds fall to the points."""
    hi = x.a
    while hi - lo > step:
        a = (lo + hi) // 2
        if list_fold_bits(x.n, x.k, a, count(a), Q192) < points_bits(x.n, a, x.t, x.g, 0):
            lo = a
        else:
            hi = a
    return hi


def report_history_tuned(levels):
    """Folds and points balanced. With lists below 2^12, the extra value keeps
    192 - 23 - 15 bits and the claim protocol 192 - 31 - 12."""
    for x in levels:
        n, k = x.n, x.k
        a = tune(x, lambda a: best_certificate(n, k, a, 700)[0],
                 isqrt(n * (k - 1)) * 201 // 200, 1 + x.a // 3000)
        count, certificate = best_certificate(n, k, a, 700)
        assert johnson(n, k, a) < 2 ** 12
        print('history', x.level, 'tuned a', a, certificate, 'list', johnson(n, k, a),
              'fold', down(list_fold_bits(n, k, a, count, Q192), 1),
              'points', down(points_bits(n, a, x.t, x.g, Fraction((x.t + 1) * 2 ** 12, Q192)), 2))
    for x in levels:                     # the same with the closed form
        n, k = x.n, x.k
        a = tune(x, lambda a: closed_form_count(n, k, a), isqrt(n * (k - 1)) * 1001 // 1000, 1)
        assert johnson(n, k, a) < 2 ** 14
        print('history', x.level, 'tuned a, closed form:', a, 'list', johnson(n, k, a),
              'fold', down(list_fold_bits(n, k, a, closed_form_count(n, k, a), Q192), 1),
              'points', down(points_bits(n, a, x.t, x.g, Fraction((x.t + 1) * 2 ** 14, Q192)), 2),
              '| Lemma 5 there: fold', down(list_fold_bits(n, k, a, best_certificate(n, k, a, 700)[0], Q192), 1))


def report_running_example():
    """Level 1 of format 5 (Sections 1 and 4)."""
    n, k = 2 ** 21, 44288
    x = way_values(Q128, 4, 20, n, k, 7, 8192, ROOTS, False)
    print('worked level: A a j D J', tuple(x[:5]), 'c', one_line(n, x.a, x.j, False),
          'q eta', down(float(x.eta * Q128), 1), 'column bits', down(log2(n / (x.A - 1)), 4))
    count, certificate = best_certificate(n, k, x.A, 1500)
    print('worked level, by Lemma 5 at the same agreement: cert', certificate,
          'log2 of bad challenges', down(-bits(count), 1))


def report_recursive_design():
    """Level 0 of Pool and Seal ("Other folded levels" in Section 6)."""
    for name, n, k, a, t, g in (('Pool', 393216, 15872, 79159, 48, 21), ('Seal', 589824, 7936, 69590, 36, 21)):
        count, certificate = best_certificate(n, k, a, 700)
        print(name, n, k, a, certificate, 'fold', down(list_fold_bits(n, k, a, count, Q192), 1),
              'points', down(points_bits(n, a, t, g, 0), 2), 'list', johnson(n, k, a))


def main():
    ranges, spare, history = Ranges(), [], []
    k_above = None
    for line in open(sys.argv[1] if len(sys.argv) > 1 else 'levels.tsv'):
        if line[0] == '#':
            continue
        kind, *fields = [int(v) if v.isdigit() else v for v in line.split()]
        if kind == 'leaf':
            report_wallet(*fields)
        elif kind == 'level':
            name, level, R, l, n, k, t, g_points, g_folds, samples, coded = fields
            if samples:
                spare.append(report_values_level(name, level, R, l, n, k, t, g_points, g_folds,
                                                 samples - 3 * coded, k_above if level else None, ranges))
            else:
                spare.append(report_unique_level(name, level, R, n, k, t, g_points, g_folds))
            k_above = k
        elif kind == 'history':
            level, k, t, log_stratum, g, a, _, _, *certificate = fields
            history.append(History(level, t << log_stratum, k, t, g, a, tuple(certificate)))
    print(ranges)
    print('levels with t-1 at least 132 bits:', sum(spare), 'of', len(spare))
    report_history(history)
    report_history_tuned(history)
    report_running_example()
    print('history claim protocol, list 33 times degree 2^31:', down(bits(Fraction(33 * 2 ** 31, Q192)), 1))
    report_recursive_design()


if __name__ == '__main__':
    main()
