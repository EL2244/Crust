# certify.py: bounds the unmarked rounds of each shape, and keeps the shapes whose errors are all at most
# 2^-(125 + gp), where gp is field 9 of the shape (7 gives the page's 2^-132).
#
# Usage: python3 certify.py shapes.txt [more_shapes.txt ...] [certified.h]
#
# Each line of a shape file is "name shape rows". The shape is the string that layout.h's shp() parses (see
# README.md), and rows is the number w of rows of the first table. For each line the tool prints the name, whether
# the shape passes, and each round's error as -log2 of it, to two decimals. The rounds are those of Theorem 3:
#   pin   the l samples              gam   (zeta, gamma)          q    the q positions
#   A     the l_A samples            B     the l_B samples
#   gam2  the second gamma           q2    the q' positions
# A shape without a second table (field 15 is 0) has only the first three.
# If the last of several arguments ends in .h, the shapes that pass are written to it as the table CERT, which
# layout.h's gate() reads. The exit status is 0 whether or not the shapes pass.
#
# Fields of the shape string that are used here (names as in layout.h):
#   0 J, 1 q, 2 tx = 32*D1 + trees of the first table, 3 tree depth, 4 l, 5 a, 6 g_q, 7 circuit id,
#   8 log2 kappa, 9 gp, 10..14 fixed to 1,0,0,0,4, 15 J', 16 log2 kappa', 17 q', 18 tx', 19 depth', 20 l_A,
#   21 l_B, 22 a', 23 g'_q, 24 mg, 25 number of public forms (4). The fields after ':' are not read here.
import sys
import os

# list_test_bound lives in shared/flat-proof.
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../shared/flat-proof"))

from fractions import Fraction as Fr
from math import comb, factorial, log2

from list_test_bound import Cert, U

K_SIZE = 1 << 128  # |K|
MISSES = 12  # U of Theorem 3: the accepted fraction misses at most this many points of an agreeing set


def table_errors(n, k, a, eta, exponents, level, samples, s0):
    """Errors of one table, from list_test_bound's Cert: that of the samples (pin) and that of gamma (proj).

    n points, dimension k, agreement a, eta projections, `exponents` sample exponents (w'), `samples` samples,
    and s0 the bound on the norm of a fraction. `level` is Cert's eighth argument, passed unchanged.
    """
    cert = Cert(n, k, a, 32, 4, eta, exponents, level, None, None, 1, 1)
    assert cert.t0 and cert.s0 == s0
    return Fr(U.add(*cert.pin(samples))), Fr(cert.proj)


def lambda_sum(n, a, d, pairs):
    """Sum of Lambda(s, u) over the pairs (s, u), each taken at j = 2s + 1, where the power of Q is 1.

    Each term is rounded up to an integer.
    """
    return sum(Fr(-(-comb(n, d + 2 * s + 1) // comb(a - u, d + 2 * s + 1))) for s, u in pairs)


def miss_weight(n, eta, j):
    """w_0(j) of Section 3.1, with 3 in place of e and Q = 2^32."""
    return Fr(3 * n**j, factorial(j) << 32 * eta * j)


def ground_bits(gp, a):
    """Bits ground in a round of error a/|K|: gp - 3 + ceil(log2 a), as gb() and gz() in layout.h."""
    return gp - 3 + (a - 1).bit_length()


def position_error(queries, tree_field, depth, agreement, grind):
    """((a - 1)/2^H)^q / 2^grind, where the trees have n = trees * 2^depth columns and H = ceil(log2 n)."""
    height = depth + (tree_field % 32 - 1).bit_length()
    return Fr((agreement - 1) ** queries, 1 << grind + queries * height)


def round_errors(v, NS):
    """Errors of the unmarked rounds of the shape with fields v and NS rows, as fractions keyed by round."""
    J, queries, tree_field, depth, samples, agreement, grind_q, _, log_kappa, gp = v[:10]
    (J2, log_kappa2, queries2, tree_field2, depth2,
     samples_a, samples_b, agreement2, grind_q2, mg, n_forms) = v[15:]
    # The shape must have the fixed fields, a digest cap for each tree that exists, and 4 public forms.
    assert (gp > 6 and v[10:15] == [1, 0, 0, 0, 4] and tree_field > 31
            and (tree_field2 > 31 if J2 else not any(v[15:25])) and n_forms == 4 and 4 * J >= queries + 4)

    # The first table: k = 4 kappa J + 1, w' = ceil(w/4), and n columns.
    kappa = 1 << log_kappa
    k = 4 * kappa * J + 1
    w = -(-NS // 4)
    n = (tree_field & 31) << depth
    n2 = (tree_field2 & 31) << depth2
    # k+ - 1, where k+ = k + 4 kappa is the dimension of the test polynomial when mg is set.
    d_plus = k - 1 + 4 * mg * kappa
    # The second table: kappa' J' symbols per row component, k' = 4 kappa' J', and its exponents, those of
    # part A (gE in layout.h) and those of the whole table (gT).
    G = J2 << log_kappa2 or 1
    k2 = 4 * G
    exponents_a = -(-samples // G // 4)
    exponents_second = exponents_a - (-(d_plus // 4) // G // 4)
    e = {}

    if mg:
        # The opening of Section 3.3: the first table is taken at k+, and (zeta, gamma) is ground by
        # grind_zeta bits. fold is 8J + 4 kappa + 5; its term adds 3 more for e Q^-4.
        fold = 8 * J + 4 * kappa + 5
        grind_zeta = ground_bits(gp, fold * 5 // 3)
        pin, proj = table_errors(n, d_plus + 1, agreement, 1, w, 127 + gp - grind_zeta, samples, 3)
        pairs = [(s, u) for s in range(4) for u in range(MISSES + 1)]
        lists = K_SIZE * lambda_sum(n, agreement, d_plus, pairs)
        e['pin'] = K_SIZE * pin + lists**2 * Fr(d_plus + 4 * kappa + 5 + w, K_SIZE) ** samples
        e['gam'] = (Fr(fold + 3, K_SIZE) + proj + miss_weight(n, 1, MISSES + 1)
                    + Fr(4 * samples, K_SIZE * K_SIZE)) / 2**grind_zeta
    else:
        # Without mg: the samples' error is Cert's alone, at k, and gamma is ground by gp bits.
        e['pin'], proj = table_errors(n, k, agreement, 1, w, 125, samples, 3)
        e['gam'] = proj / 2**gp
    e['q'] = position_error(queries, tree_field, depth, agreement, grind_q)
    if not J2:
        return e

    # The second table, with eta = s0 = 2. Part A's samples count fractions with s + u <= 2 at d' = k' - 1.
    pairs_a = [(s, u) for s in range(3) for u in range(3 - s)]
    e['A'] = lambda_sum(n2, agreement2, k2 - 1, pairs_a) ** 2 * Fr(k2 + 2 + exponents_a, K_SIZE) ** samples_a
    e['B'], proj2 = table_errors(n2, k2, agreement2, 2, exponents_second, 125, samples_b, 2)
    e['gam2'] = (proj2 + miss_weight(n2, 2, 3)) / 2**gp
    e['q2'] = position_error(queries2, tree_field2, depth2, agreement2, grind_q2)
    return e


def neg_log2(x):
    """-log2 of a positive fraction; numerator and denominator each keep their top 900 bits, to fit a float."""
    den_shift = max(0, x.denominator.bit_length() - 900)
    num_shift = max(0, x.numerator.bit_length() - 900)
    return log2(x.denominator >> den_shift) + den_shift - log2(x.numerator >> num_shift) - num_shift


def report_shape(line):
    """Returns the printed report of one line of a shape file, and its entry of CERT ('' if it fails)."""
    name, shape, NS = line.split()
    v = [*map(int, shape.split(':')[0].split(','))]
    e = round_errors(v, int(NS))
    ok = max(e.values()) <= Fr(1, 1 << 125 + v[9])
    report = ' '.join([name, str(ok)] + ['%s %.2f' % (x, neg_log2(y)) for x, y in e.items()])
    if not ok:
        return report, ''
    # The order of the key that gate() in layout.h compares: the circuit id, fields 11..14, the number of
    # public forms, fields 0..6, 8..9 and 15..24, and ceil(rows/4), which gate() takes as an upper bound.
    key = v[7:8] + v[11:15] + v[25:] + v[:7] + v[8:10] + v[15:25] + [-(-int(NS) // 4)]
    return report, ',\n{' + ','.join(map(str, key)) + '}'


def main(args):
    header = args.pop() if len(args) > 1 and args[-1].endswith('.h') else None
    if not args:
        sys.exit('usage: certify.py shapes.txt [more_shapes.txt ...] [certified.h]')
    lines = []
    for path in args:
        with open(path) as f:
            lines += f.readlines()
    from multiprocessing import Pool
    with Pool() as pool:
        results = pool.map(report_shape, lines)
    print(*[report for report, _ in results], sep='\n')
    if header is not None:
        entries = ''.join(entry for _, entry in results)
        with open(header, 'w') as f:
            f.write('static const int CERT[][26]={{}' + entries + '}; // written by certify.py\n')


if __name__ == '__main__':
    main(sys.argv[1:])
