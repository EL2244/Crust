"""The bounds of the privacy game's proofs, evaluated.  Usage: python3 bounds.py > bounds.out"""

from fractions import Fraction as Fr
from math import log2

lg = lambda x: '2^%.1f' % (log2(Fr(x).numerator) - log2(Fr(x).denominator))
ceil = lambda a, b: -(-a // b)


# The counters of the Lean theorems `counted`, as the Lean files define them.
def logged_lean(U, c, n, w, band):
    E, lag, life = 2**15, 512, 4096
    Z = (54 if band else 14) * U + n * ((w + 1) ** 2 * (170 + 8 * ((n + lag + life) // E + 1)) + 4 * n)
    return c * ((w + 1) * (w + 2) + 9 * band) + n * (w * w + w + 12) + Z + 1, Z


def recursive_lean(U, c, n, w, band):
    C, E, L, d, d1 = 4, 4096, 511, 29, 32
    cw = ceil(w, C)
    cplan = (cw + 1) * (34 * C + 25) + 18 * w + 11
    tq = 2 * w + cw + 7
    can = (
        lambda n: (1 + 2 * d) * n * w * (w + 1)
        + (1 + 2 * d1) * (L + 1 + n)
        + (3 + 2 * d) * (n * w * w + n)
        + (1 + 2 * d1) * n
        + 4
    )
    pq = can(n) + w * (3 * w + 2) + 2 * (w + 1) * tq + w * (w + 1) + 12
    Z = (43 if band else 19) * U + n * (w + 1) * (2 * cplan + 4 * (n // E + 2) + 85)
    return (L + 2) * can(0) + 1 + c * (w * (w + 1) + 9) + n * pq + Z + 1, Z


# The same counters, as Part IV of the page writes them.
def logged_page(U, c, n, w, band):
    Z = (54 if band else 14) * U + n * (w + 1) ** 2 * (178 + 8 * ((n + 4608) // 2**15)) + 4 * n * n
    return Z + c * (w + 1) * (w + 2) + 9 * band * c + n * (w * w + w + 12) + 1, Z


def recursive_page(U, c, n, w, band):
    m = ceil(w, 4)
    Z = (43 if band else 19) * U + n * (w + 1) * (36 * w + 322 * m + 4 * (n // 4096) + 437)
    return (
        Z
        + c * (w * w + w + 9)
        + n * n * (120 * w * w + 59 * w + 191)
        + n * (8 * w * w + 21 * w + 2 * m * (w + 1) + 33310)
        + 17074694
    ), Z


grid = [
    (U, c, n, w, b)
    for U in (1, 7, 2**32)
    for c in (0, 5, 2**64)
    for n in (0, 1, 4095, 28160, 2**30)
    for w in (0, 1, 5, 2**12)
    for b in (0, 1)
]
print(
    'page and Lean agree at',
    len(grid),
    'points:',
    all(logged_lean(*x) == logged_page(*x) and recursive_lean(*x) == recursive_page(*x) for x in grid),
)

N, U, c, n, w = 2**256, 2**32, 2**64, 2**30, 2**12
print('\nLean, at N = 2^256, U = 2^32, c = 2^64, n = 2^30, w = 2^12')
count = {}
for name, f in (('recursive', recursive_lean), ('logged', logged_lean)):
    for band in (0, 1):
        Q, Z = count[name, band] = f(U, c, n, w, band)
        print(
            '  %-9s %-7s Q = %s, Z = %s, 4QZ/N = %s'
            % (name, ('opaque', 'in band')[band], lg(Q), lg(Z), lg(Fr(4 * Q * Z, N))),
            '(below 2^-%d)' % max(k for k in range(256) if 4 * Q * Z << k <= N),
        )

# The written bounds at the same sizes, for a classical attacker (no last term).  Q, Z and T are Lean's counters.
# A query makes at most one address, counting those for change, and a plan has at most w + 1 actions, in groups of two.
a = n
g = n * ceil(w + 1, 2)
print('\nThe written bounds at these sizes, with a = n and g =', lg(g))
R = lambda Q, Z: Fr(2 * (Q * Z + Q * Q), N)
R1 = lambda T: [Fr(T * T, 2**251), Fr(a * a, 2**128), Fr(2 * g * 21, 2**128)]


def show(name, terms, more=''):
    print('  %-3s %s = %s%s' % (name, ' + '.join(map(lg, terms)), lg(sum(terms)), more))


show('R', [R(*count['recursive', 0])])
show('W', [R(*count['recursive', 1]), Fr(a * a, 2**120)])
show('R1', R1(count['logged', 0][0]), ', plus %s prp' % lg(2 * g))
show('R3', R1(count['logged', 1][0]), ', plus %s prp' % lg(2 * g))

Z = 2**64
print(
    '\nTheorem R at Z = 2^64: first term at Q = 2^127 is',
    lg(R(2**127, Z)),
    "; second at q' = 2^92 is",
    lg(Fr(8 * (2**92 + 1), 2**96)),
)


def reach(term):
    """The largest argument, to a hundredth of a bit, at which the term is at most 1/2."""
    return '2^%.2f' % max(k / 100 for k in range(13000) if term(2 ** (k / 100)) <= 0.5)


# The last term, for a later reader: 8 (q' + 1) sqrt(p) as displayed, and 8 q'^2 p by Lemma P1, with p = Z / N.
print("\nThe last term at q' = 2^64, with Lean's Z for the honest secrets")
for names, model in (('R, W', 'recursive'), ('R1, R3', 'logged')):
    p = max(count[model, band][1] for band in (0, 1)) / N
    print(
        "  %-6s with the square root %s; without it %s, reaching 1/2 at q' = %s"
        % (names, lg(8 * (2**64 + 1) * p**0.5), lg(8 * 2**128 * p), reach(lambda q: 8 * q * q * p))
    )


def written(name, c, n):
    """The written bound and the last term at q' = 2^64, on Lean's counters for c queries and n moves."""
    band = name in ('W', 'R3')
    if name in ('R', 'W'):
        Q, Z = recursive_lean(U, c, n, w, band)
        bound = R(Q, Z) + band * Fr(n * n, 2**120)
    else:
        Q, Z = logged_lean(U, c, n, w, band)
        bound = Fr(Q * Q, 2**251) + Fr(n * n, 2**128) + Fr(2 * n * ceil(w + 1, 2) * 21, 2**128)
    return bound, Fr(8 * 2**128 * Z, N)


year = 365.25 * 86400 / 75
print('\nYears of blocks with 910 payments: %.1f for 2^30, %.1f for 2^34' % (2**30 / 910 / year, 2**34 / 910 / year))
print('At n = 2^34: the written bound and the last term; at n = 2^30: the c at which the bound reaches 1/2')
for name in ('R', 'W', 'R1', 'R3'):
    top = reach(lambda c: written(name, int(c), n)[0])
    print('  %-3s %s, %s; c = %s' % (name, *map(lg, written(name, c, 2**34)), top))

T = count['logged', 0][0]
print("\nTheorem R1: simulating the oracles at q' = 2^64 takes q'(T + q') =", lg(2**64 * (T + 2**64)))
print(
    "Theorem R2 at W' = 2^127: 2T/W' is %s, and reaches 1/2 at T = %s; T^2 2^-251 does so at %s"
    % (lg(Fr(2 * T, 2**127)), reach(lambda T: 2 * T / 2**127), reach(lambda T: T * T / 2**251))
)

# Theorem J, priced as on the validator's page: short <= T / 2^127, wide <= T (1 + R) / 2^239.5, R = T / 4.
print('\nTheorem J: the T at which each term reaches 1/2')
print('  2 pi           ', reach(lambda T: 2 * (T / 2**127 + T * (1 + T / 4) / 2**239.5)))
print('  (T+1)^2 2^-246 ', reach(lambda T: (T + 1) ** 2 / 2**246))
print('  T 2^-125       ', reach(lambda T: T / 2**125))
print('  decoding adds %s for each block proof, and at most %s' % (lg(2**57.2 / 2**126), lg(Fr(2**91, 2**126))))
print("  floors for each Build: T 2^-125 is %s, 2T/W' is %s" % (lg(Fr(2**54, 2**125)), lg(Fr(2 * 2**54, 2**127))))
