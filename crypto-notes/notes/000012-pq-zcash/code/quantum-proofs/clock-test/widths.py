# Widths of the digest d = h(m): Theorem 1 and Proposition 2 against bounds for ideal hashes.
from math import ceil, log2, sqrt

YEAR = 50000 * 365.25 * 86400  # honest proofs
# zero bits of a valid answer; bits of d ground to zero; bits found by search
G, GH, GS = 12, 10, 10
UNSENT = GH + GS
TAIL = 2.0**40  # steps allowed for checking one proof, T - T_0


def tries(g=G, gh=GH, gs=GS):
    """Mean tries of an honest prover: a digest is displaced if an earlier completion has a valid answer."""
    v, n = 2.0**-g, 2**gs
    kept = (1 - (1 - v) ** n) / (n * v)
    return 2 ** (g + gh) / kept


# Bounds on the collapsing advantage, for t1 calls before the submission and t2 after it, at w bits of output.
def two_stage(t1, t2, w):  # Lemma Y(b) for a random function, one digest, one call at a time
    p = 2.0**-w
    beta, u = sqrt(4 / 3 * (t1 + 2) ** 3 * p + 2 * p), 1.75 * (t2 + 1) * sqrt(p)
    return beta**2 + 6 * beta * u + 3 * u**2


# Theorem M(b), with every term of its sum at the largest value
def sponge(t1, t2, w, cap=512, state=1600):
    p, pc, t = 2.0**-w, 2.0**-cap, t1 + t2
    a, u = sqrt(1.34 * (t1 + 1) ** 3 * (p + pc)), 1.74 * (t2 + 1) * sqrt(p + (t + 1) * pc)
    return a**2 + 6 * a * u + 3 * u**2 + 49 * (t + 1) ** 1.5 * 2.0 ** (-state / 2)


def total_time(t1, t2, w):  # a cube of the whole time
    return 2 * (t1 + t2) ** 3 / 2.0**w


class Setting:
    """An attacker of `work` steps beside `proofs` honest proofs of `steps` steps. Every step counts as a query."""

    def __init__(s, work=2.0**64, proofs=YEAR, steps=tries(), g=G, b=0.5, c=3, scan=0):
        s.T = s.q = work + proofs * steps + TAIL
        s.b, s.c, s.scan = b, c, scan
        v, Tb = 2.0**-g, s.T + 1
        s.v = v
        Q = (sqrt(min(1, 2 * sqrt(v)) * (s.q - s.q**2 / (2 * Tb))) + sqrt(v)) ** 2
        s.Phi = Tb**2 * (sqrt(5.02 * Q / b) + 1.16) ** 2 + 1000
        s.kappa = (2 * s.q + 1) ** 2 * v / (Tb**2 * Q)

    def time(s, steps, stored=0):
        """Time of `steps` steps. Without quantum RAM each one scans the table, which starts with `stored` entries."""
        return s.c * steps + s.scan * steps * (stored + steps / 2)

    # A test is (t1, t2, A0, A1): the advantage at these times is at least A0 - A1 * epsilon.
    def one_rewind(s):
        return s.time(s.T + TAIL), s.time(s.T, s.T), s.b**2 / (s.q + 1), 4 * (s.q + 1) * s.v * s.b

    def clock(s, L):
        th = 4 * (L * L - 1) / 3
        main = max(1 - s.Phi / (4 * L * L), th / (th + s.Phi))
        return s.time(s.T + TAIL), s.time(s.T + L, s.T), s.b * main, s.b * th * s.kappa

    def short_clock(s):
        return s.clock(4 * s.T)

    def long_clock(s):
        return s.clock(sqrt(s.Phi / 2))

    def grid(s):
        """The lengths L = 2^(i/8) T up to 4 sqrt(Phi)."""
        return [2 ** (i / 8) * s.T for i in range(ceil(8 * log2(4 * sqrt(s.Phi) / s.T)))]


def width(test, bound=two_stage):
    """The least width at which the bound is at most 0.9 A0, and -log2 of the epsilon that uses up the rest."""
    t1, t2, A0, A1 = test
    w = next(w for w in range(100, 2000) if bound(t1, t2, w) <= 0.9 * A0)
    return w, log2(A1 / (A0 - bound(t1, t2, w)))


def best(s, bound=two_stage):
    """The least width over the grid, with the largest epsilon that it allows, and log2 L."""
    return min(width(s.clock(L), bound) + (log2(L),) for L in s.grid())


def capacity(test):
    """The least capacity at which a sponge allows the same width as a random function."""
    t1, t2, A0, _ = test
    return next(c for c in range(100, 1000) if sponge(t1, t2, width(test)[0], c) <= 0.9 * A0)


def room(s, w, bound=two_stage, rewind=True):
    """-log2 of the largest epsilon for which one rewind or a clock on the grid excludes the attacker at width w, or None."""
    tests = [s.clock(L) for L in s.grid()] + [s.one_rewind()] * rewind
    return min((log2(A1 / (A0 - x)) for t1, t2, A0, A1 in tests for x in [bound(t1, t2, w)] if x < A0), default=None)


def least_success(w, **kw):
    """-log2 of the least success, in steps of 0.1, that the width w excludes when epsilon is negligible."""
    return max((i / 10 for i in range(1, 500) if room(Setting(b=2 ** (-i / 10), **kw), w) is not None), default=None)


TESTS = [('one rewind', Setting.one_rewind), ('short clock', Setting.short_clock), ('long clock', Setting.long_clock)]
s = Setting()
print(
    f'tries per proof {tries() / 2**22:.3f} * 2^22; log2 of proofs {log2(YEAR):.2f}, honest steps {log2(YEAR * tries()):.2f},'
    f' T {log2(s.T):.2f}, Phi {log2(s.Phi):.2f}, kappa {log2(s.kappa):.2f}'
)

print('\nAttacker 2^64, a year of proofs, b = 1/2, c = 3: log2 of t1, t2, A0; width (bits sent), -log2 epsilon')
for name, test in TESTS:
    x = test(s)
    cols = '; '.join(
        '%s %d (%d), %.1f' % (f.__name__, w, w - UNSENT, e)
        for f in (two_stage, sponge, total_time)
        for w, e in [width(x, f)]
    )
    print(f'{name:12} {log2(x[0]):.1f} {log2(x[1]):.1f} {log2(x[2]):.2f}; {cols}')

print('\nOther settings, two-stage bound: width, -log2 epsilon; and the best clock on the grid with log2 L')
for label, kw in [
    ('as above', {}),
    ('c = 1', dict(c=1)),
    ('c = 8', dict(c=8)),
    ('c = 512', dict(c=512)),
    ('2^60, 2^35 proofs', dict(work=2.0**60, proofs=2.0**35)),
    ('2^64, no proofs', dict(proofs=0)),
    ('2^128', dict(work=2.0**128)),
    ('twice the steps', dict(work=2 * s.T, proofs=0)),
    ('2^25 steps a proof', dict(steps=2.0**25)),
    ('b = 2^-10', dict(b=2.0**-10)),
    ('b = 2^-20', dict(b=2.0**-20)),
    ('no quantum RAM', dict(scan=2.0**-10)),
]:
    x = Setting(**kw)
    print(
        f'{label:18}',
        '; '.join('%s %d, %.1f' % (name, *width(test(x))) for name, test in TESTS),
        '; best %d, %.1f at %.1f' % best(x),
    )
print(
    'best clock against the cube of the whole time: b = 1/2: %d, %.1f at %.1f;' % best(s, total_time),
    'b = 2^-20: %d, %.1f at %.1f' % best(Setting(b=2.0**-20), total_time),
)

print('\nLeast capacity of a sponge at the same width')
for label, kw in [('as above', {}), ('b = 2^-20', dict(b=2.0**-20)), ('2^128', dict(work=2.0**128))]:
    print(f'{label:18}', '; '.join('%s %d' % (name, capacity(test(Setting(**kw)))) for name, test in TESTS))
print(
    'at any width and any L on the grid:',
    min(
        next(c for c in range(100, 1000) if sponge(t1, t2, 1000, c) < A0)
        for L in s.grid()
        for t1, t2, A0, _ in [s.clock(L)]
    ),
)

print('\nAt the widths of the opening table')
for name, test in TESTS:
    t1, t2, A0, _ = test(s)
    w = width(test(s))[0]
    print(
        f'{name:12} log2 of the room left for bad keys and epsilon {log2(A0 - two_stage(t1, t2, w)):.1f};'
        f' bytes sent {ceil((w - UNSENT) / 8)} of {ceil(w / 8)}; log2 of the two-stage bound for one block of a chain',
        ', '.join(f'{log2(two_stage(t1, t2, v)):.1f} at {v} bits' for v in (256, 512)),
    )
print(
    'cores for a validator at 50,000 transactions a second, 0.131 ms each (grind_times.out): %.2f' % (50000 * 0.131e-3)
)

print("\nExtraction error 6 T'^2 eps' of the block proof at T' = 2^64, and the widths at the success that is left")
for err in (128, 132, 136):
    x = 6 * 2.0 ** (128 - err)
    rest = (
        '; '.join('%s %d, %.1f' % (name, *width(test(Setting(b=0.5 - x)))) for name, test in TESTS) if x < 0.5 else ''
    )
    print(f"eps' = 2^-{err}: error {x:.4g}; {rest or 'void'}")

print(
    '\nWith m hashed in full, 4 (q + 1)^2 2^-128 = 1/2 at log2 q = %.1f, and 8 (q + 1)^2 2^-128 = 1/2 at %.1f'
    % tuple(log2(sqrt(2.0**128 / (2 * k)) - 1) for k in (4, 8))
)

w = width(s.long_clock())[0]
print(f'\nWidth {w}, idle attacker: success excluded down to 2^-{least_success(w, work=0)}')

print('\nWidth 256')
print(
    f'attacker 2^64: -log2 epsilon allowed at b = 1/2: {room(s, 256):.1f}, at b = 2^-20: {room(Setting(b=2.0**-20), 256):.1f};'
    f' with negligible epsilon, success excluded down to 2^-{least_success(256)}'
)
for name, w, err, lo in (('P1', 256, 128, 40), ('P2', 384, 256, 90)):
    reach = lambda bound, rewind=True: max(
        i / 10
        for i in range(10 * lo, 10 * lo + 400)
        if (room(Setting(work=2 ** (i / 10), proofs=0), w, bound, rewind) or 999) <= err - G
    )
    print(
        f'{name}: width {w}, round error 2^-{err}: even odds excluded up to log2 T = {reach(two_stage)}',
        f'({reach(two_stage, False)} by the clock alone); with a sponge',
        ', '.join(f'{reach(lambda t1, t2, w: sponge(t1, t2, w, cap))} at capacity {cap}' for cap in (512, 576)),
    )


def classical(lT, w, b=0.5):
    """Proposition 2 with n = Phi reruns against (t1^2 / 2 + t2) / 2^w; epsilon takes a tenth of the main term."""
    T = 2.0**lT
    Phi = T * 2.0**-G / b
    return (T * T / 2 + Phi * T) / 2.0**w <= 0.9 * b / 2, log2(Phi / 0.05)


print('\nClassical attackers, T = q, b = 1/2')
for w in (width(s.long_clock())[0], 256):
    x = max(i / 10 for i in range(600, 1600) if classical(i / 10, w)[0])
    print(f'width {w}: log2 T up to {x}, -log2 epsilon {classical(x, w)[1]:.1f}')
print('width for T = 2^128:', next(w for w in range(100, 600) if classical(128, w)[0]))

# the best n = 2^(j/8) Phi, at the profile's round error
for name, w, err in (('P1', 256, 128), ('P2', 384, 256)):
    ok = lambda T: any(
        (T * T / 2 + n * T) / 2.0**w < 0.5 * (n / (n + Phi) - n * 2.0 ** (G - err))
        for Phi in [T * 2.0**-G / 0.5]
        for n in [2 ** (j / 8) * Phi for j in range(-80, 80)]
    )
    print(f'{name}: even odds excluded up to log2 T =', max(i / 10 for i in range(600, 2600) if ok(2 ** (i / 10))))
