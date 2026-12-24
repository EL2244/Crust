#!/usr/bin/env python3
"""The shape of the wallet proof (Section H): degrees, blinding columns, norm bound, tries, queries and bytes."""

from math import pi, e, log, log2, sqrt, ceil, exp, erfc

p, d, EXT = 67694954581, 64, 4  # modulus, ring degree, degree of the sumcheck's field over F_p
WORD = ceil(log2(p))
TAU_C = 88  # squared norm of a challenge
VAR = 5.25  # variance of a uniform three-bit entry
H1, H2 = 20, 17  # the sumcheck's domain
SIGMA_R, SIGMA_B = 512, 5000  # deviation of the blinding entries and of their mask
DROP_0 = 15  # low bits that rounding removes from U_0
SLACK = 1.03  # beta^2 over the mean of |z - mu(c)|^2
HIDING = 128  # bits of statistical distance aimed at
NONCE, WORK = 48, 12  # bytes of a nonce, work bits

# columns k, strips of H1 ring elements that the relation uses, rows, low bits removed from U_1..U_k,
# mask rows (half a ring element each), deviation of the mask on the entries, digest bytes
SHAPES = {
    'Smaller set, binding only': (8, 136, 24, 13, 11, 51700, 40),
    'Smaller set, collapsing': (8, 136, 44, 13, 11, 54300, 40),
    'Larger set, binding only': (10, 167, 33, 14, 9, 75000, 55),
    'Larger set, collapsing': (10, 167, 56, 14, 9, 75000, 55),
}

# D1, D2, D3 of Lemma 13. The range check has degree 8 in an interpolant, and its weight is another one.
DEGREES = 3, 8 * (H1 - 1) + (H1 - 1) + 1, 8 * H2 + (H2 - 1) + 1
EPS0 = sum(DEGREES) / p**EXT


def tail(bits):
    """The t that a standard Gaussian exceeds with probability 2^-bits."""
    lo, hi = 0.0, 30.0
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if erfc(mid / sqrt(2)) / 2 > 2 ** -bits else (lo, mid)
    return hi


def surplus(cols, s, k, rows, drop, masks):
    """Collision entropy of the blinding entries of s columns given z, less the bits that the proof shows of them."""

    def ratio(floor, unit):
        return log2((floor + k * TAU_C * unit) / (floor + (k - s) * TAU_C * unit))

    have = cols * (s * log2(2 * sqrt(pi) * SIGMA_R) - ratio(SIGMA_B**2, SIGMA_R**2) / 2)
    shown = s * (rows * (log2(p) - drop) + (EXT + masks / 2) * log2(p)) + rows * ratio(4**DROP_0, 4**drop)
    return d * (have - shown)


def shape(k, strips, rows, drop, masks, sigma, digest):
    cols = next(
        c for c in range(1, 999) if all(surplus(c, s, k, rows, drop, masks) >= 2 * HIDING for s in range(1, k + 1))
    )
    entries = H1 * H2 * d  # in one column
    var_b = SIGMA_B**2 + k * TAU_C * SIGMA_R**2
    var_2 = (k * TAU_C * 4**drop + 4**DROP_0) / 12
    beta = sqrt(SLACK * (entries * sigma**2 + cols * d * var_b + rows * d * var_2))
    shift = sqrt(TAU_C * VAR * strips * H1 * d)
    tries = exp(tail(HIDING) * shift / sigma + shift**2 / (2 * sigma**2))
    gauss = log2(2 * pi * e) / 2
    claim = (EXT + 0.5) * d * WORD  # bits of one Y_i
    bits = {
        'commitments': k * rows * d * (WORD - drop),
        'response': entries * (log2(sigma) + gauss) + cols * d * (log2(var_b) / 2 + gauss),
        'rounding of U_0': rows * d * (log2(var_2 / 4**DROP_0) / 2 + gauss),
        'claims': k * claim,
        'sumcheck': (DEGREES[1] + DEGREES[2] - 1) * EXT * WORD,
        'nonces and last digest': 8 * (4 * NONCE + digest),
    }
    # The first message has the sum of the mask, and each sumcheck message omits the value that its sum fixes.
    messages = (
        bits['commitments'] + EXT * WORD,
        (DEGREES[1] - 1) * EXT * WORD,
        (DEGREES[2] - 1) * EXT * WORD,
        rows * d * (WORD - DROP_0) + (k + 1) * claim,
    )
    return dict(
        k=k,
        rows=rows,
        cols=cols,
        m=H1 * H2 + cols,
        beta=beta,
        shift=shift,
        tries=tries,
        queries=(3 + tries) * 2**WORK,
        bits=bits,
        messages=messages,
        deviations=(sigma, sqrt(var_b), sqrt(var_2)),
    )


if __name__ == '__main__':
    print(
        'D1, D2, D3 = %d, %d, %d; sum %d; log2 of the error before work bits %.1f'
        % (*DEGREES, sum(DEGREES), log2(EPS0))
    )
    print('Gaussian tail at 2^-%d: t = %.2f' % (HIDING, tail(HIDING)))
    for name, inputs in SHAPES.items():
        s = shape(*inputs)
        print(name)
        print('  blinding columns %d, width m %d' % (s['cols'], s['m']))
        print(
            '  log2 deviation of the response: entries %.2f, blinding %.2f, identity part %.2f; log2 beta %.2f'
            % (*map(log2, s['deviations']), log2(s['beta']))
        )
        print('  shift %d, tries %.1f, log2 queries %.1f' % (s['shift'], s['tries'], log2(s['queries'])))
        sigma, longer = s['deviations'][0], 1.05 * s['shift']
        t = (log(s['tries']) - longer**2 / (2 * sigma**2)) * sigma / longer
        print('  with a shift 5%% longer, the ratio passes 1 with log2 probability %.0f' % log2(erfc(t / sqrt(2)) / 2))
        print(
            '  kB: '
            + ', '.join('%s %.1f' % (n, v / 8000) for n, v in s['bits'].items())
            + '; in all %.1f' % (sum(s['bits'].values()) / 8000)
        )
