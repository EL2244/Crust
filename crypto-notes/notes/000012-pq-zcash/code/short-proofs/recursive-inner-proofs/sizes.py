# Bytes in the proof strings of H and Sv, and hash calls of their verifiers, counted from sections 3 and 4 and Appendix
# B.
# Counts are in 64-bit words. A field element is 3 words and a digest is 4.
# A level is (k, t, d): dimension, strata and their depth. nonce is 1 if the ring switch and the folds are ground.
cd = lambda a, b: -(-a // b)
H, SV = (14, 8, 106496), (12, 9, 30720)  # o, pi, k of level 0

FORMATS = (
    ('H', 'Johnson', H, 1, ((56, 16), (8192, 36, 16), (512, 25, 16))),
    ('Sv', 'Johnson', SV, 0, ((45, 15), (2048, 32, 14), (128, 24, 13))),
    ('H', 'cube root', H, 1, ((76, 16), (8192, 55, 15), (512, 46, 13))),
    ('Sv', 'cube root', SV, 0, ((61, 15), (2048, 44, 14), (128, 34, 13))),
    ('H', 'unique', H, 0, ((132, 13), (8192, 127, 10), (1024, 121, 8))),
    ('Sv', 'unique', SV, 0, ((125, 12), (2048, 137, 7))),
    ('H', 'unique, 160 bits', H, 0, ((161, 13), (8192, 155, 10), (1024, 149, 8))),
    ('Sv', 'unique, 140 bits', SV, 0, ((133, 12), (2048, 145, 7))),
)


def count(shape, nonce, levels):
    """Words of the string by part, calls of the verifier, and the steps among them."""
    o, pi, k0 = shape
    lv = [(k0,) + levels[0]] + list(levels[1:])
    width = [64] + [3 * cd(a[0], b[0]) for a, b in zip(lv, lv[1:])]  # words in a column
    # variables of a polynomial of the level
    var = [o + 3] + [k.bit_length() - 1 for k, _, _ in lv[1:]]
    folds = [7] + [a - b for a, b in zip(var, var[1:])]
    roots = [4 * t * (2 if d % 3 else 1) for _, t, d in lv]
    step1 = 2 * (o + pi + 6) + 2  # eq rounds, then a and b
    step2 = 12 * (2 * (o + 4) + 7 * 3 + 6 + 5)  # each layer: eq rounds, radix rounds, five values
    step3 = 2 * 15 + 1 + 32  # sum rounds, w, the s_c
    words = {
        'mask': 1,
        'roots': sum(roots),
        'reduction': 3 * (step1 + step2 + step3) + nonce,
        # with the extra values and their nonces
        'folds': sum(folds) * (3 * 2 + nonce) + (len(lv) - 1) * (3 + 1),
        'last fold and rounds': 3 * lv[-1][0] + 1 + 3 * 2 * var[-1],
        'columns': sum(t * w for (_, t, _), w in zip(lv, width)),
        'paths': sum(t * (16 * (d // 3) + 4 * (d % 3 == 2)) for _, t, d in lv),
    }
    steps = (
        7
        + sum(cd(r, 8) for r in roots)  # statement and mask, roots
        + o
        + pi
        + 7
        + 12 * (o + 4 + 14 + 3 + 2)
        + 15
        + cd(96 + nonce, 8)
        + sum(folds)
        + len(lv)
        - 1
        + cd(3 * lv[-1][0] + 1, 8)
        + var[-1]
    )
    calls = steps + sum(
        cd(t, 8 * (64 // d)) + t * ((w + 3) // 8 + 2 * (d // 3) + (d % 3 == 2)) for (_, t, d), w in zip(lv, width)
    )
    return words, calls, steps, 6 + cd(roots[0], 8)


if __name__ == '__main__':
    for name, radius, shape, nonce, levels in FORMATS:
        words, calls, steps, last = count(shape, nonce, levels)
        print(
            name,
            radius,
            'bytes',
            8 * sum(words.values()),
            'calls',
            calls,
            'steps',
            steps,
            'first roots end at step',
            last,
            {part: 8 * n for part, n in words.items()},
        )
