#!/usr/bin/env python3
"""How often honest provers pass their norm tests on sets chosen to be long. Run: python3 norms.py (about ten minutes)

Part 1 is the test of Proposition 14, for seals with few nonzero columns.
Part 2 folds lists with extreme digits beside typical columns, as in Section E.1."""

from math import sqrt, pi, log, erfc
import numpy as np
from sizes import d, s_chi, tau0, parts, bounds, c_norm, K_OUT, K_IN, KEY

rng = np.random.default_rng(1)
places = np.exp(1j * pi * np.outer(np.arange(d), 2 * np.arange(d // 2) + 1) / d)


def out_challenges(count):
    c = np.zeros((count, d))
    c[:, :30], c[:, 30:43] = 1, 2
    return rng.permuted(c, axis=1) * rng.choice([-1, 1], (count, d))


def in_challenges(count):
    x = np.arange(-200, 201)
    w = np.exp(-pi * x * x / s_chi**2)
    return rng.choice(x, (count, d), p=w / w.sum()).astype(float)


def worst_square(part):
    """The largest mean square of a cell of this part of a canonical opening."""
    (a, b), (a2, b2) = KEY['drop1'], KEY['drop2']
    return {
        'z': 166**2,
        't': 64,
        'l_top': 4 ** (a - 1),
        'l_bot': 4 ** (b - 1),
        'l2_top': 4 ** (a2 - 1),
        'l2_bot': 4 ** (b2 - 1),
    }[part]


def liveness(trials=100000):
    print(
        '== Proposition 14: share of challenges with eta^2 * k * (worst norm)^2 within every bound, %d trials' % trials
    )
    for side, draw, full, norm, ks in (
        ('out', out_challenges, K_OUT, c_norm, (1, 2, 3)),
        ('in', in_challenges, K_IN, tau0, (1, 2, 3, 4)),
    ):
        room = min(b * b / (parts()[p][0] * worst_square(p)) for p, b in bounds(full, norm).items())
        for k in ks:
            eta2 = sum(abs(draw(trials) @ places) ** 2 for _ in range(k)).max(axis=1)
            print('  %s, %d nonzero columns: %.1f%%' % (side, k, 100 * (eta2 * k <= room).mean()))
        eta2 = sum(abs(draw(2000) @ places) ** 2 for _ in range(full)).max(axis=1)
        print(
            '  %s, all %d columns: the worst-case bound is %.1f times the bound that is checked (median)'
            % (side, full, sqrt(np.median(eta2) * full / room))
        )


# ---------------------------------------------------------------- the fold of Section B
D, ROWS = 162, 2048


def times(c):
    """The matrix of multiplication by c modulo X^162 + X^81 + 1, acting on row vectors."""
    rows, x = [], c.astype(np.float32).copy()
    for _ in range(D):
        rows.append(x)
        top, x = x[-1], np.roll(x, 1)
        x[0], x[81] = -top, x[81] - top
    return np.array(rows)


def wide():
    c = np.zeros(D)
    c[:140] = rng.integers(0, 2, 140) * rng.choice([-1, 1], 140)
    return c


def light():
    c = np.zeros(D)
    c[rng.choice(D, 32, replace=False)] = rng.choice([-1, 1], 32)
    return c


def list_column(kind):
    """One column of a list: two positions a row, each with 64 octal digits, 16 hexadecimal digits and the flag.
    Cells j and j + 81 meet when a product wraps around, so the longest rows give them opposite extremes."""
    lo, hi = np.array([-4] * 64 + [-8] * 16 + [1]), np.array([3] * 64 + [7] * 16 + [1])
    if kind == 'random':
        return rng.integers(np.tile(lo, 2), np.tile(hi, 2) + 1, (ROWS, D)).astype(np.float32)
    b = rng.integers(0, 2, (ROWS, 81))
    second = 1 - b if kind == 'opposite' else rng.integers(0, 2, (ROWS, 81))
    return np.hstack([np.where(b, hi, lo), np.where(second, hi, lo)]).astype(np.float32)


def other_columns(lists):
    """A step of 42 columns: ten of digits of the children's accumulators, three fresh range-checked ones, six pages
    with base-8 digits, one helper, and binary columns in the rest."""
    cols = []
    for _ in range(2):
        z = np.rint(rng.normal(0, 75, (ROWS, D))).astype(int).clip(-512, 511) + 171 + 341
        cols += [(wide, (z >> 2 * i & 3) - 1) for i in range(5)]
    cols += [(wide, rng.integers(-1, 3, (ROWS, D))) for _ in range(3)]
    cols += [(light, rng.integers(-4, 4, (ROWS, D))) for _ in range(6)]
    helper = np.zeros((ROWS, D), int)
    for start, size in [(0, 16), (16, 16), (32, 32)] + [(64 + 16 * i, 16) for i in range(6)]:
        helper[np.arange(ROWS), start + rng.integers(0, size, ROWS)] = 1
    cols += [(light, helper)]
    cols += [(wide, rng.integers(0, 2, (ROWS, D))) for _ in range(42 - len(cols) - 2 * lists)]
    return [(f, s.astype(np.float32)) for f, s in cols]


def retries(trials=300):
    print('== Section E.1: share of folds with all cells in [-512, 511], %d trials each' % trials)
    print('   (normal estimate: for each draw of the challenges, each cell position is taken as normal across rows)')
    for kind in 'random', 'extreme', 'opposite':
        for lists in 2, 3, 4:
            cols = other_columns(lists) + [(light, list_column(kind)) for _ in range(2 * lists)]
            ok, estimate, top = 0, [], []
            for _ in range(trials):
                z = sum(s @ times(f()) for f, s in cols)
                ok += bool(z.min() >= -512 and z.max() <= 511)
                top.append(abs(z).max())
                tail = (
                    sum(
                        erfc((511.5 - a) / b / sqrt(2)) + erfc((512.5 + a) / b / sqrt(2))
                        for a, b in zip(z.mean(0), z.std(0))
                    )
                    / 2
                )
                estimate.append(np.exp(-ROWS * tail))
            print(
                '  %d lists, %s digits: %d of %d in range, normal estimate %.2g, median largest cell %d'
                % (lists, kind, ok, trials, np.mean(estimate), np.median(top))
            )


if __name__ == '__main__':
    liveness()
    retries()
