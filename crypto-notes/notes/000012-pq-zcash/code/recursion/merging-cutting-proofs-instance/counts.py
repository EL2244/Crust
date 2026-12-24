# Hash calls of Check for the two-slot and four-slot nodes (Parts 1 and 5), and the errors of the payment leaves
# (Corollary S4).
from math import ceil, comb, floor, log2

K = 1621  # entries in a row


def check_calls(name, messages, t, column, steps, j):
    """messages and column are in bytes; the slot has 64 j calls, 16 of them for the predicate."""
    string = lambda n: ceil((n + 8) / 136)
    calls = [ceil(messages[0] / 128)] + [string(n) for n in messages[1:-1]] + [ceil(messages[-1] / 128)]
    opened = t * (string(column) + steps)
    print(
        name,
        'message bytes',
        messages,
        'calls',
        calls,
        'columns and paths',
        opened,
        'total',
        sum(calls) + opened,
        'room',
        64 * j - 16,
    )


coefficients = lambda side: 5 * (side - 1) + 1  # of a sumcheck message, for gates of degree 4

# Subroots and port; g; P1 and P'; P2; J and v; g' with four spare coefficients.
check_calls(
    'two nodes:',
    [
        64 * 41,
        8 * (K + 135),
        2 * 16 * (coefficients(64) + 64),
        2 * 16 * coefficients(102),
        2 * 16 * (2 * 196 - 1 + K),
        2 * (K + 127 + 4),
    ],
    t=32,
    column=2 * 6400 // 8,
    steps=9,
    j=24,
)
# Subroots and port; g; P1 and P'; P2; J; J'; v; g'. A column has one two-byte symbol for every 32 bit rows.
check_calls(
    'four slots:',
    [
        64 * 65,
        4 * (2 * K + 690),
        4 * 16 * (coefficients(64) + 64),
        4 * 16 * coefficients(118),
        4 * 16 * (2 * 200 - 1),
        16 * (4 * 3 + 1),
        16 * K,
        2 * (2 * K + 255),
    ],
    t=29,
    column=2 * (4 * 7424 // 32),
    steps=10,
    j=28,
)


def leaf(name, l, t, k, m, r, a, w0, second):
    """Theorem D1 of cross-prover-batching, or the key proof of end-to-end-theorem; second / 2^128 is the error of round 2."""
    third = 4 * 16 * r + 2 * m + 2 * r + 2
    bits = [
        (r + 1) * (64 - log2(w0)) - log2(comb(l, k + 2 * r + 1)) + log2(comb(a - r - 1, k + r)),
        128 - log2(second),
        128 - log2(third),
        t * log2(l / (a - 1)),
    ]
    print(
        name,
        'v',
        a,
        'e',
        (a - k - 2 * r) // 2,
        'middle numerators',
        second,
        third,
        'error bits, rounded down',
        ['%.2f' % (floor(100 * b) / 100) for b in bits],
    )


leaf(
    'spend:',
    65536,
    16,
    k=512,
    m=256,
    r=98,
    a=512 + 256 + 98,
    w0=1996,
    second=max(16 * 98 + 912 + 33, 2061 + 256 + 2 * 98, 2513),
)
# At 12 rounds per call the approval proof has m_1 = 24 and m_Q = 26.
leaf(
    'approval:',
    6400,
    25,
    k=160,
    m=160,
    r=19,
    a=160 + 128 + 19,
    w0=92,
    second=max(16 * 19 + 24 + 11, 24 + 26 + 160 + 2 * 19 + 1, 87),
)
