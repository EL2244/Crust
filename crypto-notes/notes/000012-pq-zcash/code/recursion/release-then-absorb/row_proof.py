"""Shapes of the row proof, from Section D of the cross-prover batcher, for statements of any size and either
number of Keccak rounds. Bytes and calls are counted by that page's row_sizes.py."""

import io
import os
import sys
from collections import namedtuple
from contextlib import redirect_stdout
from math import ceil, log2

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'cross-prover-batching'))
with redirect_stdout(io.StringIO()):  # it prints its own table when loaded
    from row_sizes import blocks, count, f, lc

Row = namedtuple('Row', 'upload calls w0 m r t points errors')


def rows(calls, m, rounds):
    """The row count w0, the lanes m1 and the degree m_Q, as row_sizes.py has them for 12 rounds."""
    per_round = ceil(calls / (m // 64))
    m1 = rounds * per_round
    slots = 30 * ceil((m1 + 1) / 30)
    return m1 + per_round + 32 * slots // 30 + ceil(2 * f / 30) + 6, m1, slots - 1


def shape(calls, m, rounds, last, log_points=16):
    """The least r and t for first and last errors of 2^-128 and 2^-last, or None if Theorem D2 does not apply."""
    (w0, m1, mq), k, n = rows(calls, m, rounds), 2 * m, 2**log_points
    for r in range(1, n):
        a = max(k + 3 * r, k + 2 * f + r)
        first = (r + 1) * (64 - log2(w0)) - lc(n, k + 2 * r + 1) + lc(a - r - 1, k + r)
        if first >= 128:
            break
    else:
        return None
    t = next((t for t in range(1, k // 16 + 1) if t * log2(t * (n // t) / (a - 1)) >= last), None)
    if t is None or t > m - f:
        return None
    upload, verifier_calls = count(w0, m, r, t)
    fewer = t * (ceil(log2(2**16 // t)) - ceil(log2(n // t)))  # count() takes 2^16 points
    # The glue of the 52-call path has degree 1,909, and we scale it with the calls.
    second = max(16 * r + m1 + 33, m1 + mq + m + 2 * r + 2, 1909 * calls / 52)
    errors = [first, f - log2(second), f - log2(66 * r + 2 * m + 2), t * log2(t * (n // t) / (a - 1))]
    return Row(upload - 64 * fewer, verifier_calls - fewer, w0, m, r, t, t * (n // t), errors)


def smallest(calls, rounds=12, last=100, log_points=16):
    shapes = (shape(calls, m, rounds, last, log_points) for m in range(192, 2049, 64))
    return min(s for s in shapes if s)
