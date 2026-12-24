# Bits of supply integrity with the encrypted witness (Theorem S1), with Q = T.
# The key reader may double the time of a run, so all work factors are halved.
# The extraction times T_N and T_L are charged three times; the marker 63.5 selects that work factor, W/6.
import os, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../shared/merge-bound'))
import merge_bound as bits
from merge_bound import six

w0, base_err, S = bits.wf, bits.err, list(bits.SH)
bits.wf = lambda b: (w0(64) / 6 if b == 63.5 else w0(b) / 2)
A = six()


def emin(T, D, use, S):
    return min(
        base_err(T, A, 64, y / D, 0, x, s, 8190, 64, use=use, Delta=D)
        for y in (0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8)
        for x, s in S
    )


for D in (65, 4096):
    out = []
    for goal in (0.5, 2.0**-20):
        f = (
            lambda T: T * 2.0**-132
            + T * T * 2.0**-257
            + 2 * T / w0(32)
            + T * 2.0**-120
            + 2 * T * T / w0(64)
            + emin(T, D, 63.5, S)
        )
        lo, hi = 80, 125
        for _ in range(14):
            x = (lo + hi) / 2
            if f(2.0**x) <= goal:
                lo = x
            else:
                hi = x
        out.append(round(lo, 3))
    print('depth', D, 'supply bits at 1/2, 2^-20', out, flush=True)
# Supply and theft together: add Theorem 2(b) of the closed log, with I = 2. Its finders run no key reader.
halved = bits.wf


def theft(T, D):
    bits.wf = w0
    e = 2 * emin(T, D, 64, S) + T * T * 2.0**-256 + T / w0(32)
    bits.wf = halved
    return e


for D in (65, 4096):
    f = (
        lambda T: T * 2.0**-132
        + T * T * 2.0**-257
        + 2 * T / w0(32)
        + T * 2.0**-120
        + 2 * T * T / w0(64)
        + emin(T, D, 63.5, S)
        + theft(T, D)
    )
    lo, hi = 80, 125
    for _ in range(14):
        x = (lo + hi) / 2
        if f(2.0**x) <= 0.5:
            lo = x
        else:
            hi = x
    print('depth', D, 'supply and theft bits at 1/2', round(lo, 3), flush=True)
# Bytes: C and kv (64 each) and ten points (2 + 32 each). Queries: ten lines at 12 zero bits.
# For comparison, the spend proof grinds 16, 16, 16 and 20 bits in its four rounds (PAY in merge_bound.py).
print('escrow bytes', 64 + 64 + 10 * 34, 'wallet calls', 10 * 2**12, 'spend grinding', 3 * 2**16 + 2**20)
