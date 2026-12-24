# Bytes and server work of the retrieval protocol sketched in Section 3, by the formulas of Appendix D. One payment is
# one entry.
import contextlib, io, os, re, runpy, sys
from functools import lru_cache
from math import ceil, log, log2, sqrt

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'private-batch-lookup', 'costs'))
import fixed, free

# The session ring and the clue.
Q = 63 * 2**21 + 1
LQ = 27
D = 2048  # prime modulus, its bits, ring degree
# subgaussian parameters of session secrets (ternary) and errors
SZ, SE = sqrt(2 / 3), 3.19
n, BU = 2048, 18  # dimension of the clue and bits kept of u
# degree of the challenge field, bytes of one of its elements
EXT = 6
EB = EXT * LQ / 8
# low limb; opened columns; inverse code rate; most rows of the shared table
LIMB = 2**12
T = 192
RATE = 4
ROWS = 512

# Inputs from other pages.
# windows of 512 blocks a day; entries a window at one payment a second
WINDOWS = 2.25
PER_WINDOW = 38400
# bytes of an entry: a payment of 2,272 bytes and the 32-byte hash
ENTRY = 2304
# a day of tag lookup
TAG_DAY = {
    1: fixed.day(fixed.wallet(*fixed.load(1))),
    10: fixed.day(fixed.wallet(*fixed.load(10))),
    100: free.tagged(100),
}
TAG_BITS = fixed.X  # bits of a filter item that serve the tag
# final wrap of merged proofs (hiding-binary-iop, 6.1); a tie
MERGED, TIE = 52e3, fixed.TIE['range']
# server seconds for one row of a 1 GiB table (abort-safe-linear-pir, 5)
FETCH_S = 0.12
with contextlib.redirect_stdout(io.StringIO()):
    _ses = runpy.run_path(os.path.join(HERE, '..', 'abort-safe-linear-pir', 'models', 'record_bytes.py'))['ses']
fetch = lambda N, K: 1e6 * _ses([(N * ENTRY, K)], 5)


# Server rates, per second on one core, measured by kernels.c.
def rates():
    t = open(os.path.join(HERE, 'kernels_time.out')).read()
    return {k: float(v) * 1e6 for k, v in re.findall(r'(\w+) ([0-9.]+) M/s', t)}


class Packing:
    """d0 digits for u; key switching with dg digits of lb bits above a dropped part of LQ - dg lb bits; depth L; masks kept to ub bits."""

    def __init__(s, k, d0, dg, lb, L, ub):
        s.k, s.d0, s.dg, s.lb, s.L, s.ub = k, d0, dg, lb, L, ub
        s.B, s.B1, s.g1, s.dm = 2 ** ceil(BU / d0), 2**lb, 2 ** (LQ - dg * lb), 2 ** (LQ - ub)

    def deviation(s):  # sigma_ses of Lemma 7
        return sqrt(
            D
            * (
                SE**2 * s.d0 * (n // s.k) * (s.B / 2) ** 2
                + s.L * (2 * s.dg * SE**2 * (s.B1 / 2) ** 2 + SZ**2 * (s.g1 / 2) ** 2)
                + SZ**2 * (s.dm / 2) ** 2
            )
        )

    # bound on all N k coefficients, except with probability 2^-bits
    def noise(s, N, bits=128):
        return s.deviation() * sqrt(2 * log(2) * (bits + 1 + log2(N * s.k))) + n

    def keys(s):
        return (s.d0 * (n // s.k) + (2 ** (s.L + 1) - 2) * 2 * s.dg) * D * LQ / 8

    def masks(s, N):
        return ceil(ceil(N * s.k / D) / 2**s.L) * D * s.ub / 8

    # a row holds a power of two of consecutive ciphertexts, at least 2^L
    def rows(s, N):
        c = ceil(N * s.k / D)
        return ceil(c / 2 ** max(s.L, ceil(log2(c / ROWS))))

    def table(s):
        return s.d0 * n + s.k + 2 * s.dg * s.k  # entries of the shared table for one clue


def step(levels):
    return LIMB * ceil(Q / levels / LIMB)  # the range proved for a remainder


def paths(leaves):  # expected bytes of Merkle siblings for T random leaves
    d = lambda m: m * (1 - (1 - 1 / m) ** T) if m > 1 else 1
    t, m = 0, 2 ** ceil(log2(leaves))
    while m > 1:
        t += 2 * d(m // 2) - d(m)
        m //= 2
    return 32 * t + 32


@lru_cache(None)
# bytes to open a functional of m extension elements: send them, or commit in f rows and recurse
def tail(m):
    best = m * EB
    for f in (4, 8, 16, 32, 64):
        if m > 4 * f * T / RATE:
            best = min(best, T * f * EB + paths(RATE * m / f) + 2 * log2(f) * EB + tail(ceil(m / f)))
    return best


# the proof of step 3: bytes, and the lengths committed for this wallet
def proof(P, N, nK, levels):
    M = N * P.k * nK
    X = N * P.table()
    g = ceil(log2(2 * M))
    R = P.rows(N)
    fixed = (
        sum(3 * l + 4 for l in range(1, g + 1)) * EB
        + 4 * ceil(M / Q) * (LIMB + step(levels) // LIMB)
        + T * R * LQ / 8
        + paths(RATE * X / R)
    )

    def rest(r):
        m = ceil(X / R + M / r)
        return T * r * LQ / 8 + paths(RATE * M / r) + 2 * log2(r) * EB + tail(m), m, r

    b, m, r = min(rest(r) for r in (16, 32, 64, 128, 256))
    return fixed + b, m, r


def server(P, N, nK, K, levels, R):  # core-seconds for one wallet and window
    M = N * P.k * nK
    _, m, r = proof(P, N, nK, levels)
    base = EXT * m + M
    mac = N * nK * (P.d0 * n + 2 * P.dg * P.k * P.L) + EXT * N * P.table()
    bfly = M * log2(D) / 2 + RATE * base * log2(m) / 2
    ext = 30 * M + 8 * m
    return dict(
        mac=mac / R['mac'],
        ntt=bfly / R['butterfly'],
        ext=ext / R['ext'],
        hash=4 * RATE * base / R['hash'],
        fetch=K * FETCH_S * N * ENTRY / 2**30,
    )


def day(P, rate, nK, K, levels):  # bytes a day, by item
    N = rate * PER_WINDOW
    w = dict(
        tests=N * nK * P.k * log2(levels) / 8,
        masks=P.masks(N),
        keys=nK * P.keys(),
        proof=proof(P, N, nK, levels)[0],
        merged=MERGED + TIE,
        fetch=fetch(N, K),
    )
    o = {a: WINDOWS * b for a, b in w.items()}
    o['own'] = TAG_DAY[rate] - TAG_BITS * rate * 86400 / 8
    o['total'] = sum(o.values())
    return o
