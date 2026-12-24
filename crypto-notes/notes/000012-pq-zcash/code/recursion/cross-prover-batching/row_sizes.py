# Upload and verifier calls of the row proof (Section D), for a statement of N 12-round Keccak calls.
# The first line is the 52-call path statement of Section H. For larger statements we search for the
# smallest upload, keeping the first and last round errors at 2^-128 and 2^-100 before grinding.
# The aggregator's time is scaled from the stages measured for 1,024 path proofs at 12 rounds (timings.out): hashing and
# the batch proof by the calls, the multipliers of g by w0 (r + 1) t, and the rest of the front end by w0 t.
import os, re
from math import ceil, lgamma, log, log2
f = 128
def lc(n, k): return (lgamma(n+1) - lgamma(k+1) - lgamma(n-k+1)) / log(2)
def blocks(n): return n // 136 + 1                # calls to hash n bytes
def rows(N, m):
    per_round = ceil(N / (m // 64))               # a lane holds m/64 states
    m1 = 12 * per_round
    slots = 30 * ceil((m1 + 1) / 30)              # m_Q + 1; a row has 30 free components
    # lanes, one more state per call, two packs of 16-bit quotients, two pads, six masks
    return m1 + per_round + 32 * slots // 30 + ceil(2 * f / 30) + 6
def count(w0, m, r, t):
    k = 2 * m; depth = ceil(log2(2**16 // t))
    leaf = 32 + 2 * w0 + 8                        # salt, rows, U_0
    msgs = [8 * (k + r), 16 * (2 * m - 1), 6 * (k + 2 * f)]   # g, P, z_1 to z_3
    upload = 128 + 32 + 4 * 6 + t * (leaf + 64 * depth) + sum(msgs)
    calls = t * (blocks(leaf) + depth) + t - 1 + sum(map(blocks, msgs)) + 4
    return upload, calls
def shape(N, m):
    w0 = rows(N, m); k = 2 * m
    for r in range(1, 2000):
        a = max(k + 3 * r, k + 2 * f + r)
        if (r + 1) * (64 - log2(w0)) - lc(2**16, k + 2 * r + 1) + lc(a - r - 1, k + r) >= 128: break
    t = next(t for t in range(1, 200) if t * log2(t * (2**16 // t) / (a - 1)) >= 100)
    return w0, m, r, t
log_ = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'timings.out')).read().split('== r12')[1]
us = {k: float(v) for k, v in re.findall(r'([a-z4]+) ([0-9.]+)', re.search(r'n 1024: .*?; us (.*?);', log_).group(1))}
pin = float(re.search(r'multipliers of g ([0-9.]+)', log_).group(1))
by_calls = sum(us[k] for k in ('hashes', 'absorb', 'commit', 'weights', 'fold', 'layers', 'open'))
by_rows = sum(us.values()) - by_calls - pin
def ms(w0, m, r, t):
    tiles = ceil(count(w0, m, r, t)[1] / 64)      # calls are padded to a multiple of 64
    return by_calls * tiles / 7e3, pin * w0 * (r + 1) * t / (376 * 94 * 16e3), by_rows * w0 * t / (376 * 16e3)
def show(N, s): print('statement calls %d: w0 %d, m %d, r %d, t %d, upload %d bytes, verifier calls %d, aggregator %.1f ms (calls %.1f, multipliers of g %.1f, rest %.1f)' % (N, *s, *count(*s), sum(ms(*s)), *ms(*s)))
show(52, (rows(52, 256), 256, 93, 16))
for N in (1400, 2048):
    show(N, min((shape(N, m) for m in (256, 512, 1024, 2048, 4096)), key=lambda s: count(*s)))
