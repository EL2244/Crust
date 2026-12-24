"""Level of Lean's joined bound for Nunatak (Whole.Signed.Late.unforgeable'), by the method of security/margins.md.

One key generation, 2^64 signatures at 6.57 attempts, batches of 16 attempts, ML-DSA-87 on the links of key generation.
Prices are those of Tables 1 and 2 and of the table of instances in security/margins.md. A solver as written draws
2^35 bits at a call; in gates this is set against the 2^18 gates of the call. Terms in hash calls are Lean's
(Engine/Statement/Bound.lean, Engine/Keygen/Statement/Game.lean), at three asks a batch unless a line says otherwise.
An ask is one to join, adopt or deal, and Lean counts it whether it is answered, refused or repeated.

Run: python3 nunatak-lean-level.py
"""
from math import log2
q = 8380417
attempts = 64 + log2(6.57)
batches = attempts - 4
requests, runs = batches + log2(3), batches + 1
models = {  # stock, MLWE-65, masks, ML-KEM-1024, ML-DSA-87, one hash call
    'core':  (181.0, 181.0, 257.2, 252.6, 250.6, 0),
    'gates': (203.8, 203.8, 276.4, 262.3, 267.0, 18)}
def level(ts): return -log2(sum(2.0 ** -t for t in ts))
print('attempts 2^%.1f, batches 2^%.1f, requests 2^%.1f' % (attempts, batches, requests))
calls = [256 - log2(10) - requests, 256 - runs, 11 * log2(q) - log2(31), 248, 256 - log2(31)]
print('terms in calls: keys %.1f, weights %.1f, key generation %.1f and %.1f, PRF %.1f' % tuple(calls))
for m, (stock, m65, mask, kem, link, h) in models.items():
    for name, p in (('masks', mask), ('MLWE-65', m65)):
        for solver, f in (('on demand', 0), ('as written', 35 - h)):
            ts = [stock - f, p - log2(3) - attempts - f, kem, link - 1] + [c + h for c in calls]
            print('%-5s %-7s %-10s level %.1f margin %+.2f' % (m, name, solver, level(ts), level(ts) - stock))
print('at 2^128 calls, core: keys 2^%.1f, masks 2^%.1f, stock 2^%.1f' % (128 - calls[0], 128 - 257.2 + log2(3) + attempts, 128 - 181.0))
for f in (0, 35): print('MLWE-65 terms reach 1 at 2^128 work from 2^%.1f attempts (factor 2^%d)' % (181 - 128 - f - log2(3), f))
print('honest work: reads 2^%.1f bytes, simulated passes at most 2^%.1f' % (batches + log2(80) + 39, attempts + log2(208 * 814 * 813)))
two = [256 - log2(10) - batches - 1] + calls[1:]
stock, m65, mask, kem, link, h = models['gates']
ts = [stock, mask - log2(3) - attempts, kem, link - 1] + [c + h for c in two]
print('two asks a batch: keys %.1f, 2^%.1f at 2^128 calls; gates, masks, on demand: margin %+.2f' % (two[0], 128 - two[0], level(ts) - stock))
print('code, 64 requests for each begin or join: MLWE-65 terms as written reach 1 at 2^128 calls from 2^%.1f such calls, and at 2^20 such calls from 2^%.1f calls' % (181 - 128 - 35 - log2(3 * 64), 181 - 35 - log2(3 * 64) - 20))
print('asks in all, those past three being asks to deal, refused and repeated ones included: margin on demand at the masks, and the two key terms at 2^128 calls')
def margin(m, asks, runs=runs):
    stock, m65, mask, kem, link, h = models[m]
    return level([stock, mask - log2(3) - attempts, kem, link - 1] + [c + h for c in [256 - log2(10) - asks, 256 - runs] + calls[2:]]) - stock
for k in (3, 6, 18, 80):
    asks = batches + log2(k)
    print('  %2d a batch, 2^%.1f: core %+.2f, gates %+.2f; 2^%.1f' % (k, asks, margin('core', asks), margin('gates', asks), log2(10) + asks - 128))
print('  three a batch and 2^70 asks to start a run: gates %+.2f' % margin('gates', requests, 70))
slips = lambda n, Q: (10 * n * (5 * n + Q) + 2 ** 58 * (Q + 2 ** 65)) / 2 ** 256  # keys twice, and the weights at 2^58 runs and 2^64 reads
for n in (59, 64): print('at 2^58 runs and 2^%d asks: 2^%.1f at 2^128 calls, %.2f at 2^192' % (n, log2(slips(2 ** n, 2 ** 128)), slips(2 ** n, 2 ** 192)))
def bad(runs, n, reads, Q):
    """slipBound of Engine/Statement/Bound.lean over GF(2^256), all seven kinds, at Q calls in each class; degrees at their cap of 60."""
    names, E = Q + n, 2 ** 256
    key, c = 5 * n * (5 * n + Q) / E, Q + 36 * reads + 18 * names
    return (runs ** 2 / 2 ** 257 + names * (65 * names + 64 * runs) / 2 ** 512 + key + (reads / E + key) + reads / E
            + c * 63 / E + c ** 2 * 2 / 2 ** 512 + runs * 301 / E + runs * (Q + 2 * reads) / E)
def reach(runs, n, reads):
    lo, hi = 128.0, 256.0
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if bad(runs, n, reads, 2.0 ** mid) < 1 else (lo, mid)
    return lo
for name, counts in (('2^58 runs, 2^59 asks', (2.0 ** 58, 2.0 ** 59, 2.0 ** 64)), ('2^64 signatures, three asks a batch', (2 ** runs, 2 ** requests, 80 * 2 ** batches))):
    print('all bad events at %s: 2^%.1f at 2^128 calls, 1 at 2^%.1f calls' % (name, log2(bad(*counts, 2.0 ** 128)), reach(*counts)))
print('with no call, the two key terms 50 n^2 / 2^256 reach 1 at n = 2^%.1f asks' % ((256 - log2(50)) / 2))
