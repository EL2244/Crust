"""The share of responses with more than 80 hints, and the share of lists without a pair, for 2^13 .. 2^15 offsets (in the clear; nonces as rounded Gaussians). Arguments: nonces, seed, f, then offsets / 512."""
import sys
from moulin import *
f = int(sys.argv[3]); L = float(row.L); g = (2 * f + 1) / (f + 1)
S1, S2 = (L / 18 * (1 + float(row.AL1) * g)) ** .5, (L / 36 * (1 + float(row.AL2) * g)) ** .5                  # the nonce and the noise of 2f + 1 rounders
r = np.random.default_rng(int(sys.argv[2])); n = int(sys.argv[1])
rho = r.bytes(32); s = r.integers(-2, 3, 2048); t = mldsa.img(rho, s % Q); t1 = mldsa.unpack(10, mldsa.pk_encode(rho, t)[32:])
t0, _ = mldsa.pick_tables(rho)
def off(k):
    o = np.zeros(1024, I64); a, b = k % 512, k // 512
    o[a % 256] = 1 - 2 * (a // 256); o[256 + b] = 1
    return o
tb = []
for b in range(64):
    o = np.zeros(1024, I64); o[256 + b] = 1
    tb.append(mldsa.rd14(mldsa.mul_a(rho, o)).astype(np.uint16))
for lg in map(int, (sys.argv[4:] or ['16', '32', '64'])):
    over = tot = none = 0
    for _ in range(n):
        y = cat(np.rint(r.normal(0, S1, 1024)), np.rint(r.normal(0, S2, 1024)))
        base = mldsa.rd14(mldsa.img(rho, y % Q)).astype(np.uint16)
        cost = np.concatenate([mldsa._COST[(t0 + (base + tb[e])) & 1023].sum(axis=1, dtype=I64) for e in range(lg)])
        seen, got = [], None
        for k in np.argsort(cost, kind='stable')[:32]:
            k = int(k); c = arr(mldsa.sample_in_ball(r.bytes(32)))
            if (auto2(c)[1:128] ** 2).sum() > 930: continue
            got = next(((x, (k, c)) for x in seen if pairs(x[1], c)), None)
            if got: break
            seen.append((k, c))
        if not got: none += 1; continue
        for k, c in got:
            w1 = (base.astype(I64) + t0[k % 512] + tb[k // 512] + 512) % 45056 // 1024
            z = (y[:1024] + off(k) + mldsa.mul_c(c, s[:1024])) % Q
            h = mldsa.decompose((mldsa.mul_a(rho, z) - mldsa.mul_c(c, t1 << 13)) % Q)[0] != w1
            over += h.sum() > 80; tot += 1
    print(512 * lg, 'offsets: over 80 hints', over, 'of', tot, 'no pair', none, flush=True)
