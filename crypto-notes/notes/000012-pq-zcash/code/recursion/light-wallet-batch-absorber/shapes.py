# Upload bytes and hash calls of the best column shape for a payload of P cells, with up to t0 columns expanded from
# seeds.
from math import lgamma, log, ceil, log2


def lc(n, k):
    if k < 0 or k > n:
        return -1e9
    return (lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)) / log(2)


def tree(M, t, ar):
    # expected sibling digests sent and hash calls for uniform t-subset, arity ar
    sib = 0
    calls = 0
    s = 1
    M0 = M
    while s < M0:
        a = ar if s * ar <= M else -(-M // s)
        p0 = 2 ** (lc(M - s, t) - lc(M, t))
        pp = 2 ** (lc(M - s * a, t) - lc(M, t))
        sib += (M / s) * (p0 - pp)
        calls += max(1, M / (s * a)) * (1 - pp)
        s *= a
    return sib, calls


def ev(P, M, k, sl, t0, g, ar, lam=128, dg=32, unit=16):
    # dg: bytes in a digest; unit: bits in an entry of a test row
    rows = ceil(P / k) + 2
    for t in range(12, M):
        D = k + t
        A = D - 1 + sl
        if A >= M:
            return None
        if lc(M, t) - lc(A, t) + g >= lam:
            break
    hb = lam + lc(M, D + 1) - (lc(A, D) if sl > 0 else 0)  # sets of size>=A+1: >=C(A,D) bad (D+1)-subsets
    h = unit // 8 * ceil(hb / unit)
    L = 16 * rows + h
    T0 = min(t0, t)
    z = t * T0 / M
    sib, calls = tree(M, t, ar)
    up = (t - z) * (L + 16) + 16 * z + dg * sib + k * (h + 16) + 1072 + 2048 + 32 * ceil(log2(rows)) + 80
    up += 4 * (dg - 32)  # the digests in the stub
    b3 = t * ceil((L + 16) / 64) + calls * ceil(ar / 2) + ceil(D * h / 64) + ceil(D * 16 / 64) + 32 + 8
    kc = t * ceil((L + 20) / 168) + calls + ceil(D * h / 168) + ceil(D * 16 / 168) + 13 + 4
    cb = M * ceil((L + 16) / 64) + M
    ck = M * ceil((L + 20) / 168) + M / (ar - 1)
    return dict(
        M=M,
        k=k,
        t=t,
        D=D,
        sl=sl,
        h=h,
        L=L,
        z=round(z, 1),
        sib=round(sib),
        up=round(up),
        b3=round(b3),
        kc=round(kc),
        cb=cb,
        ck=round(ck),
        mul=(h // 16 + 2) * rows * D,
    )


KS = (32, 36, 40, 42, 48, 56, 63, 72, 84, 95, 108, 126, 138, 152, 168, 189, 216, 252, 300, 350, 420, 512)
SL = (0, 4, 8, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384)
for P in (1512, 2000, 6300, 45000):
    for M in (512, 1024, 2048, 4096, 8192):
        R = [ev(P, M, k, sl, 64, 4, 4) for k in KS for sl in SL]
        R = [r for r in R if r]
        for key in ('up', 'kc'):  # least upload; fewest Keccak calls of the verifier
            print(P, key, min(R, key=lambda r: r[key]))

print('# 512 columns, none from seeds, test rows over GF(2^128): least upload in bytes')
for P in (1512, 2000, 6300, 45000):
    for dg, ar in ((32, 4), (64, 2)):
        R = [ev(P, 512, k, sl, 0, 4, ar, dg=dg, unit=128) for k in KS for sl in SL]
        best = min((r for r in R if r), key=lambda r: r['up'])
        print(P, 'digest bits', 8 * dg, 'arity', ar, 'up', best['up'], 'k', best['k'], 't', best['t'])
