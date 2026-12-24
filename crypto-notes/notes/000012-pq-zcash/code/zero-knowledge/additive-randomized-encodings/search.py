# parameter search (floats) and exact-rational check of the basic, packed and k-party rows
from math import log2, comb, lgamma, log, ceil, log1p, expm1, isqrt
from fractions import Fraction as Fr


def lse(x):
    m = max(x)
    return m + log2(sum(2 ** (a - m) for a in x))


lc = lambda n, k: (lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)) / log(2)
PI = lambda D, q: -expm1(sum(log1p(-i / q) for i in range(D)))
lchi = lambda N, s, q, M: lse([lc(N, w) + (w - s) * log2(q - 1) - w * log2(M) for w in range(s + 1, N + 1)]) / 2 - 1
lcol = lambda N, t, p: lse([lc(N, w) + w * log2(p) + (N - w) * log2(1 - p) for w in range(t + 1, min(N, t + 80) + 1)])


def lg(x):
    return log2(x.numerator) - log2(x.denominator)


def usqrt(x, P=700):
    return Fr(isqrt((x.numerator << (2 * P)) // x.denominator) + 1, 1 << P)  # upper bound


def xpi(D, q):
    p = Fr(1)
    for i in range(D):
        p *= Fr(q - i, q)
    return 1 - p


def xplain(lq, D):
    q = 2**lq
    return xpi(D, q) + usqrt(Fr(q - 1, comb(D, D // 2))) / 2


def xpack(lq, D, N, t, s):
    q = 2**lq
    M = comb(D, D // 2)
    p = xpi(D, q)
    return (
        sum(comb(N, w) * p**w * (1 - p) ** (N - w) for w in range(t + 1, N + 1))
        + usqrt(sum(Fr(comb(N, w) * (q - 1) ** (w - s), M**w) for w in range(s + 1, N + 1))) / 2
    )


def ig(lq, D):
    return lse([log2(comb(D, 2)) - lq, (lq - log2(comb(D, D // 2))) / 2 - 1])


def plain(bits, sg, ole):
    B = None
    for lq in (range(bits, 4 * bits + 1, bits) if ole else range(sg, sg + 40)):
        d = 1 if ole else ceil(bits / lq)
        D = next((D for D in range(lq, lq + 2 * sg + 60) if ig(lq, D) <= -sg), None)
        if D and (B is None or (D + d * (D + 1)) * lq / 8 < B[0]):
            B = ((D + d * (D + 1)) * lq / 8, lq, D, d)
    return B + (round(lg(xplain(B[1], B[2])), 2),)


def pack(bits, sg, lqs):
    out = []
    for lq in lqs:
        q = 2**lq
        B = None
        m = ceil(bits / lq)
        for D in range(3, 24):
            p = PI(D, q)
            M = comb(D, D // 2)
            if p > 0.12:
                break
            t = 0
            for N in range(max(2 * m + 1, int((2 * sg + (2 * m - 1) * lq) / log2(M + q))), q + (m > 1)):
                by = N * (2 * D + 1) * lq / 8
                if B and by >= B[0]:
                    break
                while t < N - 1 and lcol(N, t, p) > -sg:
                    t += 1
                for tt in (t, t + 1):
                    s = N - 2 * m + 1 - tt
                    if s < 0 or tt >= N:
                        continue
                    if lse([lcol(N, tt, p), lchi(N, s, q, M)]) <= -sg and (not B or by < B[0]):
                        B = (by, lq, m, D, N, tt, s)
        if B:
            out.append(B)
    B = min(out)
    return B + (round(lg(xpack(B[1], B[3], B[4], B[5], B[6])), 2),)


A = range(8, 15)
for nm, bits, sg, ole, l in (
    ('bitOT', 1, 64, 0, A), ('bitOT', 1, 128, 0, A), ('bitOT', 1, 256, 0, A), ('eq52', 52, 64, 0, A),
    ('eq52', 52, 128, 0, A), ('eq52', 52, 256, 0, A), ('OT', 128, 64, 0, A), ('OT', 128, 128, 0, A),
    ('OT', 256, 128, 0, A), ('OT', 256, 256, 0, A), ('OT', 384, 256, 0, A), ('OLE', 128, 64, 1, (8, 16)),
    ('OLE', 128, 128, 1, (8, 16)), ('OLE', 256, 128, 1, (8, 16)), ('OLE', 256, 256, 1, (8, 16)),
):
    print(
        nm,
        bits,
        sg,
        'plain(B,lq,D,d,log)',
        plain(bits, sg, ole),
        'packed(B,lq,m,D,N,t,s,log)',
        pack(bits, sg, l),
        flush=True,
    )


# k-party forms; bounds use q<=2^lq in tau, q>=2^lq(1-2^-40) in pi (prime just below 2^lq, or q-1)
def kp(k, sg):
    B = None
    for lq in range(sg + 8, sg + 45):
        for n in range(sg, sg + lq):
            e = (
                lse([(lq - 1 - lc(2 * n, n)) / 2] + [(lq - lc(j * n, n)) / 2 - 1 for j in range(3, k)])
                if k > 2
                else -1e9
            )
            e2 = lse([(lq - lc(j * n, n)) / 2 - 1 for j in range(2, k + 1)] + [log2(comb(k * n, 2)) - lq])
            if max(e, e2) <= -sg:
                if not B or (2 * k * n + 1) * lq / 8 < B[0]:
                    B = ((2 * k * n + 1) * lq / 8, lq, n)
                break
    _, lq, n = B
    q = 2**lq
    T = lambda j, c=1: usqrt(Fr(c * q, comb(j * n, n))) / 2
    x1 = T(2, 2) + sum(T(j) for j in range(3, k))
    x2 = sum(T(j) for j in range(2, k + 1)) + Fr(comb(k * n, 2) * 2**40, q * (2**40 - 1))
    return B + (round(lg(x1), 2) if k > 2 else None, round(lg(x2), 2))


for sg in (64, 128, 256):
    for k in (2, 3, 5, 8, 64):
        print('kparty', sg, k, '(B,lq,n,log1,log2)', kp(k, sg), flush=True)


# sum test (packing for many parties, m=1, prime just below 2^lq and above k 2^52); bounds.py checks these rows exactly
def ks(k, sg):
    B = None
    lo = 53 + int(log2(k))
    for lq in range(lo, lo + 30):
        for t in range(12):
            for s in range(40):
                N = t + s + 1
                for n in range(2, 420):
                    by = N * (2 * k * n + 1) * lq / 8
                    if B and by >= B[0]:
                        break
                    col = lc(N, t + 1) + (t + 1) * (lc(k * n, 2) - lq)
                    if col > -sg:
                        break
                    ch = lambda lm: lse([lc(N, w) + (w - s) * lq - w * lm for w in range(s + 1, N + 1)]) / 2 - 1
                    if ch(lc(2 * n, n)) > -sg:
                        continue
                    e = lse([ch(lc(2 * n, n) - 1)] + [ch(lc(j * n, n)) for j in range(3, k)])
                    e2 = lse([col] + [ch(lc(j * n, n)) for j in range(2, k + 1)])
                    if max(e, e2) <= -sg:
                        B = (by, lq, t, s, n, round(e, 2), round(e2, 2))
                        break
    return B


for sg in (64, 128, 256):
    for k in (3, 5, 8, 64):
        print('ksum', sg, k, '(B,lq,t,s,n,log1,log2)', ks(k, sg), flush=True)


# sum from a shuffle, two parties: U part of L bits cut in W words of w bits, n shares each, tag ceil(log W)
def shuf(L, sg):
    B = None
    for w in range(8, 200):
        W = ceil(L / w)
        tag = ceil(log2(W))
        n = next(n for n in range(sg, 2000) if log2(W) + (w + 1 - lc(2 * n, n)) / 2 - 1 <= -sg)
        c = n * W * (w + tag) / 8
        if not B or c < B[0]:
            B = (c, w, W, n, n * W)
    return B


for nm, a in (('OT128@128', pack(128, 128, (10,))), ('eq52@128', pack(52, 128, A)), ('eq52@256', pack(52, 256, A))):
    print(
        'shuffle',
        nm,
        a[4] * (a[3] + 1) * a[1],
        'bits (B,w,W,n,msgs)',
        shuf(a[4] * (a[3] + 1) * a[1], 128 if '@128' in nm else 256),
    )
# constants of Corollary 9 (constant rate), q=2^16, a=b=10: exponents per block of chi^2 and of the binomial term, bits
# per OLE, padding factor
q = 65536
M = comb(20, 10)
print(
    'AG',
    log2(1 + (q - 1) / M) - log2(q - 1) / 8,
    -(1 / 8) * log2(1 / 8) - (7 / 8) * log2(7 / 8) + log2(190 / q) / 8,
    4 * 41 * 16,
    1024 / 51,
)
