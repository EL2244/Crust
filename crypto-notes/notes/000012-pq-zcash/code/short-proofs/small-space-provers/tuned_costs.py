# Tuned Batch (one-bit shears, column fold, unequal arities), in bits. k=128, s bits a configuration.
import sys, math
from functools import lru_cache

sys.setrecursionlimit(100000)
lg = math.log2


def run(k, m, ls, lf, extra, s):
    L = 2**lf
    e = k * L + k * math.ceil(m / lf)
    Del = 2 ** math.ceil(lg(2 * L * e))
    a0 = max(math.ceil(lg(3 * (e + 1) ** 2)), round(lg(Del)))
    astar = math.ceil(a0 / lf) * lf + extra * lf
    D = m * math.floor(lg(4 * k))
    need = max(m, k + lg(D + Del + 2))
    M = 162 if need <= 162 else 486

    @lru_cache(None)
    def B(rem, a):  # (passes0,passes1,bits0,bits1,maxmsg): value = x0 + x1*n, n = shears in io
        if rem == 0:
            return (m + 1.0, m + 1.0, M * (3.0 * m * s + 2 * s), M * (m * (D + 2) + 1) * 2.0 * s, M * (D + 2) * 2.0 * s)
        sp = ls if rem % ls == 0 else rem % ls
        W = (2.0**sp + 1) * s
        c = B(rem - sp, a + sp)
        if 2**a <= Del:
            return (1 + c[0], c[1], 2.0**a * W + c[2], c[3], max(c[4], 2.0**a * W))
        r = max(0, math.ceil((a - astar) / lf))
        d = B(rem, a - lf)
        sh = sum(a - i * lf for i in range(1, r + 1))
        nm = sh + 1
        stage = sum((a - i * lf) * (a - (i - 1) * lf) for i in range(1, r + 1))
        return (
            4 + r + stage + sh + nm * (a + 1) + c[0] + d[0] + d[1] * nm,
            c[1] + d[1],
            M * (Del * W + 2 * W + r * L * Del + stage * (D + 2) + nm * (a * (D + 2) + 1) * 2 * s + 2.0 ** (a - r * lf))
            + c[2]
            + d[2]
            + d[3] * nm,
            c[3] + d[3],
            max(c[4], d[4], M * Del * W, M * 2.0 ** (a - r * lf), M * L * Del),
        )

    v = B(m, 0)
    return dict(
        L=L,
        lgLam=ls,
        e=e,
        lgDel=round(lg(Del)),
        astar=astar,
        M=M,
        passes=round(lg(v[0]), 1),
        proof=round(lg(v[2]), 1),
        maxmsg=round(lg(v[4]), 1),
    )


s = 1024


def best(m, key):
    b = None
    for lf in range(1, 9):
        if m % lf:
            continue
        for ls in range(lf, 37, lf):
            for extra in range(0, 26 // lf + 1):
                r = run(128, m, ls, lf, extra, s)
                # compiled: pending messages, or 2^20 bits a pass
                r['space_or_proof'] = round(max(r['maxmsg'] + lg(2 * m / lf), r['passes'] + 20), 1)
                if b is None or r[key] < b[key]:
                    b = r
    print(m, 'trace', m + 10, 'windows', (m + 10 + 20) / 2, b, flush=True)


print('least proof; all figures lg; windows = Micali proofs of 2^20 bits over windows')
for m in (24, 28, 32, 33, 34, 35, 36, 40, 48, 64, 72, 80, 84, 90, 96, 128):
    best(m, 'proof')
print('least larger of space and compiled proof')
for m in (40, 48, 54, 56, 60, 64, 72):
    best(m, 'space_or_proof')
