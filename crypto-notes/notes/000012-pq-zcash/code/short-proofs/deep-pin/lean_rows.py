# Parameters of the Lean row certificates: the dp rows of sizes.out with nu<=27, at pin and projection errors 2^-129
# (P1) and 2^-257 (P2), without grinding.
# The computable bound is evaluated in log2 with a margin; it is looser than the full sum, so some rows need a larger t.
import ast
from math import log2, lgamma, log, ceil, floor


def lc(n, k):
    return sum(log2(n - i) for i in range(k)) - lgamma(k + 1) / log(2)


def ls(x):
    m = max(x)
    return m + log2(sum(2 ** (y - m) for y in x))


print(
    'lam B nu | t, certified t, added bytes | s0 of the certificate, s0, full-rank share | heavy lengths, mu and alpha in units of 2^-(lam+7)'
)
for l in sorted(open('sizes.out')):
    m, B, lam, p = l.split(' ', 3)
    p = ast.literal_eval(p)
    if m != 'dp' or p['w'] > 27:
        continue
    e = int(lam) + 1
    h, L, k, a, t, t0, D, D2 = [p[x] for x in 'h L k a t t0 D D2'.split()]
    n = 2**h
    ka = k - 1
    c = log2(1.03)
    Q = 2 * L
    assert 1 + a * n / 2**Q * 1.03 <= 1.03 and 2 * (2**L + 1) * n <= 2**Q * (a + 1 - ka - t0)
    f = 2 ** (lc(n, ka) + lc(n, t0) - Q * t0 - lc(a, ka) + e)
    best = None
    Nc = lambda s, u: s * L + 1e-4 + lc(n, k + s) - lc(a - u, k + s)
    Nm = lambda s, u: min(Nc(s, u), lc(n, k + 2 * s) - lc(a - u, k + 2 * s))
    wb = lambda s, u: lc(n, u) - Q * (s + u)
    SC = lc(n, ka) + h * (t0 - 1) + 2 * h - 1 + 1e-4
    for ja in (1, 4, 16, 24):
        j = floor((64 * (1 - f - 1e-3) - ja) / 2)
        if j < 1:
            continue
        w0 = log2(j) - 6 - e
        hl = []
        for s in range(8):
            u = 0
            while c + wb(s, u) > w0 - 1e-6:
                u += 1
            hl.append(u)
        H = ls([Nm(s, u) for s in range(8) for u in range(hl[s])])
        Li = ls(
            [c + Nm(s, hl[s]) + wb(s, hl[s]) for s in range(8)]
            + [2 * c + Nc(s, hl[s] + 1) + wb(s, hl[s] + 1) for s in range(8)]
            + [2 * c + 1 + Nc(8, 0) - 8 * Q]
        )
        pc = log2(ka + 2 * t0 - 1)
        b = ls([2 * H - 1 + pc, 2 * Li + pc - 2 * w0, SC - (log2(ja) - 6 - e)]) + e + 0.01
        if not best or b < best[0]:
            best = (b, j, ja, [x for x in hl if x])
    b, j, ja, hl = best
    tt = max(t, ceil(b / L))
    assert len(hl) - 1 < D
    print(lam, B, p['w'], '|', t, tt, (tt - t) * L / 8, '|', len(hl) - 1, p['s0'], round(f, 3), '|', hl, j, ja)
