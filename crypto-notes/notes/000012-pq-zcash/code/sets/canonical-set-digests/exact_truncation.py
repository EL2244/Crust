# Blind-digest rows with the exact truncated mass (by FFT), integer types
import numpy as np
from math import log2, lgamma, log, pi, tan, ceil, sqrt
from scipy.linalg import eigh_tridiagonal


def row(t, F, n=8191):
    t = np.array(t)
    m = t.sum()
    L = 60
    w, v = eigh_tridiagonal(2 + F * np.arange(L), -np.ones(L - 1), select='i', select_range=(0, 0))
    p1 = abs(v[:, 0])
    b = len(t) - 1
    S = np.array([np.concatenate([np.zeros(a), p1, np.zeros(b - a)]) for a in range(b + 1)])
    ov = np.ones(b + 1)
    for _ in range(200):
        p0 = (t / ov) @ S
        p0 /= np.linalg.norm(p0)
        ov = S @ p0
    q = S * p0 / ov[:, None]
    P = 1 << 17
    f = np.ones(P // 2 + 1, complex)
    for a in range(b + 1):
        f *= np.fft.rfft(q[a], P) ** t[a]
    d = np.fft.irfft(f, P)
    keep = d[: n + 1].sum()
    om = -(t @ np.log2(ov)) - log2(keep)
    H = (lgamma(m + 1) - sum(lgamma(x + 1) for x in t)) / log(2)
    print(
        t.tolist(),
        'keep %.3f logOm %.2f l %d B %d cost %.2f'
        % (keep, om, H - 3, (H - 3) // 8, 2 * om + 5 + log2((H + 2) * log(2))),
    )


row([390, 591, 390, 112], 0.02622)
row([383, 633, 383, 85, 7], 0.02622)
row([370, 613, 370, 82, 6], 0.02356)
row([367, 609, 367, 82, 6], 0.02356)
row([281, 429, 281, 81, 10], 0.01)
row([1329, 1063], 0.06176)
row([1274, 1020], 0.05549)
print('window constant, success', pi * pi * log2(np.e) / 16, (7 / 8) * (0.75) * (1 - (7 / 8) ** 16))
c = ceil(8 * 128 * log(2) * (1 + tan(pi / 32) ** 2) ** 512)
print('encryption: copies, log advantage factor, MB per bit', c, log2(c * sqrt(3)), c * (512 * 4 + 1) / 8e6)
print(
    'encryption: log copies, log of the largest useful eps_col, log floor, GB for 256 bits %.2f %.2f %.2f %.2f'
    % (log2(c), -2 * log2(c * sqrt(3)), log2(c) - 128, 256 * c * (512 * 4 + 1) / 8e9)
)


# Theorem 8: the largest number of vectors of one size in {0..B}^m
def log_slice(m, B):
    p = np.ones(1)
    for _ in range(m):
        p = np.convolve(p, np.full(B + 1, 1 / (B + 1)))
    return log2(p.max()) + m * log2(B + 1)


Bs = range(1, 41)
v, B, m = max((log_slice(int(sqrt(8191 / B)), B), B, int(sqrt(8191 / B))) for B in Bs)
print('quotient: largest slice at n = 8191: log %.2f, B %d, m %d' % (v, B, m))
n, B, m = min((m * m * B, B, m) for B in Bs for m in [next(m for m in range(1, 400) if log_slice(m, B) > 256)])
print('quotient: least n for a slice above 2^256: n %d, log n %.2f, B %d, m %d' % (n, log2(n), B, m))
