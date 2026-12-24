"""The walk over erasures at 25 parties: all polynomials of degree 12 that fit 17 points."""
import numpy as np
from numba import njit

Q, N, T, E = 8380417, 25, 17, 12


@njit(cache=True)
def _power(b, e):
    r = 1
    while e:
        r, b, e = r * b % Q if e & 1 else r, b * b % Q, e >> 1
    return r


@njit(cache=True)
def _fits(y, drops):
    """For each set of four erased points decode the other 21 up to four errors, and list the masks of points that fit."""
    out, pw = [0][:0], np.ones((N, E + 5), np.int64)
    for i in range(N):
        for j in range(1, E + 5):
            pw[i, j] = pw[i, j - 1] * (i + 1) % Q
    for drop in drops:
        m, r = np.zeros((21, 22), np.int64), 0
        for i in range(N):
            if i != drop[0] and i != drop[1] and i != drop[2] and i != drop[3]:
                m[r, :17], m[r, 17:21], m[r, 21] = pw[i], (Q - y[i]) * pw[i, :4] % Q, y[i] * pw[i, 4] % Q
                r += 1
        s, piv, r = np.zeros(21, np.int64), np.zeros(21, np.int64), 0
        for c in range(21):
            k = r
            while k < 21 and m[k, c] == 0:
                k += 1
            if k < 21:
                m[k], m[r] = m[r].copy(), m[k].copy()
                m[r] = m[r] * _power(m[r, c], Q - 2) % Q
                for k in range(21):
                    if k != r and m[k, c]:
                        m[k] = (m[k] + (Q - m[k, c]) * m[r]) % Q
                piv[r] = c
                r += 1
        if m[r:, 21].any():
            continue
        for k in range(r):
            s[piv[k]] = m[k, 21]
        num = s[:17].copy()
        for k in range(16, 3, -1):  # divide by the monic locator
            num[k - 4 : k] = (num[k - 4 : k] + (Q - num[k]) * s[17:21]) % Q
        if num[:4].any():
            continue
        mask, n = 0, 0
        for i in range(N):
            if (num[4:] * pw[i, :13] % Q).sum() % Q == y[i]:
                mask, n = mask | 1 << i, n + 1
        if n >= T and mask not in out:
            out.append(mask)
    return out
