#!/usr/bin/env python3
"""levels.py FOLDER : writes levels.bin, the certificates of the commitment levels of seal.fmt (unmasked seals), top.fmt and batch.fmt.

Format i, seals first, has 30 words from 30 i on, five to a level: a0, d, D, N, th0 (Lean LvC). The batch follows the last
of them, with seven words for a first level without pins (a0, d, G, e, u, th, s; Lean UdC), and then 30 words as before.
For each level the script takes the least agreement that it finds. It reports the levels whose queries do not suffice.
"""
import os
import struct
import sys
from math import isqrt

Q = 1 << 128


def root(a, b, i):
    """The least u with u^i b >= a."""
    lo, hi = 0, 1
    while hi ** i * b < a:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        lo, hi = (lo, mid) if mid ** i * b >= a else (mid, hi)
    return hi


def queries_ok(x, n, t, gq, agree):
    return ((agree - 1) ** t * Q + n ** t) << 128 + x <= (n ** t * Q) << gq


def pinned(R, nv, n, k, gf, own):
    """(a0, d, D, N, th0) with the least a0 + (R - 1) d; own = roots of a fold's sumcheck round."""
    best = None
    for N in sorted({int(2 ** (x / 8)) for x in range(8, 160)}):
        lo, hi = isqrt(n * (k - 1)), n + 1
        while hi - lo > 1:
            a = (lo + hi) // 2
            lo, hi = (lo, a) if n * a + N * n * (k - 1) < (N + 1) * a * a else (a, hi)
        for D in sorted({int(2 ** (x / 8)) for x in range(0, 8 * gf)}):
            th = max(1, root(N ** 3 * (R - 1 + nv) ** (R + 3), D ** 3, R))
            room = 2 ** gf - (D + own + th + R - 1)
            if room > 0 and (R == 1 or N ** 3 * (R - 1 + nv) ** (R + 3) <= D ** 3 * Q):
                d = -(-n // room) - 1
                a0 = max(hi, k + (R + 1) * d)
                if best is None or a0 + (R - 1) * d < best[0]:
                    best = (a0 + (R - 1) * d, a0, d, D, N, th)
    return best or (n + 1, 0, 0, 0, 0, 0)


def unique(R, n, k, gf):
    """(a0, d, G, e, u, th, s) for a level within the unique-decoding radius."""
    d = -(-n // (2 ** gf - 2)) - 1
    G = n // (d + 1) + 2

    def fit(a):
        gap = 2 * a - n - k + 1
        e, th = a - k, (n - a) // 3
        s = max(2, (a - k + 1) // gap + 1)
        u = max(0, (2 * n - 2 * a - (e + 1)) // gap + 1) if 2 * n - 2 * a >= e + 1 else 0
        return (a, d, G, e, u, th, s) if s <= G + 2 and n * u < (G + 2 - s) * (th + 1) else None

    lo, hi = (n + k) // 2, n - 1
    step = max(1, (hi - lo) >> 12)
    a = next((a for a in range(max(lo, k + (R + 1) * d), hi, step) if fit(a)), None)
    if a is None:
        return (n + 1,) + (0,) * 7
    while a > max(lo, k + (R + 1) * d) and fit(a - 1):
        a -= 1
    return (a + (R - 1) * d,) + fit(a)


def certify(name, x, ln, mf, levels, first_folds):
    """levels: (fb, cosets, lk, t, gq, gf, pins) from the bottom up; returns one tuple for each level."""
    folds = [first_folds] + [q[0] for q in levels[1:]]
    out = []
    for j, (fb, nco, lk, t, gq, gf, pins) in enumerate(levels):
        n, k, nv = nco << lk, mf << sum(folds[j + 1:]), ln + 9 - sum(folds[1:j + 1])
        if pins == 0:
            c = unique(folds[j], n, k, gf)
        else:
            c = pinned(folds[j], nv, n, k, gf, 4 if j == 0 and first_folds == 8 else 2)
        ok = c[0] <= n and queries_ok(x, n, t, gq, c[0])
        print(name, j, f"R={folds[j]} nv={nv} n={n} k={k} t={t} gq={gq} gf={gf}", c[1:], "ok" if ok else "TOO FEW QUERIES")
        out.append(c[1:])
    return out


def records(u, at, count):
    return [u[at + 8 * j:at + 8 * j + 7] for j in range(count)]


def block(certs):
    w = [x for c in certs[:6] for x in c]
    return w + [0] * (30 - len(w))


def unmasked_seal(i, s):
    g, folds = s[3].bit_length() - 4, [s[12 + 8 * j] for j in range(s[5])]
    ln = max(8, ((s[7] << g) - 1).bit_length() - 1)
    levels = [(folds[j], s[13 + 8 * j], ln + 5 - sum(folds[1:j + 1])) + s[14 + 8 * j:18 + 8 * j] for j in range(s[5])]
    return block(certify(f"seal{i}", s[2], ln, -(-(s[7] << g + 8) >> sum(folds[1:])), levels, 7))


def main(folder):
    def words(name):
        p = os.path.join(folder, name)
        b = open(p, "rb").read() if os.path.exists(p) else b""
        return struct.unpack(f"<{len(b) // 4}I", b)

    out, seal = [], words("seal.fmt")
    for i in range(len(seal) // 60):
        out += unmasked_seal(i, seal[60 * i:60 * i + 60]) if seal[60 * i + 4] == 0 else [0] * 30
    top, u = words("top.fmt"), words("batch.fmt")
    for i in range(len(top) // 112):
        t = top[112 * i:112 * i + 112]
        out += block(certify(f"top{i}", t[4], t[7], t[9], records(t, 12, t[8]), 8))
    if u:
        c = certify("batch", u[2], u[21], u[23], records(u, 26, u[22]), 7)
        out += list(c[0]) + block([(0,) * 5] + c[1:]) if len(c[0]) == 7 else [0] * 7 + block(c)
    open(os.path.join(folder, "levels.bin"), "wb").write(struct.pack(f"<{len(out)}Q", *out))


if __name__ == "__main__":
    main(sys.argv[1])
