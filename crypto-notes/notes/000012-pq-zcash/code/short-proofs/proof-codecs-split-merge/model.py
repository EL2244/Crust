#!/usr/bin/env python3
# model.py : bytes and in-circuit hash calls of the recursive design's proofs, by cause ("pool" is the mergeable proof).
import sys
from math import log2, ceil, sqrt, lgamma, log, exp

cd = lambda a, b: -(-a // b)
import os

# calls of one transcript step
st = lambda w: sum(cd(4 + min(124, w - i), 8) for i in range(0, max(w, 1), 124))


def parse(s):
    a, *p = s.split('/')
    a = list(map(int, a.split(',')))
    p = tuple(map(int, p[0].split(','))) if p else None
    return dict(
        nb=a[0],
        R=a[1],
        zk=a[3],
        ns=a[4],
        gf=a[5] >> 8,
        k=a[6],
        lv=[tuple(a[i : i + 4]) for i in range(7, len(a), 4)],
        pin=p,
    )


def cost(s, acc=1320):
    "bytes and calls by cause, with 32-byte siblings"
    S = parse(s) if isinstance(s, str) else s
    nb, R, zk, k, lv, pin, ns = (S[x] for x in ('nb', 'R', 'zk', 'k', 'lv', 'pin', 'ns'))
    J = len(lv) - 1
    m = [nb + 8 - sum(x[0] for x in lv[: l + 1]) for l in range(J + 1)]
    B = {}
    C = {}

    def add(n, w, c=None):
        B[n] = B.get(n, 0) + 8 * w
        C[n] = C.get(n, 0) + (st(w) if c is None else c)

    C['header+fold'] = 24 + (acc > 1320)
    C['x, key'] = 4
    key = zk * (R + 2 + ns) if ns else 0
    add('roots', 4, 1)
    add('salt key', key, st(4 + key) - 1)
    for w in [189] + [6] * (nb + 8 + zk) + [18] + [6] * 8 + [3] * zk + [192]:
        add('front', w)
    g = 1 if S['gf'] else 0
    for _ in range(lv[0][0]):
        add('fold rounds', 6 + g)
    if zk:
        add('fold rounds', 6)
    for l, (ka, d, t, gr) in enumerate(lv):
        col = R + 3 * zk if l == 0 else 3 << ka
        sa = ns if l == 0 else 0
        add('columns %d' % l, t * col, t * cd(col + sa + 1, 8))
        if sa:
            add('salts', t * sa, 0)
        B['paths %d' % l] = 32 * t * d
        C['paths %d' % l] = t * d + cd(t, 16) - 1
        C['coins'] = C.get('coins', 0) + max(0, cd(cd(gr + t * d, 64) - 1, 8))
        if l < J:
            add('roots', 4)
            if pin and l + 1 == J:
                add('clear rows', k + pin[0])
                C['coins'] += cd(2 * pin[0] - 4, 8)
            else:
                add('samples', 4)
            for _ in range(lv[l + 1][0]):
                add('fold rounds', 6 + g)
        elif pin:
            r, lm = pin[0] - 1, pin[2]
            k2 = k + (3 << lm) - 1
            mp = max(m[J], (max(k + r, k2) - 1).bit_length())
            for _ in range(lm):
                add('fold rounds', 6)
            add('clear rows', 3 * (k >> lm))
            add('clear rows', k2 + 1)
            for _ in range(((3 << ka) - 1).bit_length() + mp - lm):
                add('last rounds', 6)
        else:
            add('clear rows', 3 * k + 1)
            for _ in range(m[J]):
                add('last rounds', 6)
    B['acc'] = acc
    return B, C


lc = lambda n, k: (lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)) / log(2)


def qbits(S, l, src):
    "bits of one query at level l (src: 1, 2 Johnson, 3 cube root; pinned last level by its threshold)"
    ka, d, t, g = S['lv'][l]
    n = t << d
    D = (S['k'] << sum(x[0] for x in S['lv'][l + 1 :])) - 1
    if S['pin'] and l == len(S['lv']) - 1:
        p = S['pin']
        return log2(n / (max(p[1], S['k'] + (3 << p[2]) - 1 + p[0] - 1) - 1))
    return log2(n / D) / (2 if src != 3 else 3)


SH = {
    'pool 81': ('12,52,1,1,8,1,496,6,13,48,21,5,13,16,16/102,862,4', 1320, 80864, 1),
    'pool 104': ('13,52,1,1,8,1,168,6,13,55,19,4,12,35,19,3,12,26,17', 1368, 104232, 2),
    'pool 128': ('13,52,1,1,8,1,206,6,14,63,21,4,13,44,18,3,13,33,18', 1320, 127880, 3),
    'block 60': ('11,52,1,0,0,1,496,6,14,36,21,4,14,14,20/113,895,4', 1320, 59840, 1),
    'block 66': ('12,50,1,0,0,4097,167,6,17,27,22,3,16,23,18,3,15,19,22', 1368, 65584, 2),
    'block 107': ('12,50,1,0,0,1,204,6,14,55,21,3,12,49,19,3,12,36,18', 1320, 107480, 3),
}


def iid(t, H):
    "mean siblings of t uniform distinct-or-not leaves in a binary tree of n = 2^H leaves (H real: forest), one multi-path"
    n = 2**H
    s = 0
    N = n
    while N > 1.0001:
        P = max(N / 2, 1)
        o = lambda x: x * (1 - (1 - 1 / x) ** t) if x > 1 else 1
        s += N / P * o(P) - o(N)
        N = P
    return s


if __name__ == '__main__':
    for nm, (s, acc, b, src) in SH.items():
        B, C = cost(s, acc)
        S = parse(s)
        assert sum(B.values()) == b, (nm, sum(B.values()), b)
        print(nm, b, 'calls', sum(C.values()) - C['header+fold'])
        print('  B', B)
        print('  calls', C)
        P = sum(v for k, v in B.items() if k[:4] == 'path')
        print(
            '  paths %.1f%% cols %.1f%% siblings %d: a node byte = %d B'
            % (100 * P / b, 100 * sum(v for k, v in B.items() if k[:3] == 'col') / b, P // 32, P // 32)
        )
        for l, (ka, d, t, g) in enumerate(S['lv']):
            qb = (B['columns %d' % l] + B['paths %d' % l] + (B.get('salts', 0) if l == 0 else 0)) / t
            qc = (C['columns %d' % l] + C['paths %d' % l]) / t
            x = (132 - g) / t
            print(
                '  level %d n %d: query %d B %.1f calls, %.2f bits as sized (limit %.2f); ground bit %d B %.1f calls; iid multipath %.0f of %d siblings'
                % (l, t << d, qb, qc, x, qbits(S, l, src), qb / x, qc / x, iid(t, log2(t << d)), t * d)
            )
