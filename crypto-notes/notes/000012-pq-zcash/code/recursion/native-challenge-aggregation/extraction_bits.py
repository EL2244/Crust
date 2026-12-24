# Extraction bits: largest log2 T with the bound of Theorem 1 at most 1/2, Q = T, with chained queries (Lemma 7). All
# terms kept; n_l <= Q 2^-max(b).
# Round errors, message lengths and decoding times come from round_errors.py.
from math import log2, e
from itertools import product
from round_errors import wallet, wide, big, mid, top, lengths, eps, decoder_time


def Ws(s, k, cap=None):
    w = (
        s / 2 if k == 2 else log2(k / e) + s * (1 - 1 / k) - 1 / k
    )  # strict time for success 1/2 (generic value, assumed)
    if cap:
        w = min(w, cap / 2)
    return w - 1  # strict time to expected time


def lvl(k, s):
    K = k - 1
    ls = lengths(s)
    r = len(ls)
    mu0 = s['lv'][0][3]
    return dict(
        K=K,
        M=[4 * K * 2 ** ls[0]] + [8 * (r - 1) * K * 2**l for l in ls[1:]],
        b=s['g'],
        P=[(eps(s, m), decoder_time(s, m), m) for m in (mu0, 30, 10, 3, 'u') if m == 'u' or m <= mu0],
    )


def solve(f):
    lo, hi = 0, 140
    for _ in range(60):
        m = (lo + hi) / 2
        if f(2.0**m) > 0.5:
            hi = m
        else:
            lo = m
    return lo


fl = lambda x: int(x * 10) / 10
tS = lambda l1: log2(192) + l1 + 2 * log2(l1)  # estimated: about 192 interpolations of rows of length 2^l1


def bound(T, levels, fan, sw, ss, ps, ts):
    # (error, extraction time) of Theorem 1(b); sigma = 256, eps_S = 2^-128, sigma_c = 512
    acc = 0
    x = T * 2.0**-128 + T * T * 2.0**-257 + T * T * 2.0**-513
    text = T
    for j in reversed(range(len(levels))):
        L = levels[j]
        M = L['M']
        b = L['b']
        iW = 2.0 ** -(sw / 2 - 1) + 2.0 ** -Ws(*ss[j])
        n = T * 2.0 ** -max(b)
        cb = max([(M[0] + 8) * 2.0 ** -b[0]] + [8 * m * 2.0**-y for m, y in zip(M[1:], b[1:])])
        C = n * 2.0**ts + acc
        x += 4 * L['K'] * T * ps[j][0] + (9 * T + cb * T * T + (17 + M[0] + 8 * sum(M[1:])) * C) * iW
        ej = C + M[0] * (T * T * 2.0 ** -b[0] + n * 2.0 ** ps[j][1] + C)
        acc += 2 ** fan[j] * ej
        text += ej
    return x, text


def search(levels, fan, sw, ss, ts, app=None, nx=0):
    # best decoders; nx adds the term n_x Q 2^-s of Theorem 3 for a 16-byte salt
    best = (0,)
    for ps in product(*[L['P'] for L in levels]):

        def err(T):
            x, t = bound(T, levels, fan, sw, ss, ps, ts)
            return x + ((t + T) / 2.0**app if app else 0) + nx * T * 2.0**-128

        T = solve(err)
        best = max(
            best,
            (
                round(T, 3),
                -sum(p[1] for p in ps),
                '/'.join(str(p[2]) for p in ps),
                log2(bound(2.0**T, levels, fan, sw, ss, ps, ts)[1]),
            ),
        )
    return best


def bits(levels, fan, sw, ss, ts, app=None, time=False):
    best = search(levels, fan, sw, ss, ts, app)
    return (fl(best[0]), best[2]) + ((round(best[3], 1),) if time else ())


# block proofs over 1,024 wallet proofs and over two merge proofs (seal_shape.out, nb = 21 and 15)
t1, t2 = tS(25.5), tS(19.5)
print('log t_S', round(t1, 1), round(t2, 1))
for n, sw, ss, s in (('256', 256, (256, 2), wallet), ('384', 384, (384, 2), wide), ('512', 512, (272, 16, 512), wide)):
    L = lvl(ss[1], s)
    i = (sw, 2)
    M = L['M']
    b = s['g']
    B, Mi, Tp = lvl(2, big), lvl(2, mid), lvl(2, top)
    print(
        'nodes',
        n,
        'digests',
        ss[:2],
        'stub',
        16 + 10 * ss[0] // 8 + sum((x + 13) // 8 for x in b if x),
        'log M1',
        round(log2(M[0]), 1),
        'log c',
        round(log2(max([(M[0] + 17) * 2.0 ** -b[0]] + [8 * m * 2.0**-y for m, y in zip(M[1:], b[1:])])), 1),
        'log 4K eps',
        round(log2(4 * L['K'] * L['P'][0][0]), 1),
    )
    print(
        '  depth 1 (bits, decoder, log time of the extractor)',
        bits([L], [0], sw, [ss], t1, time=True),
        'depth 2',
        bits([L, B], [0, 11], sw, [ss, i], t2),
        'depth 3',
        bits([L, Mi, Tp], [0, 6, 6], sw, [ss, i, i], t2),
    )
    print(
        '  application hash of 32, 48, 64 bytes',
        [bits([L], [0], sw, [ss], t1, a) for a in (127, 191, 255)],
        'one key among 2^30',
        bits([L], [0], sw, [ss], t1, 225),
    )
last = ([lvl(16, wide)], [0], 512, [(272, 16, 512)], t1)
print(
    'nodes 512, one 256-bit secret, 16-byte salt: (n_x, bits lost)',
    [(nx, round(search(*last)[0] - search(*last, 255, nx)[0], 3)) for nx in (0, 1, 16, 128, 1024)],
)
for s, k in [(256, 32), (272, 16)]:
    print('generic', s, k, 'log W_k', round(log2(k / e) + s * (1 - 1 / k), 2), 'work factor', round(Ws(s, k), 2))
for D in (1, 2, 3, 5):
    free = lambda Q: (D + 1) * (Q * 2.0**-128 + Q * Q / 2.0**256)
    app = lambda Q: free(Q) + Q * 2.0**-127
    dbl = lambda Q: sum(Q * 2.0 ** (j - 128) + Q * Q * 4.0**j / 2.0**256 for j in range(D + 1)) + Q * 2.0 ** (
        D + 1 - 127
    )
    print(
        'one hash per level, chained queries, bits at D',
        D,
        fl(solve(free)),
        'with 32-byte application hash',
        fl(solve(app)),
        'time doubling per level',
        fl(solve(dbl)),
        'bits lost to the two further terms at level 0',
        [
            round(solve(f) - solve(lambda Q: f(Q) + Q * Q * g / 2.0**256), 3)
            for f, g in ((free, 1), (app, 1), (dbl, 4.0**D))
        ],
    )
