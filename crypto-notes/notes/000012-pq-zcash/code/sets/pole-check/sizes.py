# sketch, hint and holder sizes, rates, state lower bound; counting only
from math import log2, comb, lgamma, log, exp, ceil, floor

L = 4096


def lc(n, k):
    return (lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)) / log(2)


def ptail(mu, x):  # Chernoff, log2
    return (-mu + x - x * log(x / mu)) / log(2)


h2 = lambda x: -x * log2(x) - (1 - x) * log2(1 - x)


def setting(name, n, nmax, lh, l0, l1, bu, bt, sig, ks, hold):
    h, v0, v1 = 2**lh, 2**l0, 2**l1
    hp = h + 256
    N = n * L
    T = 2 ** (bu + bt)
    e0 = N / h / v0
    N1 = N * e0 / 2
    e1 = N1 / h / v1
    col = N / v0
    print(
        '==',
        name,
        'N %.3g wrap ok %s col %.1f col1 %.2f eps0 2^%.1f eps1 2^%.1f'
        % (N, 2 * nmax * (2 * T - 1) < 2**61 - 1, col, N1 / v1, log2(e0), log2(e1)),
    )
    # exceptions for the honest miner, with two epochs probed and one group; at fill x an empty cell looks busy with
    # probability f(x) that can move a value to level 1; if both probes would look busy a receipt removes the term, so a
    # gap path needs two occupied cells
    f = lambda x: (1 - exp(-n * (e0 + e1 + x * e0 + x * x * e1) / h)) / 2**bt
    s1 = ov = 0
    for i in range(L):
        x = (i + 0.5) / L
        s1 += n * (x * e0 + f(x))
        d1 = s1 / h / v1
        ov += n * x * e0 * d1
    print(
        ' level1 share %.4f overflow/epoch %.0f; last block: gap paths %.2f receipts for empty cells that look busy %.2f'
        % (s1 / N, ov, 2 * n * e0 * d1, 2 * n * ((e0 + f(1)) * (d1 + f(1)) - e0 * d1))
    )
    print(
        ' field bits',
        2 * lh + l0 + l1 + bu,
        'hint B %.0f, per value %.2f' % (hp * 61 / 8, hp * 61 / 8 / n),
        'tree depth',
        ceil(log2(nmax)),
        'overflow depth',
        ceil(log2(L * nmax + 1)),
    )
    for d in (2, 3, 5):
        print(
            ' d',
            d,
            'err 2^%.1f' % (log2(2 * hp - 1) - 61 * d),
            'per epoch MB %.1f' % ((v0 + v1) * 8 * d / 1e6),
            'W MB %.2f' % (hp * 8 * d / 1e6),
            [(k, round(k * (v0 + v1) * 8 * d / 1e6)) for k in ks],
        )
    bits = bu + log2(h / col) + 2.0
    rec = lh + l0 + bu - log2(n) + 2
    print(
        ' closed columns: bits %.1f GB/epoch %.2f; record B %.1f GB/epoch %.2f; raw GB/epoch %.1f'
        % (bits, N * bits / 8e9, rec / 8, N * rec / 8e9, N * sig / 1e9)
    )
    for k in hold:
        mu = n * (e0 + e1) * k / h
        print(
            '  k',
            k,
            'closed columns GB %.1f rec GB %.1f raw GB %.1f pairs per value %.0f hits/row %.3f D B/value %.3f match/value 2^%.1f per block %.2g list KB/value %.2f'
            % (
                k * N * bits / 8e9,
                k * N * rec / 8e9,
                k * N * sig / 1e9,
                k * col,
                mu,
                (e0 + e1) * k * 7.5,
                log2(k * e0) - bu,
                n * k * e0 * 2.0**-bu,
                k * col * bits / 8e3,
            ),
        )
    # bound, list mode, one epoch; one more state bit per column marks those over the cap
    eps = (e0 + e1) * 2.0**-bu
    l = int(col)
    while ptail(col, l) > log2(eps) - 3:
        l += 1
    m1 = N1 / v1
    l1 = int(m1) + 1
    while ptail(m1, l1) > log2(eps) - 3:
        l1 += 1
    eps *= 1.25
    H = lc(h, l) + bu * l + lc(h, l1) + bu * l1 + 2 * lh
    for d in (2, 3):
        lam = 61 * d - log2(2 * l)
        M = 61 * d * (v0 + v1) + sig * 8 * 4096
        best = min(
            ((M + v0 + v1) * ceil((H + 1 + s) / lam) / (N * ((1 - 2**-s) * log2(1 / eps) - h2(2**-s))), s)
            for s in range(1, 40)
        )
        lam2 = 61 * d - log2(2 * hp)
        H2 = 61 * hp
        print(
            '  bound d',
            d,
            'lmax',
            l,
            l1,
            'H %.0f lam %.1f log1/eps %.1f ratio %.2f s %d; group ratio %.0f'
            % (H, lam, log2(1 / eps), best[0], best[1], M * ceil((H2 + 21) / lam2) / (N * log2(1 / eps))),
        )
    print('  exact total bits/value >= %.0f of %d' % (sig * 8 - log2(N), sig * 8))


setting('window low', 67500, 67500, 14, 21, 19, 24, 11, 32, (2, 3), (2,))
setting('window high', 33750000, 33750000, 20, 27, 24, 22, 11, 32, (2, 3), (2,))
setting('era low', 15000, 30000, 12, 20, 18, 24, 11, 24, (2, 3, 4, 6, 7, 8, 252), (1.75, 2, 3, 5.4, 7))
setting('era high', 7500000, 15000000, 20, 25, 22, 24, 11, 24, (2, 3, 4, 6, 7, 8, 252), (1.75, 2, 3, 5.4, 7))
# sketches kept when the frontier waits for certificates, without and with the reorganisation margin
# assumed, in epochs: margin fin, least wait lagU for admission, delay Ds, anchor life G; builders do C epochs of
# entries an epoch, at 2.5 compressions a transaction each
Q = 126
fin = 128 / L
lagU = 1024 / L
Ds = 0.5
G = 512 / L


def blk(a, w, k, N):
    if w == 0 or k == 0:
        return
    l = comb(w - 1 + k, k)
    N[a + l] = a
    blk(a, w - 1, k, N)
    blk(a + l, w, k - 1, N)


N = {}
for j in range(6):
    blk(j * Q, 4, 5, N)
    N[(j + 1) * Q] = j * Q
from bisect import bisect_right

for C in (5.5, 10, 16, 34, 76, 370, 600):
    t = 0
    done = []
    for b in range(1, 5 * Q + 1):
        s = b - N[b] + (1 if b - N[b] > 1 else 0)
        t = max(t, b + fin) + s / C
        done.append(max(t, b + lagU))
    F = lambda y: bisect_right(done, y)
    o = []
    for kap in (lambda x: F(x - G - Ds), lambda x: F(floor(x) - 1 - Ds)):
        for mg in (0, fin):
            xs = [i / 64 for i in range(2 * Q * 64, (5 * Q - 30) * 64)]
            ks = [floor(x) - kap(x - mg) + 1 for x in xs]
            o.append((max(ks), round(sum(ks) / len(ks), 2), round(max(x - kap(x - mg) for x in xs), 2)))
    print(
        'peak c/tx',
        round(2.5 * C),
        'life 512 blocks: no margin, margin; life 1-2 epochs: no margin, margin (max sketches, mean, holder epochs)',
        o,
        'back epochs',
        round(done[3 * Q - 1] + Ds - 3 * Q, 2),
    )
