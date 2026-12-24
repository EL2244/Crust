# evidence sizes, dated columns, grinding trials; counting only, uniform values
from math import log2, exp, log, lgamma, ceil, sqrt

# blocks per epoch; assumed transactions: 9 values in 960 bytes (window), 2 values in 343 bytes (era)
L = 4096
pm = lambda l, j: exp(-l + j * log(l) - lgamma(j + 1))
ex = lambda l, g: sum((j - g) * pm(l, j) for j in range(g + 1, g + 400))


def setting(nm, n, nmax, lh, l0, l1, bu, bg, sig, blk, K, stall=0):
    h, v0, v1 = 2**lh, 2**l0, 2**l1
    hp = h + 256
    N = n * L
    col = N / v0
    e0 = N / h / v0
    e1 = N * e0 / 2 / h / v1
    dR = ceil(log2(nmax))
    dO = ceil(log2(L * nmax + 1))
    rb = ceil((1 + lh + l0 + bu) / 8)
    rec = 16 * rb + 32 * (dR - 4) + 6
    item = sig + 14 + 32 * dR
    gap = 2 * sig + 32 * dO + 5
    vec = hp * 61 / 8
    gw = hp * (62 + bg + bu) / 8
    print(
        '==',
        nm,
        'record opening',
        rec,
        'item',
        item,
        'gap path',
        gap,
        'vector',
        vec,
        'group weight %.0f share %.4f' % (gw, gw / blk),
    )
    print(
        ' fraud max B',
        3 * item + 2 * rec,
        'repeat (type 2)',
        item + rec,
        'type 5',
        2 * item,
        'evidence per value worst',
        4 * item + 4 * gap - 2 * sig,
        'values admitted',
        int((blk - gw) / (4 * item + 4 * gap - 2 * sig + 3 * blk / n)),
    )
    cl = bu + log2(h / col) + 2
    op = lh + bu
    dcl = cl + 12
    dop = op + log2(L / col) + 2
    top = (64 + rb) / 256
    for k in K:
        print(
            ' epochs',
            k,
            'undated GB %.2f dated GB %.2f with tops %.2f raw %.1f ratio %.1f; bits closed %.1f open %d dated %.1f %.1f'
            % (
                N * (cl * (k - 1) + op) / 8e9,
                N * (dcl * (k - 1) + dop) / 8e9,
                N * ((dcl * (k - 1) + dop) / 8 + k * top) / 1e9,
                k * N * sig / 1e9,
                k * sig / ((dcl * (k - 1) + dop) / 8 + k * top),
                cl,
                op,
                dcl,
                dop,
            ),
            'read GB/block %.1f' % (v0 * (1 - exp(-n / v0)) * col * (cl * (k - 1) + op) / 8e9),
        )
        tot = 0
        for i in range(65):
            x = i / 64
            l = n * ((k - 1) * (e0 + e1) + x * e0 + x * x * e1) / h
            E = h * ex(l, 1)
            D = h * (1 - exp(-l)) * 7.5
            b = vec + D + E * rec
            tot += b / 65
            if i in (0, 64):
                print(
                    '   fill',
                    x,
                    'lam %.3f excess %.0f per 8000 %.2f D %.0f receipts %.0f total %.0f per tx-value %.2f'
                    % (l, E, E / n * 8000, D, E * rec, b, b / n),
                )
        print('   mean %.0f window GB %.1f year GB %.0f' % (tot, tot * 8192 / 1e9, tot * 365 * 86400 / 75 / 1e9))
    # builders stopped: every value probes two eras of full epochs
    if stall:
        l = n * stall * (e0 + e1) / h
        w, g = min((g * gw + h * ex(l, g) * rec, g) for g in range(1, 90))
        print(
            ' builders stopped, epochs %d: lam %.2f best groups %d record receipts %.0f weight MB %.2f; dated GB with tops %.0f'
            % (stall, l, g, h * ex(l, g), w / 1e6, N * stall * (dcl / 8 + top) / 1e9)
        )
    for f in (0, 0.03, 0.1, 0.5, 1):
        l = n * (2 * (e0 + e1) * (1 - f) + f) / h
        w, g = min((g * gw + h * ex(l, g) * item, g) for g in range(1, 90))
        print(
            '  ground share',
            f,
            'lam %.2f best groups %d receipts %.0f weight MB %.2f share of block %.3f'
            % (l, g, h * ex(l, g), w / 1e6, w / blk),
        )
    print(
        ' trials: occupied 2^%.1f overflow 2^%.1f equal u 2^%.1f own pair equal cell and u 2^%.1f'
        % (-log2(e0), -log2(e0 * e1), bu - log2(2 * e0), (lh + l0 + bu + 1) / 2)
    )
    s = blk / n
    print(
        ' overflow weight with receipts and flag, slots %.0f; holder MB per full block %.2f'
        % ((2 * item + 3 * gap - 2 * sig) / s + 2, n * dop / 8e6)
    )
    ov = (2 * item + 3 * gap - 2 * sig) / s + 3
    tx = 7500 if n < 1e6 else 3750000
    print(
        ' a block of overflowing values: trials 2^%.1f, share of the fees %.3f; transactions that meet an occupied cell %.3f'
        % (log2(n / ov / (e0 * e1)), 1 / ov, 1 - exp(-n / tx * 2 * (e0 + e1)))
    )
    # at a share f of the load, with the tables unchanged and two epochs probed: the cheaper of vector and lists, per
    # value
    pk, fp = max(
        (min(vec / (f * n), 2 * f * col * (bu + log2(h / (f * col)) + 2) / 8), f)
        for f in (10 ** (-i / 200) for i in range(800))
    )
    print(
        ' cheaper hint peaks at %.0f B per value, at %.3f of the load; roots R and J kB per epoch %.0f; header B %d; filter of 12 bits GB %.1f'
        % (pk, fp, 64 * L / 1e3, 4 * 32 + ceil(dO / 8), 2 * N * 12 / 8e9)
    )
    sk = 24 * (v0 + v1)
    u = 128 * n * 10
    for k in (3, 5, 6):
        print(
            ' sketches',
            k,
            'MB %.0f with undo %.0f ratio to own 2 raw epochs %.0f, with undo %.0f; break-even load %.4f'
            % (
                k * sk / 1e6,
                (k * sk + u) / 1e6,
                2 * N * sig / (k * sk),
                2 * N * sig / (k * sk + u),
                k * sk / (2 * N * sig),
            ),
        )
    c1 = N / h / v1
    print(
        ' counting: level1 density 2^%.1f slow 2^%.1f per block %.0f bytes %.0f holder bits %.1f GB/epoch %.2f log N %.1f'
        % (
            log2(1 - exp(-c1)),
            log2(e0 * (1 - exp(-c1))),
            n * e0 * (1 - exp(-c1)),
            n * e0 * (1 - exp(-c1)) * gap,
            log2(h / col) + log2(1 / c1) + 4,
            N * (log2(h / col) + log2(1 / c1) + 4) / 8e9,
            log2(N),
        )
    )


setting('window low', 67500, 67500, 14, 21, 19, 24, 11, 32, 7500 * 960, (2,))
setting('window high', 33750000, 33750000, 20, 27, 24, 22, 11, 32, 3750000 * 960, (2,))
setting('era low', 15000, 30000, 12, 20, 18, 24, 11, 24, 7500 * 343, (2, 5.4, 7), 252)
setting('era high', 7500000, 15000000, 20, 25, 22, 24, 11, 24, 3750000 * 343, (2, 5.4, 7), 252)
print('wrap, low offset under high load', 2 * 33750000 * (2**36 - 1) < 2**61 - 1)
