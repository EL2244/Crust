# lengths.py: memo and address lengths and call counts, by width. k blocks of H take 136k-8 bytes; G takes 80 bytes per
# call, plus 5 of encoding.
# adds: both parts of a two-action payment and their length bytes, less the 7 + 2 bytes that a payment without a memo
# spends on them
hb = lambda L: -(-(L + 8) // 136)
gb = lambda L, n=32: max(L - 1, 0) // 80 + -(-n // 64)
lb = lambda x: 1 + (x > 127) + (x > 16383) + (x > 2097151)
for nm, ct, ek in (('512', 768, 800), ('768', 1088, 1184), ('1024', 1568, 1568)):
    for w in (16, 24, 30):
        pj = 31 + ct + w + 3
        p0 = lambda n: w + 16 + 58 * (n - 1)
        print(
            nm,
            w,
            'J',
            pj,
            'p0',
            p0(2),
            'sum2',
            pj + p0(2),
            'adds',
            pj + p0(2) + lb(pj) + lb(p0(2)) - 9,
            'act',
            pj + 58,
            'str',
            8 + 64 + ek + w + 32,
            'fp',
            hb(104 + ek + w),
            'dg',
            hb(ct + 96 + w),
            ct + 96 + w,
            'lam',
            hb(pj),
            'ec',
            gb(268 + ek + 2 * w),
            'hd',
            gb(141, w + 3),
            'ad1',
            5 + 40 + w,
            gb(45 + w, 100),
            'ad3',
            55 + w,
            gb(55 + w, 100),
        )
print('lam0', [n for n in range(2, 60) if hb(46 + 58 * (n - 1)) > hb(32 + 58 * (n - 1))])
print('eta', [n for n in range(2, 60) if hb(37 + 58 * (n - 1)) > hb(23 + 58 * (n - 1))])
print('leb', [n for n in range(2, 4096) if lb(46 + 58 * (n - 1)) != lb(32 + 58 * (n - 1))])
# joint maximum of pairs under the charges, T=1: P,A,S(parts; F=S/2),X strings
best = max(
    (P * P / 2 + A * A / 2 + S / 2 * P + A * (S + 1 - 16 * P - 16 * A - 8 * S), P, A, S)
    for P in [i / 3200 for i in range(0, 201, 5)]
    for A in [i / 3200 for i in range(201)]
    for S in [i / 800 for i in range(0, 101, 5)]
    if 16 * P + 16 * A + 8 * S <= 1
)
print('joint', 1 / best[0], best[1:])
