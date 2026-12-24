# MB per day of the sketched protocol: best packing for the instance of Section 4, with the rounded test sized by 2 p_M
# <= 2^-bits.
from functools import lru_cache
from math import log2
import instance, wallet_model as wm

K = 16
mk = lru_cache(None)(lambda k: instance.mk('q27', k=k))


# fewest levels; the cube grows by the proved range, twice its slack and four noise bounds
def levels(k, form, bits, E):
    I = mk(k)
    for lev in range(2, 65):
        S = wm.step(lev)
        if 1 + I.lp(2 * I.hx + (S + 2 * (S - wm.Q / lev) + 4 * E) * I.q / wm.Q, I.M * form) <= -bits:
            return lev


def best(form, bits, rate, nK=1):
    out = None
    N = rate * wm.PER_WINDOW
    k = 64 if bits > 100 else 32
    for d0 in (2, 3, 6):
        for dg in (2, 3, 4):
            for lb in range(3, 27 // dg + 1):
                for L in range(0, 9):
                    for ub in range(12, 24):
                        P = wm.Packing(k, d0, dg, lb, L, ub)
                        E = P.noise(N * nK)
                        if E > wm.Q / 30:
                            continue
                        lev = levels(k, form, bits, round(E, -3) + 500)
                        if not lev:
                            continue
                        quick = N * nK * k * log2(lev) / 8 + P.masks(N) + nK * P.keys()
                        if out and quick > out[0] + 2e5:
                            continue
                        t = quick + wm.proof(P, N, nK, lev)[0]
                        if not out or t < out[1]:
                            out = (quick, t, P, lev, E)
    return out[2:]


levels = lru_cache(None)(levels)
if __name__ == '__main__':
    R = wm.rates()
    tot = {}
    for form in (0, 1):
        for bits in (64, 80, 128):
            for rate, nK in ((1, 1), (10, 1), (100, 1), (10, 8)):
                P, lev, E = best(form, bits, rate, nK)
                d = wm.day(P, rate, nK, K, lev)
                tot[form, bits, rate, nK] = d['total'] / 1e6
                s = wm.server(P, rate * wm.PER_WINDOW, nK, K, lev, R)
                # fmt: off
                print(
                    'form %s bits %d rate %d keys %d | k %d d0 %d dg %d lb %d L %d ub %d | noise/Q %.4f levels %d, %.1f B a clue | MB a day:'
                    % (
                        'ab'[form], bits, rate, nK, P.k, P.d0, P.dg, P.lb, P.L, P.ub, E / wm.Q, lev,
                        P.k * log2(lev) / 8,
                    ),
                    ' '.join('%s %.1f' % (a, b / 1e6) for a, b in d.items()),
                    '| server s a day %.1f (%s)'
                    % (wm.WINDOWS * sum(s.values()), ' '.join('%s %.1f' % (a, wm.WINDOWS * b) for a, b in s.items())),
                )
                # fmt: on
    rg = lambda B, r, nK: '%.0f-%.0f' % (
        min(tot[f, b, r, nK] for f in (0, 1) for b in B),
        max(tot[f, b, r, nK] for f in (0, 1) for b in B),
    )
    print(
        'MB a day at 1 / 10 / 100, 64 or 80 bits:',
        ' / '.join(rg((64, 80), r, 1) for r in (1, 10, 100)),
        '; 128 bits at 10:',
        rg((128,), 10, 1),
        '; eight keys at 10:',
        rg((64, 80), 10, 8),
    )
    print('full scan', [round(r * 0.0864 * 2272 + 1152 * 1500 / 1e6) for r in (1, 10, 100)])
    N = 864e3
    clue = 4640
    ev = 89e3
    P = best(0, 64, 10)[0]
    print(
        '1%% of entries unproved: %.1f MB; lg 2Qp over 1e7 wallet-years at 2p = 2^-64: %.1f'
        % (N / 100 * wm.ENTRY / 1e6, log2(N * 365 * 1e7) - 64)
    )
    print(
        'flood: free room up to 910 payments per 75 s block, at load 10: %.0f MB'
        % ((910 / 75 - 10) * 86400 * wm.ENTRY / 1e6)
    )
    print(
        'server at load 10: evidence %.0f GB a day, clues %.2f TB a year, shared table and its code %.0f GB a window'
        % (N * (ev + clue) / 1e9, N * 365 * clue / 1e12, 384e3 * P.table() * 4 * (1 + wm.RATE) / 1e9)
    )
    print(
        'shared work at load 10, cores: merging at 119 ms %.1f; %d hash calls a clue at 284 ms / 1,461 blocks %.2f'
        % (1.19, -(-clue // 64), 10 * -(-clue // 64) * 0.284 / 1461)
    )
    W = 10 * wm.PER_WINDOW
    X = W * P.table()
    cts = W * P.k // wm.D
    print(
        'table at load 10, core-seconds a window: encoding %.0f, hashing %.0f'
        % (wm.RATE * X * log2(X / P.rows(W)) / 2 / R['butterfly'], 4 * wm.RATE * X / R['hash'])
    )
    first = P.d0 * (wm.n // P.k)
    print(
        'left out, a window at load 10: ring products for the masks %.1f million; '
        'wallet: ring products %d, coefficients %.0f million'
        % (cts * (first + 2 * P.dg * (1 - 2.0**-P.L)) / 1e6, cts, W * P.k / 1e6)
    )
    secrets = 2 ** (P.L + 1) - 1
    print(
        'session secrets %d, most samples of one %d, lg secrets over 1e7 wallet-years %.1f'
        % (secrets, max(first, 2 * P.dg), log2(secrets * wm.WINDOWS * 365 * 1e7))
    )
    print(
        'soundness, lg: columns %.1f a tree; lookup %.1f; folds %.1f'
        % (
            wm.T * log2((1 + 1 / wm.RATE) / 2),
            log2(2 * 384e3 * 32) - wm.EXT * log2(wm.Q),
            log2(9 * wm.RATE * 384e3 * P.table() / P.rows(384000)) - wm.EXT * log2(wm.Q),
        )
    )
    # 2026/910, two sets: digest KB for 2^19 messages, detection and retrieval; keys are not counted
    for dg in ((3328, 4163), (5120, 5955)):
        print(
            '2026/910, set with a digest of %d KB, scaled to 10 a second, 2.25 syncs, MB a day: %.0f'
            % (dg[1], dg[0] * 1024 / 2**19 * 0.864 + wm.WINDOWS * (dg[1] - dg[0]) * 1.024e-3)
        )
