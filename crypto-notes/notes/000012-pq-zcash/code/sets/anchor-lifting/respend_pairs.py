# toy of the epoch-validity and anchor-window rules (ideal proofs): one note, two spends; exhaustive over small
# constants. Events: Dbl, read of dropped set/anchor, mined at h >= l+Lam
import itertools

E, ga, La, G, Mod = 8, 1, 4, 2, 16  # epoch, lag, life, window grid, slip modulus
ep = lambda h: h // E
ix = lambda l: max(l - ga, 0) // E
H = 4 * E


def epoch_ok(h, e, p, off):
    return (
        ('a' in off or e <= ix(h))
        and ('b' in off or h < (e + 1) * E + ga + La - 1)
        and ('c' in off or ep(h) <= e + p)
        and e <= ep(h)
    )


def anch(h, l, mode, hc, off):  # hc: height at which the cover's window is tested
    if mode == 'T':
        return l <= h and (h - l < Mod if 'slip' in off else h < l + La)
    return any(lo <= l <= hi for lo in range(0, H, G) for hi in (hc,) if lo <= hi and hc < lo + La)


def run(off):
    dbl = drop = late = n = 0
    S = []
    for h in range(H):
        for e in range(5):
            for p in (0, 1):
                if not epoch_ok(h, e, p, off):
                    continue
                if h >= (e + 1) * E + ga + La - 1:
                    drop += 1
                ls = set()
                for l in range(H + 1):
                    for mode in 'TL':
                        for hc in (range(H) if 'join' in off and mode == 'L' else (h,)):
                            if anch(h, l, mode, hc, off):
                                ls.add(l)
                late += sum(h >= l + La for l in ls)
                S.append((h, e, p, max(ls)))
    for b in range(H):  # note made in block b, under anchors l > b
        be = ep(b)
        C = [s for s in S if s[3] > b]
        for (h1, e1, p1, _), (h2, e2, p2, _) in itertools.product(C, C):
            if h2 < h1:
                continue
            f = min(ep(h1), e1 + p1)
            fs = ep(h1)
            n += 1  # name nf_f filed in set fs
            closed = lambda x: (x + 1) * E <= h2
            caught = (f == fs and e2 <= f <= e2 + p2) or (f == fs and be <= f < e2 and closed(f))
            dbl += not caught
    return n, dbl, drop, late


for off in ((), ('a',), ('b',), ('c',), ('slip',), ('join',)):
    print(off, 'pairs, Dbl, dropped-set reads, out of life', run(off))
