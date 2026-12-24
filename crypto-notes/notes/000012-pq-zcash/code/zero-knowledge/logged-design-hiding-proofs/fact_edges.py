# exhaustive edge model for lanes + facts with lag, life, p = 0/1, late names, free e under the lift, orphaned pages.
# One note, first spend, one or two pages, second spend.
import itertools


def run(E, g, Lam, K, mode, mut):
    H = 6 * E
    ep = lambda h: h // E
    idx = lambda l: max(l - g, 0) // E
    tot = bad = 0

    def forms(h):  # (l,e,p)
        for l in range(max(0, h - Lam + 1), h + 1):
            if mode == 'shown anchor':
                e = idx(l)
                yield l, e, int(ep(l + Lam - 1) > e)
            else:
                for e in range(0, idx(h) + 1):
                    if h < (e + 1) * E + g + Lam - 1 and ep(h) <= e + 1:
                        yield l, e, int(ep(h) == e + 1)

    for hb in range(0, E + 1):
        b = ep(hb)
        for h1 in range(hb + 1, H):
            f1 = ep(h1)

            # intervals a bundle at (h,e) can prove by two joined lanes; the table of file f holds names filed before
            # block h
            def lanes(h, e, orph=False):
                for lo in range(0, e + 2):
                    for top in range(lo, min(lo + 2 * K, e + (1 if mut == 'future' else 0)) + 1):
                        if orph or not (lo <= f1 < min(top, e) and h1 < h):
                            yield lo, top

            pages = {}
            for hm in range(hb, H):
                s = set()
                for l, e, p in forms(hm):
                    s |= set(lanes(hm, e, mut == 'orphan'))
                pages[hm] = s
            for h2 in range(h1, H):
                for l, e, p in forms(h2):
                    if l <= hb:
                        continue
                    tot += 1
                    if any(e + i == f1 for i in range(p + 1)):
                        continue  # name already filed
                    if b >= e:
                        bad += 1
                        continue
                    src = set(lanes(h2, e))
                    for hm in range(hb, l + (1 if mut == 'same' else 0)):
                        src |= pages.get(hm, set())
                    # closure of joins (more than the circuit allows)
                    reach = b
                    ch = True
                    while ch:
                        ch = False
                        for lo, top in src:
                            if lo <= reach + (1 if mut == 'meet' else 0) and top > reach:
                                reach = top
                                ch = True
                    bad += reach >= e - (1 if mut == 'top' else 0)
    return tot, bad


for mode in ('shown anchor', 'lifted, late names'):
    for mut in (None, 'future', 'orphan', 'meet', 'top', 'same'):
        r = [0, 0]
        for E, g, Lam, K in itertools.product((3, 4, 5), (0, 1, 2), (1, 2, 3), (1, 2)):
            if g + Lam <= E:
                r = [a + b for a, b in zip(r, run(E, g, Lam, K, mode, mut))]
        print(mode, mut, 'pairs', r[0], 'respends', r[1], flush=True)
