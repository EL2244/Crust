# Two spends of one note, small constants, head-proof windows, the epoch-validity rule. Counts respends.
E, G, L, g, w = 64, 4, 32, 4, 8
ep = lambda h: h // E
ix = lambda l: max(l - G, 0) // E
lo = lambda hi: max(0, ((hi + w - L) // g + 1) * g)


def forms(hb, hicap):  # note made in block hb: leaf at anchors > hb
    for h in range(0, 3 * E):
        W = [x for x in range(max(0, h - w + 1), h + 1 + (0 if hicap else 2 * g)) if x == h or x % g == 0]
        if not any(hb < x and h < lo(x) + L for x in W):
            continue
        for e in range(ix(h) + 1):
            for p in (0, 1):
                if h < (e + 1) * E + G + L - 1 and ep(h) <= e + p:
                    yield h, e


for lab, hicap, tied in (
    ('V sets the seam bit, hi<=h', 1, 1),
    ('block prover may take the non-seam type', 1, 0),
    ('no hi<=h (joiner)', 0, 1),
):
    n = bad = 0
    for hb in range(E - 12, 2 * E + 12, 3):
        b = ep(hb)
        F = sorted(set(forms(hb, hicap)))
        for h1, e1 in F:
            f = ep(h1) if (tied or ep(h1) == e1) else None  # epoch whose true name is filed
            for h2, e2 in F:
                if h2 < h1:
                    continue
                n += 1
                seen = f is not None and (b <= f < e2 or f == e2 or (tied and f == e2 + 1 == ep(h2)))
                bad += not seen
    print(lab, bad, 'of', n)
