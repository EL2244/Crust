# anchor-binding step, octet of two groups, H injective (terms). All witness and cover choices; bad = accepted with a
# group off V's root (pads apart) or out of life. Each control drops one test; af drops the shared port ca.
import itertools

Lam, h, G = 4, 6, 2
R = lambda l: ('rt', l)
LS = range(0, 9)
RT = [R(l) for l in range(8)] + ['false', ('pad', 7), ('pad', 8)]


def run(mode, mut=''):
    ac = lambda s, r, l: ('ac', s, r, 0 if mut == 'num' else l)
    n = bad = 0
    W = [(s, r, l) for s in (0, 1) for r in RT for l in LS]
    for w0, w1 in itertools.product(W, W):
        if mut != 'af' and ac(*w0) != ac(*w1):
            continue  # both heads call af on one d_1
        ok = False
        if mode == 'unlifted':
            for s, l in itertools.product((0, 1), range(h + 1)):
                if mut != 'life' and not h < l + Lam:
                    continue
                for r in (RT if mut == 'bind' else [R(l)]):
                    ok |= mut == 'tie' or ac(s, r, l) == ac(*w0)
        else:
            for lo in range(0, h + 1, G):
                for hi in range(lo, min(lo + Lam, 8 if mut == 'hi' else h + 1)):
                    if mut != 'life' and not h < lo + Lam:
                        continue
                    for s, l in itertools.product((0, 1), range(lo, lo + Lam)):
                        ok |= ac(s, R(l) if l <= hi else ('pad', l), l) == ac(*w0)
        if ok:
            n += 1
            bad += any(not (h < l + Lam and (r == R(l) and l <= h or r[0] == 'pad')) for s, r, l in (w0, w1))
    return n, bad


for m in ('unlifted', 'lifted'):
    for u in ('', 'af', 'num', 'life') + (('tie', 'bind') if m == 'unlifted' else ('hi',)):
        print(m, u or 'all tests', run(m, u))
# windows that a validator keeping all roots accepts, counted once for each height and anchor in life, without and with
# the life test on every live lift proof; unreadable: lo is older than a validator that prunes one block late holds
G, Lam, H = 2, 6, 24
for life in (0, 1):
    a = s = 0
    for h in range(H):
        for l in range(max(0, h - Lam + 1), h + 1):
            for lo in range(0, H, G):
                for hi in range(lo, min(lo + Lam, h + 1)):
                    if life and not h < lo + Lam:
                        continue
                    a += 1
                    s += h >= lo + Lam + 1
    print('life test', life, 'accepted by keep-all', a, 'of them unreadable at delta 1', s)
