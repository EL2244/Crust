# Exhaustive toy check of the half-step cover (free terms): a read passes iff the picked word has a gap round the name;
# counts re-spends and fit mismatches with the full tests and with each test switched off in turn as a control.
import itertools


def table(i, K, e, sz, off):
    if i >= e:
        return ['E'] * 2  # f >= e meets the empty file
    n = max(sz.get(i, 0), sz.get(i + K, 0)) + 1
    T = []
    for x in range(2 * n):
        f = i + K * (x & 1)
        if f < e and x >> 1 < sz[f]:
            T.append(f)
        elif f >= e and 'openE' in off:
            T.append('E')
        else:
            T.append('E' if 'padE' in off else 'pad')
    return T


def ok(K, e, b, F, sw, far, sz, off):
    L = max(e - K, 0)
    srv = [sw, sw if far else 1 - sw]
    if 'served' not in off and not far and b[sw] < L:
        return False
    if 'other' not in off and b[1 - sw] < (e if far and 'otherL' not in off else L):
        return False
    for c in (0, 1):
        kb = c if 'bmux' in off else srv[c]
        kk = c if 'kmux' in off else srv[c]
        for i in range(K):
            lap = int(i < L + ('le' in off)) if not (c and far and 'farlap' not in off) else 0
            f = i + K * lap
            if b[kb] > f:
                continue
            T = table(i, K, e, sz, off)
            good = False
            for fn in ([i, i + K] if 'num' in off else [f]):
                for key in ([kk, 9] if 'cfree' in off else [kk]):
                    for x, w in enumerate(T):
                        if 'parity' not in off and x & 1 != f // K:
                            continue
                        good |= w == 'E' or (w != 'pad' and (key, fn, w) not in F)
            if not good:
                return False
    return True


def run(off, Ks=(1, 2, 3, 4, 5)):
    n = bad = mis = pairs = alone = canon = 0
    for K in Ks:
        for e in range(0, (3 * K if 'e>2K' in off else 2 * K) + 1):
            for sz in (
                {f: 1 for f in range(e)},
                {f: 1 + (f % 3 == 0) for f in range(e)},
                {f: 1 + (f // K) for f in range(e)},
            ):
                for re in ((1, 1), (1, 0), (0, 1), (0, 0)):
                    for bb in itertools.product(range(e + 2), repeat=2):
                        if any(not re[j] and bb[j] != e for j in (0, 1)):
                            hon = False
                        else:
                            hon = True
                        W = lambda F: [(s, r) for s in (0, 1) for r in (0, 1) if ok(K, e, bb, F, s, r, sz, off)]
                        if hon:
                            w = W(set())
                            lanes = sum(-(-max(e - x, 0) // K) for x in bb)
                            fit = min(bb) >= max(e - K, 0) or max(bb) >= e
                            pairs += 1
                            mis += (bool(w) != fit) + (fit != (lanes <= 2))
                            alone += sum(re) < 2 and not w
                        for j in (0, 1):  # dummies' b is free for a cheat
                            if re[j]:
                                for f in range(bb[j], e):
                                    n += 1
                                    bad += bool(W({(j, f, f)}))
    return dict(spent=n, respent=bad, pairs=pairs, fit_wrong=mis, alone_fail=alone)


for off in (
    (), ('openE',), ('parity',), ('served',), ('other',), ('otherL',), ('farlap',), ('bmux',), ('kmux',), ('cfree',),
    ('num',), ('padE',), ('le',), ('e>2K',),
):
    print(off, run(off), flush=True)


# part 2, lanes with e > 2K: the lane table over two files, with the lap read as parity ('par') or as a number ('num'),
# as controls, against the table of the rule, which joins all files of the row and accepts only the file itself ('all')
def lane_ok(K, e, key, lo, top, F, mode):
    for i in range(K):
        f = lo + ((i - lo) % K)
        if f >= top:
            continue
        if mode == 'all':
            c = [f]
        elif mode == 'par':
            c = [g for g in (i, i + K) if g < e and (g // K) % 2 == (f // K) % 2]
        else:
            c = [g for g in (i, i + K) if g < e and g // K == f // K]
        if not any((key, f, g) not in F for g in c):
            return False
    return True


for mode in ('all', 'par', 'num'):
    n = bad = stuck = t = 0
    for K in (2, 3, 4):
        for e in range(2 * K + 1, 5 * K):
            for b in range(max(e - K, 0), e):  # one lane owed
                P = lambda F: any(lane_ok(K, e, 0, lo, e, F, mode) for lo in range(e - K, b + 1))
                t += 1
                stuck += not P(set())
                for f in range(b, e):
                    n += 1
                    bad += P({(0, f, f)})
    print('part 2, table', mode, 'respent', bad, 'of', n, 'stuck', stuck, 'of', t)
ty = lambda e: min(K for K in (64, 128, 256, 512) if 2 * K >= e)
fit = lambda e, a, b: min(a, b) >= e - ty(e) or max(a, b) >= e
print(
    'fits at both ends, not between',
    [(e, a) for e in range(1020) for a in range(e) if fit(e, a, a) and fit(e + 2, a, a) and not fit(e + 1, a, a)],
)
print(
    'subroots at full capacity',
    -(-((2**29 + 2) // 3) // 2**19),
    'places at 20',
    2 * ((-(-((2**29 + 2) // 3) // 2**19) + 1) // 2),
)
