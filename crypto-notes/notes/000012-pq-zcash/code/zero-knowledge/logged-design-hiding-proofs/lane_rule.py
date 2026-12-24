# toy of the lane rule (free terms, ideal proofs). note j has key j; F = set of (key, epoch) filed. exhaustive.
import itertools


def lanes(K, e, F, off):
    out = []
    for k in (0, 1, 9):
        for lo in range(0, 2 * K + 2):
            for top in range(lo if 'lo<=top' not in off else 0, 2 * K + 3):
                if 'top<=e' not in off and top > e:
                    continue
                if 'len' not in off and top > lo + K:
                    continue
                ok = True
                for i in range(K):
                    f = lo + ((i - lo) % K)
                    if f >= top:
                        continue
                    tab = [g for g in range(i, e, K)]  # files in row i's table
                    if 'lap' in off:
                        c = tab  # one-hot picks any segment
                    else:
                        c = [f] if f < e else []
                    good = any((k, f) not in F or g != f for g in c)  # nf_f lies only in file f
                    if 'empty' in off:
                        good = True
                    if 'f>=e' in off and f >= e:
                        good = True
                    ok &= good
                if ok:
                    out.append((k, lo, top))
    return out


def passes(K, e, b, F, off):
    L = lanes(K, e, F, off)
    need = [j for j in (0, 1) if b[j] is not None and b[j] < e]
    if not need:
        return True
    pick = (
        lambda s, j: (s[0] == j or 'key' in off)
        and (s[1] <= b[j] or 'lo<=b' in off)
        and (s[2] == e if 'top=e' not in off else True)
    )
    for A in L:
        for B in L:
            for J in (0, 1):
                if J and not ((A[0] == B[0] or 'jkey' in off) and (B[1] <= A[2] or 'gap' in off)):
                    continue
                S = [A, (B[0], A[1], B[2]) if J else B]
                if all(any(pick(s, j) for s in S) for j in need):
                    return True
    return False


def run(off, Ks=(2, 3)):
    n = bad = mis = alone = lit = 0
    for K in Ks:
        for e in range(0, 2 * K + 1):
            for b in itertools.product(list(range(e + 2)) + [None], repeat=2):
                a = [0 if x is None else max(e - x, 0) for x in b]
                fit = sum(-(-x // K) for x in a) <= 2
                p = passes(K, e, b, set(), off)
                mis += p != fit
                alone += (None in b) and not p
                # control: a guard applied to each note alone
                lit += all(-(-x // K) <= 2 for x in a) and not p
                for j in (0, 1):
                    if b[j] is None:
                        continue
                    for f in range(b[j], e):
                        n += 1
                        bad += passes(K, e, b, {(j, f)}, off)
    return dict(spent=n, respent=bad, fit_wrong=mis, alone_fail=alone, per_note_guard_fails=lit)


for off in (
    (), ('lap',), ('len',), ('key',), ('jkey',), ('gap',), ('lo<=b',), ('top=e',), ('empty',), ('top<=e',),
    ('top<=e', 'f>=e'), ('lo<=top',),
):
    print(off, run(off), flush=True)
# fit lost at a seam, true steps; n=3 serves any two notes; least n for a old, r owing, z fresh
ty = lambda e: min(K for K in (64, 128, 256, 512) if 2 * K >= e)
ln = lambda e, b: -(-max(e - b, 0) // ty(e))
lost = tot = 0
kinds = set()
for e in range(0, 1022):
    for b0 in range(0, e + 2, 7):
        for b1 in (e, e + 1, e - 1, max(e - ty(e), 0), b0):
            if ln(e, b0) + ln(e, b1) <= 2:
                tot += 1
                if ln(e + 1, b0) + ln(e + 1, b1) > 2:
                    lost += 1
                    kinds.add((ln(e, b0), ln(e, b1)))
print(
    'fit at e, not at e+1',
    lost,
    tot,
    kinds,
    'alone max lanes',
    max(ln(e, 0) for e in range(1023)),
    'a note of epoch 0 needs two lanes from e',
    min(e for e in range(1023) if ln(e, 0) == 2),
    all(ln(e, 0) == 2 for e in range(65, 1023)),
)


def least(a, r, z):
    for n in range(2, 40):
        C = (n + 1) // 2
        s = [2] * a + [1] * r + [0] * z
        if len(s) > n:
            continue
        s += [0] * (n - len(s))
        for p in set(itertools.permutations(s)):
            p = p + (0,)
            if all(p[2 * g] + p[2 * g + 1] <= 2 for g in range(C)):
                return n


w = [
    (a, r, z, least(a, r, z), max(2, a + r + z, 2 * a + r - (1 if a and r % 2 == 0 else 0)))
    for a in range(4)
    for r in range(4)
    for z in range(3)
    if 2 * a + r <= 8 and a + r + z <= 7
]
print('least n off the formula', [x for x in w if x[3] != x[4]])
print([x[:4] for x in w if x[2] == 0 and x[0] + x[1] <= 3])
# drawn order: share of uniform orders that fit
for s in ([2, 1, 0], [2, 2, 0], [2, 1, 1], [2, 1, 0, 0], [2, 1, 1, 0]):
    P = list(itertools.permutations(s))
    print(
        s,
        sum(all((p + (0,))[2 * g] + (p + (0,))[2 * g + 1] <= 2 for g in range((len(s) + 1) // 2)) for p in P) / len(P),
    )
