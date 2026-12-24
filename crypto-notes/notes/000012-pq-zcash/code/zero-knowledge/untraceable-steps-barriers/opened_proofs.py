# What one fetch saves on canonical tries (Section 4), Theorem 21's count on random trees (Section 6),
# and members' codewords opened under one shared tree (Section 8).
import math, random
from math import lgamma, log2

n = 910
print('One fetch, binary trie on 910 payments: tokens fetched = largest subtrees that hold members of the batch only')
R = random.Random(2)


def need(x, d):
    if not any(new for _, new in x):
        return 1 if x else 0
    if len(x) == 1:
        return 0
    return need([y for y in x if y[0] >> d & 1], d + 1) + need([y for y in x if not y[0] >> d & 1], d + 1)


for p in (0.9, 0.99):
    tau = round(p * n)
    v = sum(need([(R.getrandbits(60), i >= tau) for i in range(n)], 0) for _ in range(400)) / 400
    print(f'  p {p}: {v:.0f} of {tau} tokens, saving {1-v/tau:.0%}')

print('One fetch, four-way trie, in bytes: 186 kB for an upload, 232 kB for a merge proof')


def trie(keys):
    out = []

    def rec(ks, d):
        if len(ks) <= 4:
            if len(ks) > 1:
                out.append((frozenset(ks), [frozenset([k]) for k in ks]))
            return
        while True:
            c = {}
            for k in ks:
                c.setdefault((k >> (62 - 2 * d)) & 3, []).append(k)
            d += 1
            if len(c) > 1:
                break
        out.append((frozenset(ks), [frozenset(x) for x in c.values()]))
        for x in c.values():
            rec(x, d)

    rec(keys, 0)
    return out


for p in (0.9, 0.99):
    tau, uploads, merges, K = round(p * n), 0, 0, 200
    for _ in range(K):
        S = [R.getrandbits(64) for _ in range(n)]
        T = set(S[:tau])
        A = {v for v, _ in trie(S[:tau])}
        for v, children in trie(S):
            if v not in A:
                uploads += sum(len(x) == 1 and x <= T for x in children)
                merges += sum(x in A for x in children)
    mb = (uploads * 186 + merges * 232) / K / 1e3
    print(f'  p {p}: {mb:.1f} MB against {tau*.186:.1f} MB for all uploads, saving {1-mb/(tau*.186):.0%}')

print('Theorem 21: sets of mass <= b that cover all views of cost <= b (greedy), against max(1, 4^(b/w)/2), w = 4')


def tree(d):
    k = 0 if d == 0 else R.choice((0, 1, 1, 2, 2, 3))
    return R.choice((0, 0, 1, 2, 3, 5, 7, 9)), [tree(d - 1) for _ in range(k)]


def views(t, w, path=()):  # views that open the root, as (cost, set of symbol bits)
    res = [(t[0], frozenset((path, i) for i in range(t[0])))]
    for j, c in enumerate(t[1]):
        options = [(w, frozenset())] + views(c, w, path + (j,))
        res = [(a + x, u | y) for a, u in res for x, y in options]
        if len(res) > 250:
            raise OverflowError
    return res


def greedy(vs, b):
    cover = []
    for u in sorted({u for c, u in vs if c <= b}, key=lambda u: (-len(u), sorted(u))):
        fits = [i for i, U in enumerate(cover) if len(U | u) <= b]
        if fits:
            i = min(fits, key=lambda i: len(cover[i] | u))
            cover[i] |= u
        else:
            cover.append(u)
    return len(cover)


trees = over = 0
while trees < 600:
    try:
        vs = views(tree(4), 4)
    except OverflowError:
        continue
    trees += 1
    over += any(greedy(vs, b) > max(1, 4 ** (b / 4) / 2) for b in range(4, 21, 2))
print(f'  {trees} random trees, {over} over the bound')

# Each member's W bytes are coded as k symbols of y bytes, at l = 2^ll positions. One tree holds all members' symbols,
# and t common positions are opened. A member costs 64 bytes, its t symbols and its share of the t paths.
# A cheater fills fewer than k positions for a false member, so the error is taken as 2 l n C(k-1,t)/C(l,t).
print('Shared tree, 910 members, 112 bits, 32-byte digests: (bytes per member, k, t, y)')
lc = lambda a, b: (lgamma(a + 1) - lgamma(b + 1) - lgamma(a - b + 1)) / math.log(2)
for W in (30400, 186000):
    for ll in (16, 20, 24, 28):
        best = None
        for k in (int(2**j * f) for j in range(4, ll) for f in (1, 1.41)):
            y = max(math.ceil((W + 64) / k), math.ceil(ll / 8))
            for t in range(2, min(k, 400)):
                if lc(k - 1, t) - lc(2**ll, t) + 1 + ll + log2(n) <= -112:
                    best = min(best or (1e18,), (round(64 + t * y + t * ll * 32 / n), k, t, y))
                    break
        print(f'  member of {W} bytes, 2^{ll} positions: {best}')
