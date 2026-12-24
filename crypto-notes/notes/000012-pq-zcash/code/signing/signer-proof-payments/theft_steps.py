# The link as explicit steps on a set of words (joins free), one row a step, so resuming is forced.
# Prints (worlds, accepted, thefts) for the intact rules and for each weakened rule; then the anchor window and the seed
# map.
import itertools as it

# x corrupt; A = copy of a (corrupt place)
ACC = {'S': (1, ('a',)), 'Q': (2, ('a', 'b', 'x')), 'C': (2, ('a', 'A', 'b')), 'Z': (0, ('b',)), 'T': (1, ('x',))}
key = lambda y: 'a' if y == 'A' else y


def close(bodies, rows, m):
    F = [b for b in bodies]
    US = [(al, y) for al in (0, 1) for y in 'abx']
    row = lambda u, f: u[1] == 'x' or (u, f) in rows
    W = set()
    ch = True
    while ch:
        ch = False
        for K, (t, L) in ACC.items():
            tp = max(t, 1)
            for x in F:
                st = [(tp, frozenset())] + [
                    (w[1], w[2]) for w in W if w[0] == 'ok' and (w[3] == K or m == 'okK') and (w[4] == x or m == 'okx')
                ]
                for n, J in st:
                    nx = [(n, J)] + [
                        (n - 1, J | {i})
                        for i, y in enumerate(L)
                        if n > 0 and (i not in J or m == 'J') and any(row((al, key(y)), x) for al in (0, 1))
                    ]
                    for n2, J2 in nx:
                        new = {('ok', n2, J2, K, x)}
                        for u in US:
                            for c in (1, 2):
                                v = (u, x, c)
                                lk = n2 == 1 and any(
                                    key(y) == u[1] and (i not in J2 or m == 'Jl') for i, y in enumerate(L)
                                )
                                done = (
                                    n2 == 0
                                    or lk
                                    or any(
                                        w[0] == 'fin'
                                        and (w[1] == K or m == 'finK')
                                        and (w[2] == v or (m == 'finu' and w[2][1:] == v[1:]))
                                        for w in W
                                    )
                                )
                                if lk and m == 'okafter':
                                    new.add(('ok', 0, J2, K, x))
                                if done:
                                    new.add(('fin', K, v))
                                    for b in F:
                                        for A in b[0]:
                                            if A[0] == K and A[1] == c:
                                                new.add(('l', A, v))
                        if not new <= W:
                            W |= new
                            ch = True
    return W, row, US


def run(m):
    n = acc = th = 0
    for K in ACC:
        for K2 in ACC:
            for c in (1, 2):
                cells = tuple(((K, K2)[j], c, j) for j in range(c))
                b = (cells, 'tx')
                b2 = (cells, 'tx2')
                o = (((K, 1, 9),), 'o')
                req = [
                    (k, bb)
                    for bb in (b, b2, o)
                    for k in 'ab'
                    if len({A[0] for A in bb[0]}) == 1 and k in ACC[bb[0][0][0]][1]
                ]
                tgt = [q for q in req if q[1] == b]
                oth = [q for q in req if q[1] != b]
                for r in range(len(tgt) + 1):
                    for ap in it.combinations(tgt, r):
                        n += 1
                        rows = {((al, k), bb) for k, bb in list(ap) + oth for al in (0, 1)}
                        W, row, US = close([b, b2, o], rows, m)
                        ok = any(row(u, b) and all(('l', A, (u, b, c)) in W for A in cells) for u in US)
                        if not ok:
                            continue
                        acc += 1
                        for A in cells:
                            t, L = ACC[A[0]]
                            if A[0] != 'T' and sum(1 for y in L if y in 'xA' or (y, b) in ap) < max(t, 1):
                                th += 1
                                break
    return n, acc, th


print('rule weakened, (worlds, accepted, thefts)')
for m in ('intact', 'okK', 'okx', 'J', 'Jl', 'finK', 'finu', 'okafter'):
    print(m, run(m))
# anchor rule: b=8*((l-10)//8), expiry=b+56, leaves while l'+6<=expiry
w = [8 * ((l - 10) // 8) + 56 - 6 - l for l in range(1000, 1008)]
print('window', min(w), max(w), 'expiry above tip', min(w) + 6, max(w) + 6)
# seed map: seed = E_r(in) xor E_w(in); pattern of equal seeds on both sides for all (r,w,in) scripts of 3 steps
import hashlib

E = lambda k, x: int.from_bytes(hashlib.blake2b(x.encode(), key=k.encode()).digest(), 'big')
bad = rel = 0
for sc in it.product(it.product('rs', 'wv', 'fg'), repeat=3):
    keep = all(a[1] == b_[1] for a in sc for b_ in sc if (a[0], a[2]) == (b_[0], b_[2]))
    for side in 'LR':
        s = [E(r, side + f) ^ E(w_, side + f) for r, w_, f in sc]
        pat = [(s[i] == s[j]) == ((sc[i][0], sc[i][2]) == (sc[j][0], sc[j][2])) for i in range(3) for j in range(i)]
        if keep and not all(pat):
            bad += 1
        if not keep and not all(pat):
            rel += 1
print('seed patterns broken when equal r and input keep w', bad, '; otherwise', rel)
