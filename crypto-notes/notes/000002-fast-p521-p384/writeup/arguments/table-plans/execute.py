#!/usr/bin/env python3
# execute.py [FILE]: runs every plan that anneal.cpp printed (default out/tables.txt) on a point of P-384, checks the table
# against the affine group law, and prints the multiplications that the run took beside the annealer's count.
# A value is lifted over several rounds either in one step or through powers already made; all choices are tried.
# A point at scale Z is (X, N) = (x Z^2, 2y Z^3). Round r multiplies the scale by t[r]. Scale 0 is 2y, after the first doubling.
import itertools, re, sys
p = 2**384 - 2**128 - 2**96 + 2**32 - 1
a = p - 3
G = (0xaa87ca22be8b05378eb1c71ef320ad746e1d3b628ba79b9859f741e082542a385502f25dbf55296c3a545e3872760ab7,
     0x3617de4a96262c6f5d9e98bf9292dc29f8f41dbd289a147ce9da3113b5f0b8c00a60b1ce1d7e819d7a431d7c90ea0e5f)

def add(P, Q):
    l = (3 * P[0]**2 + a) * pow(2 * P[1], -1, p) if P == Q else (Q[1] - P[1]) * pow(Q[0] - P[0], -1, p)
    x = (l * l - P[0] - Q[0]) % p
    return x, (l * (P[0] - x) - P[1]) % p

def run(rounds, top, stepwise, asked):
    count = 0
    def m(u, v):
        nonlocal count; count += 1; return u * v % p
    x, n = G[0], 2 * G[1]
    L = 3 * m(x, x) + a; g = m(n, n); b = m(g, x); D = m(L, L) - 3 * b; c = m(L, D); gg = m(g, g)
    X, N = {1: (b, 0), 2: (D + b, 0)}, {1: (gg, 0), 2: (-2 * c - gg, 0)}       # value and round of its scale
    line = {2: ('tangent', 0, L, D, c)}                                        # the line that made each point
    t, sq, cube = {(-1, 0): n}, {}, {}                                         # factors between scales, their squares and cubes
    def factor(i, j):                                                          # the product of t over rounds i + 1 .. j
        if (i, j) not in t:
            k = max([k for k in range(i + 1, j) if (i, k) in t and (k, j) in t] or [k for k in range(i + 1, j) if (i, k) in t])
            t[i, j] = m(factor(i, k), factor(k, j))
        return t[i, j]
    def square(i, j):
        if (i, j) not in sq: sq[i, j] = m(factor(i, j), factor(i, j))
        return sq[i, j]
    def cubed(i, j):
        if (i, j) not in cube: cube[i, j] = m(factor(i, j), square(i, j))
        return cube[i, j]
    def lift(v, r):
        for now, first, power, known in (X, born_x, square, sq), (N, born_n, cubed, cube):
            val, i = now[v]
            if r - i > 1: asked.add((i, r))
            if (i, r) in stepwise:                                             # fewest steps, from the newest or the first value
                def path(i): return [] if i == r else min(([j] + path(j) for j in range(i + 1, r + 1) if j == i + 1 or (i, j) in known), key=len)
                cost = lambda i: len(path(i)) + ((i, path(i)[0]) not in known)
                val, i = min(now[v], first[v], key=lambda q: cost(q[1]))
                for j in path(i): val, i = m(val, power(i, j)), j
            elif i < r: val = m(val, power(i, r))
            now[v] = (val, r)
        return X[v][0], N[v][0]
    def slope(v, r, g=None):                                                   # 3 X^2 + a Z^4 from the line that made the point
        kind, at, s, e, f = line[v]; Nv = born_n[v][0]
        if kind == 'tangent' and g is not None and f is not None and at == r: return m(e - Nv, e + Nv + s) - f + g
        Lv = m(e, e if kind == 'tangent' else f) - m(s, Nv)
        return Lv if at == r else m(Lv, m(square(at, r), square(at, r)))
    born_x, born_n = dict(X), dict(N)
    for r, (made, keep_n) in enumerate(rounds, 1):
        pairs = sorted({(max(u, v), min(u, v)) for _, op, u, v in made if op != '*'}); doubled = [v for _, op, _, v in made if op == '*']
        old = {v: lift(v, r - 1) for v in {v for q in pairs for v in q} | set(doubled)}
        if not pairs and len(doubled) == 1:
            v = doubled[0]; Xv, Nv = old[v]; g = m(Nv, Nv); L = slope(v, r - 1, g); b = m(g, Xv); D = m(L, L) - 3 * b; c = m(L, D); gg = m(g, g)
            t[r - 1, r], sq[r - 1, r] = Nv, g; X[v], N[v] = (b, r), (gg, r); w = 2 * v
            X[w] = born_x[w] = (D + b, r); N[w] = born_n[w] = (-2 * c - gg, r); line[w] = ('tangent', r, L, D, c)
            continue
        den = [2 * (old[u][0] - old[v][0]) for u, v in pairs] + [old[v][1] for v in doubled]; k = len(den)
        pre, suf = [1, den[0]], [1, den[-1]]                                   # cofactors: 3k - 5 multiplications with the product
        for d in den[1:]: pre.append(m(pre[-1], d))
        for d in den[-2:0:-1]: suf.append(m(suf[-1], d))
        cof = [1] if k == 1 else [suf[k - 1]] + [m(pre[i], suf[k - 1 - i]) for i in range(1, k - 1)] + [pre[k - 1]]
        t[r - 1, r] = pre[k]; W = square(r - 1, r); tang = {v: slope(v, r - 1) for v in doubled}
        for v in old: X[v] = (m(old[v][0], W), r)
        if k == 1: cube[r - 1, r] = 2 * (X[pairs[0][0]][0] - X[pairs[0][1]][0])
        for v in keep_n: N[v] = (m(old[v][1], cubed(r - 1, r)), r)
        for w, op, u, v in made:
            if op == '*': s = m(tang[v], cof[len(pairs) + doubled.index(v)]); u, sg = v, 1
            else:
                sg = 1 if op == '+' else -1; big, small = max(u, v), min(u, v); su = 1 if u == big else -1
                s = su * (old[u][1] - sg * old[v][1]); s = s if k == 1 else m(s, cof[pairs.index((big, small))])
            Xw = m(s, s) - X[u][0] - X[v][0]
            Nw = 2 * m(s, X[u][0] - Xw) - N[u][0] if u in keep_n else 2 * m(s, X[v][0] - Xw) - sg * N[v][0]
            X[w] = born_x[w] = (Xw, r); N[w] = born_n[w] = (Nw, r)
            line[w] = ('tangent', r, s, Xw - X[u][0], None) if op == '*' else ('chord', r, s, Xw - X[u][0], Xw - X[v][0])
    R = len(rounds)
    for v in range(1, top + 1, 2): lift(v, R)
    i, Z = -1, None                                                            # the scale, from the longest factors at hand
    while i < R:
        j = max(j for (q, j) in t if q == i); Z = t[i, j] if Z is None else m(Z, t[i, j]); i = j
    P, P2 = G, add(G, G)
    for v in range(1, top + 1, 2):
        assert (X[v][0] - P[0] * Z**2) % p == 0 and (N[v][0] - 2 * P[1] * Z**3) % p == 0, v
        P = add(P, P2)
    return count

text = open(sys.argv[1] if len(sys.argv) > 1 else 'out/tables.txt').read()
for block in text.split('$ ')[1:]:
    head = block.split('\n')[0]; model = re.search(r'S=(\d+) rounds', block).group(1); rounds = []
    for made, keep in re.findall(r'round \d+: (.*?)\| N kept (.*?)\|', block):
        rounds.append(([(int(w), op, int(u), int(v)) for w, u, op, v in re.findall(r'(\d+)=(\d+)([-+*])(\d+)', made)], set(map(int, keep.split()))))
    top, asked = int(head.split()[3]), set(); run(rounds, top, (), asked)
    best = min(run(rounds, top, c, set()) for k in range(len(asked) + 1) for c in itertools.combinations(sorted(asked), k))
    print(head, '| annealer', model, '| executed and correct', best)
