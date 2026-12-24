#!/usr/bin/env python3
# leaf_walk.py MOVES : the step relations at leaf level. Caches (a0, a, leaves); anchors c0..cN of the chain, side anchors, 0; free hashes; hostile random moves. win = a false un at a chain anchor.
# hs = Own, hv = Serve, dv = Derive, up = Join; sg = a fact S, un = a fact U. Each line drops the named check. Run with PYTHONHASHSEED=0 for a fixed output.
import random, sys
N, s = 4, 1
def walk(dl, moves, seed):
    rng = random.Random(seed); on = lambda c: c not in dl; ch = rng.choice
    P = lambda p, q: ('P' if on('tag.P') else 'D', p, q)
    D = lambda a, g: ('D', a, g)
    sg = lambda l, t, L: ('sg' if on('tag.sg') else 'un', l, t, L)
    un = lambda l, t, k: ('un', l, t, k)
    K = ['ka', 'ka', 'kb']; nf = lambda k, f: ('n', k, f)
    chain = lambda a: a[0] == 'c'
    C = [(0, ('c', 1), ())]; want = []; heads = ['z', ('D', 'z', 'j'), ('D', ('D', 'z', 'j'), 'j')]; wins = 0; acc = 0; last = 0
    num = lambda: rng.randrange(0, N + 1)
    def put(c):
        nonlocal wins, acc, last
        acc += 1
        if c[1] != 0 and chain(c[1]) and any(x[0] == 'un' and x[3] == 'ka' and x[1] <= s < x[2] for x in c[2]): wins += 1; return
        if len(C) < 30: C.append(c); last = len(C) - 1
        else: last = rng.randrange(30); C[last] = c
    def anc():
        a = ('c', rng.randrange(1, N + 1)) if rng.random() < .9 else ('s', num())
        o = ch(C)[1]
        ok = o == 0 or not chain(a) or (chain(o) and o[1] <= a[1])
        return (o if ok and rng.random() < .6 else a), a
    for _ in range(moves):
        m = rng.random()
        if m < .02 and want:   # scripted: prove both halves of a wanted node at one anchor, then let up merge
            w = ch(want[-6:])
            def der(x, d=0):
                _, l, e, h = x
                if d > 4 or not isinstance(h, tuple): return False
                if h[0] == 'P': return h[1][1] == l and h[2][2] == e and h[2][1] <= h[1][2] and der(h[1], d + 1) and der(h[2], d + 1)
                while isinstance(h, tuple) and h[0] == 'D' and e > 0 and not (h[2] == nf('ka', s) and e - 1 == s):
                    h = h[1]; e -= 1
                    if e == l or der((0, l, e, h), d + 1): return True
                return False
            if w[2] <= N and on('tag.P') and der(w): put((('c', 1), ('c', N), (w,)))
        elif m < .1:      # hs
            a0, a = anc(); lo = rng.randrange(0, a[1] + 1); k = ch(K + [x[3] for x in want[-2:]])
            if lo < a[1] and (not chain(a) or k != 'ka' or not lo <= s < a[1]): put((a0, a, (un(lo, a[1], k),)))
        elif m < .13:   # span
            a0, a = anc(); put((a0, a, ()))
        elif m < .4:   # hv, aimed at a wanted leaf or at random
            a0, a = anc(); e = a[1]
            if want and rng.random() < .8:
                _, l, e, out = ch(want[-6:]); a = (a[0], e)
                if e == 0 or (chain(a) and a0 != 0 and not (chain(a0) and a0[1] <= e)): a0 = a
            else:
                l, out = num(), ch(heads + K)
                for f in range(rng.randrange(0, 3)): out = D(out, ch([nf('ka', num()), 'j']))
            h, n, stop = out, 0, rng.randrange(1, N + 1)
            while isinstance(h, tuple) and h[0] == 'D' and n < stop and (not chain(a) or (e - n > 0 and not (h[2] == nf('ka', s) and e - n - 1 == s))): h = h[1]; n += 1
            if n == 0: continue
            lo = e - n if chain(a) else num()
            if not on('hv.in'): h = ch([x[3] for c in C for x in c[2] if x[0] == 'sg' and x[1:3] == (l, lo)] or heads)
            if rng.random() < .5: put((a0, a, (sg(lo if on('hv.l') else l, e, out),))); heads.append(out)
            else: put((a0, a, (P(sg(l, lo, h), sg(l, e, out)),))); want.append(sg(l, lo, h))
        elif m < .55:   # dv
            c = ch(C); st = rng.random() < .3
            if st: c = (0, 0, () if on('st.T') else c[2])
            A = B = None; out = list(c[2])[-5:]
            for i in range(rng.randrange(1, 4)):
                if B is None or rng.random() < .7:
                    A = B; md = rng.random(); k = ch(K); L = ch(heads)
                    src = c[2] if on('dv.root') else ch(C)[2]
                    pr = [x for x in src if x[0] == P(0, 0)[0] and x[2][0] == 'un' and x[2][3] in K]; us = [x for x in src if x[0] == 'un' and x[3] in K]
                    if md < .35 and pr: x = ch(pr); B = [x[2][1], x[1][1], x[1][2], x[2][3], x[1][3]]
                    elif md < .6 and us: x = ch(us); B = [x[1], rng.randrange(0, (x[2] if on('lu.x') else N) + 1), x[2], x[3], L]
                    else: t = num(); B = [t if on('fr.lo') else num(), rng.randrange(0, (t if on('fr.x') else N) + 1), t, k, L]
                B = list(B)
                for _ in range(rng.randrange(0, N - B[2] + 1) if B[2] < N else 0): B[4] = D(B[4], nf(B[3], B[2])); B[2] += 1
                if A and rng.random() < .5 and (A[3] == B[3] or not on('fo.ka')) and (A[1] <= A[2] or not on('fo.ax')):
                    want.extend([sg(A[1], A[2], A[4]), sg(B[1], B[2], B[4])])
                    B = [A[0] if B[0] <= A[2] or not on('fo.le') else B[0], A[1] if on('fo.x') else num(), B[2], B[3], P(sg(A[1], A[2], A[4]), sg(B[1], B[2], B[4]))]
                out.append(P(sg(B[1], B[2], B[4]), un(B[0], B[2], B[3]))); want.append(sg(B[1], B[2], B[4]))
            put((c[0], c[1], tuple(out)))
        else:           # up
            n = C[last] if rng.random() < .6 else ch(C); os = [o for o in C if o[1] in (n[0], n[1], 0)] if on('up.anc') else C
            if not on('up.z2'): os = C if n[1] == 0 else os
            ns = set(n[2]); pn = {v[1] for v in n[2] if v[0] == P(0, 0)[0]}; ws = set(want)
            hot = [o for o in os if any(u in pn or (u[0] == P(0, 0)[0] and u[1] in ns) or (u in ws and ns & ws) for u in o[2])]
            o = ch(hot) if hot and rng.random() < .8 else ch(os); out = []
            for u in o[2]:
                for v in n[2]:
                    if v[0] == P(0, 0)[0] and (v[1] == u or not on('ex.p')): out.append(v[2])
                    if u[0] == P(0, 0)[0] and (u[1] == v or not on('bn.p')): out.append(u[2])
                    if u[0] == v[0] == 'un' and (u[3] == v[3] or not on('ap.k')) and (v[1] <= u[2] or not on('ap.lo')): out.append(un(u[1], v[2], ch([u[3], v[3]])))
                    if u[0] == v[0] == 'sg' and not on('ap.sv') and v[1] <= u[2]: out.append(sg(u[1], v[2], v[3]))
                    if u[0] == v[0] == sg(0, 0, 0)[0] and v[1] <= u[2] and (rng.random() < .05 or sg(u[1], v[2], P(u, v)) in want): out.append(sg(u[1], v[2], P(u, v)))
                    if not on('mg.leaf') and u[0] == 'sg': out.append(P(u, ch(want))) if want and len(out) < 9 else None
            rest = list(set(o[2]) | set(n[2])); rng.shuffle(rest); rng.shuffle(out)
            put((o[0] if rng.random() < .8 else n[1], n[1], tuple(set(out[:5] + rest[:5]))))
        if len(want) > 40: del want[:20]
        if len(heads) > 30: del heads[3:15]
    return wins, acc
def job(j): return j, walk(*j)
if __name__ == '__main__':
    from multiprocessing import Pool
    if len(sys.argv) != 2: sys.exit('usage: leaf_walk.py MOVES')
    mv = int(sys.argv[1]); ds = 'tag.P tag.sg hv.in hv.l st.T dv.root lu.x fr.lo fr.x fo.ka fo.le fo.x fo.ax up.anc up.z2 ex.p bn.p ap.k ap.lo ap.sv mg.leaf'.split()
    jobs = [({d}, mv if d != 'tag.P' else 60000, 1) for d in ds] + [(set(), 3 * mv, k) for k in range(4)]
    with Pool() as p:
        for j, x in p.imap(job, jobs): print(j[0] or 'none', 'moves', j[1], 'wins', x[0], 'accepted', x[1], flush=True)
