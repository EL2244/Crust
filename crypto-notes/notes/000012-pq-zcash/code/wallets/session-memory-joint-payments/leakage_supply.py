# span of everything an insider sees against the ideal span (symbolic, mod p), complete party graph; supply and tiling
# on a ring, exhaustive
import random, itertools as it
from model import edges

P = 2**31 - 1


def reduce(rows, key):
    B = {}
    for r in rows:
        r = {a: b % P for a, b in r.items() if b % P}
        while r:
            c = min(r, key=key)
            if c not in B:
                iv = pow(r[c], -1, P)
                B[c] = {a: b * iv % P for a, b in r.items()}
                break
            f = r[c]
            for a, b in B[c].items():
                x = (r.get(a, 0) - f * b) % P
                if x:
                    r[a] = x
                else:
                    r.pop(a, None)
    return B


key = lambda c: (c[0] == 'v', repr(c))


# Each honest party has two plans. adv: 'hello' gives each plan its own KEM key, as the protocol does; 'reuse' keeps one
# key per party.
# gate: 1 if a party answers only the sighashes that it approved. bind is what the masks read: 'ctx' (the protocol),
# 'pair' (sid and the pair's two ciphertexts), 'sid', 'sh', 'shared' (sid, with pair keys that cannot be forged),
# 'oneway' (ctx, one direction's key).
# Returns whether the insider's span exceeds the ideal span, and whether the ideal span is nonzero.
def trial(rn, adv, gate, bind):
    k = rn.randint(3, 5)
    hon = sorted(rn.sample(range(k), rn.randint(2, k - 1)))
    R = []
    Id = []
    sels = list(it.product((0, 1), repeat=len(hon)))
    SH = [(s, c) for s in sels for c in (0, 1)]
    pr = rn.choice((0.3, 0.6, 0.9))
    P = {(sh, p) for sh in SH for p in hon if rn.random() < pr}
    for sh in SH:
        if all((sh, p) in P for p in hon):
            Id.append({('v', p, d): 1 for p, d in zip(hon, sh[0])})
    gen = lambda sel, p, q: ('g', p, q, sel if adv == 'hello' else 0 if bind == 'shared' else sel[hon.index(p)])
    ek = lambda sel, q: (q, sel[hon.index(q)] if adv == 'hello' else 0)
    tgt = lambda c: ek(c[3], c[2]) if adv == 'hello' else (c[2], 0)
    for sh in SH:
        sel = sh[0]
        for rep in range(4):
            ct = {}
            for p in hon:
                bad = rep and rn.random() < 0.5
                for q in hon:
                    if p != q:
                        a, b = rn.sample(hon, 2)
                        ct[p, q] = (
                            rn.choice(['a', 'a', gen(sel, q, p), gen(rn.choice(sels), a, b)])
                            if bad and bind != 'shared'
                            else gen(sel, p, q)
                        )
            ctx = (sh, tuple(sorted(ct.items())))
            for p in hon:
                if (gate and (sh, p) not in P) or any(ct[p, q] != gen(sel, p, q) for q in hon if q != p):
                    continue
                r = {('v', p, sel[hon.index(p)]): 1}
                for q in hon:
                    if q == p:
                        continue
                    sid = sel if adv == 'hello' else 0
                    a, b = min(p, q), max(p, q)
                    pt = {
                        'ctx': ctx,
                        'oneway': ctx,
                        'pair': (sid, ct[a, b], ct[b, a]),
                        'sid': sid,
                        'shared': sid,
                        'sh': sh,
                    }[bind]
                    c = ct[q, p]
                    ki = None if c == 'a' else c if tgt(c) == ek(sel, p) else ('rej', ek(sel, p), c)
                    h = [(ct[p, q], pt, (p, q)), (ki, pt, (q, p))]
                    if bind == 'oneway':
                        h = [h[p > q]]
                    for x in h:
                        if x[0] is not None:
                            r['m', x] = r.get(('m', x), 0) - (1 if p < q else -1)
                R.append(r)
    L = [r for c, r in reduce(R, key).items() if c[0] == 'v']
    b = len(reduce(Id, key))
    return len(reduce(L + Id, key)) > b, b > 0


for p, seed in ((2**31 - 1, 1), (2, 2)):
    P = p
    for adv, gate, bind, N in (
        ('hello', 1, 'ctx', 500), ('hello', 0, 'ctx', 100), ('hello', 1, 'pair', 200), ('hello', 1, 'shared', 200),
        ('hello', 1, 'sid', 100), ('hello', 1, 'sh', 100), ('hello', 1, 'oneway', 100), ('reuse', 1, 'ctx', 200),
        ('reuse', 1, 'pair', 200), ('reuse', 1, 'shared', 200), ('reuse', 0, 'ctx', 100),
    ):
        rn = random.Random(seed)
        r = [trial(rn, adv, gate, bind) for _ in range(N)]
        print(
            'field',
            p,
            adv,
            'gate',
            gate,
            bind,
            'excess leak',
            sum(x[0] for x in r),
            '/',
            N,
            'ideal nonempty',
            sum(x[1] for x in r),
            flush=True,
        )
for m, g, Mo in ((3, 1, 16), (4, 1, 16), (5, 1, 16), (4, 2, 12), (3, 1, 4), (4, 2, 4)):
    E = edges(m, g)
    n = bad = 0
    for pub in (-1, 0, 1):
        for f in it.product(range(Mo), repeat=len(E)):
            n += 1
            s = [pub] + [0] * (m - 1)
            for (d, i), x in zip(E, f):
                s[i] += x
                s[(i + d) % m] -= x
            o = [[v for v in range(-2, 3) if (v - t) % Mo == 0] for t in s]
            if all(o):
                bad += any(sum(c) != pub for c in it.product(*o))
    print(
        'supply m,g,modulus',
        m,
        g,
        Mo,
        '(bound needs modulus >',
        2 * m + 1,
        ') openings',
        n,
        'inflating',
        bad,
        flush=True,
    )


# approval rules on a cycle; V signs nothing, t-1 keys leaked; does a V action get through?
def tile(N, t, n, wrap):
    sc = [(l, h) for l in range(N) for h in range(l, N + 1)]
    CL = (0, 0, 0, 0, 0)
    st0 = [CL] + (
        [(1, s, p, nd, la) for s in sc for p in 'VA' for nd in range(t + 1) for la in range(n + 1)]
        if 'in' not in wrap
        else []
    )
    bad = c = 0
    for leak in it.combinations(range(n), t - 1):
        for s0 in st0:
            S = {(s0, 0)}
            for a in range(N):
                T = set()
                for (op, s, p, nd, la), v in S:
                    for s2 in ([s] if op else [x for x in sc if x[0] == a]):
                        if a > s2[1]:
                            continue
                        for pa in 'VA':
                            for sw in (0, 1):
                                if (not op and not sw) or (sw and nd) or (not sw and pa != p):
                                    continue
                                d, l = ((t if pa == 'V' else 1), 0) if sw else (nd, la)
                                for ix in (None,) + (leak if pa == 'V' else (0,)):
                                    if ix is not None and not (d > 0 and ix + 1 > l):
                                        continue
                                    d2, l2 = (d, l) if ix is None else (d - 1, ix + 1)
                                    c += 1
                                    if a == s2[1]:
                                        if d2 == 0:
                                            T.add((CL, v or pa == 'V'))
                                    else:
                                        T.add(((1, s2, pa, d2, l2), v or pa == 'V'))
                S = T
            bad += any(v and s == s0 and ('out' not in wrap or s == CL) for s, v in S)
    return bad, c


for w in (('in', 'out'), ('in',), ('out',), ()):
    r = [tile(N, t, n, w) for N in (6, 8) for n in (1, 2, 3, 4) for t in range(1, n + 1)]
    print('wrap closed at', w, 'thefts', sum(x[0] for x in r), 'transitions', sum(x[1] for x in r), flush=True)
