# Wallet of our tree scheme: the invariant of Theorem 2(a), and each attack without and with the rule that stops it.
from tree_model import *

o = Tok()
base = [set(x for x in random.sample(range(16), 2) if x != o.tau[e]) for e in range(T)]
base[5] = base[6] = set()
Wt = lambda *es: ledger([base[x] | ({o.tau[x]} if x in es else set()) for x in range(T)])
real = Wt()
mx = n = 0
for e in range(T):
    nd = Wt(e)
    for j, (p, ee) in enumerate(climb(o, e, nd, real)):
        N = nd[j, e >> j << j]
        er = [bits(p - o.s @ N['P'])] + [bits(x - o.s @ (N['E'][i] - U((e >> i) & 1) * G)) for i, x in enumerate(ee)]
        n += len(er)
        mx = max(mx, *er)
print('invariant on', T, 'places:', n, 'checks, largest noise', mx, 'bits (root included)')
sib = lambda e: [(j, e >> (j + 1) << (j + 1)) for j in range(J) if e >> j & 1]
lab = lambda v, N, ep=0: tuple(((v @ Gi(RO('V', N['P'], ep)) + RO('r', N['P'], ep)[0]) >> U(60))[:32])


# srv: served nodes; true: what certificates attest; filed: own recorded places; without the rule, left siblings below
# place skip go unchecked
def hands(rule, e, skip, srv, true, filed, late=()):
    def ok(j, lo):
        N = srv[j, lo]
        if (j, lo) in late:
            a, c = srv[j - 1, lo], srv[j - 1, lo + 2 ** (j - 1)]
            X = true[j, lo]['K']['X'][:, :m0]
            return (
                ok(j - 1, lo)
                and ok(j - 1, lo + 2 ** (j - 1))
                and (not rule or (N['P'] == a['P'] @ Gi(X + c['P'] @ Gi(G - X))).all())
            )
        if not (N['P'] == true[j, lo]['P']).all():
            return False
        return not any(
            lo <= x < lo + 2 ** j and lab(climb(o, x, true, true, j)[j][0], N) == lab(o.s @ N['P'], N) for x in filed
        )

    return all(ok(j, lo) for j, lo in sib(e) if rule or lo + 2**j > skip)


def zero(f, j):
    fk = dict(P=0 * G, Bo=RO('fake', f))
    K = key(j + 1, 0, G, [G] * j, [U(f >> x & 1) * G for x in range(j)], fk['Bo'])
    return fk, bool((dec(U(0) - (o.yb(f, fk, j) @ K['Zm'] + o.Ev(f, K))[(j + 1) * m0 :]) == o.s).all())


def solve(M, v):
    M = [[int(x) for x in r] + [int(y)] for r, y in zip(M.T, v)]
    n = len(M[0]) - 1
    q = 2**64
    for c in range(n):
        p = next(i for i in range(c, len(M)) if M[i][c] & 1)
        M[c], M[p] = M[p], M[c]
        iv = pow(M[c][c], -1, q)
        M[c] = [x * iv % q for x in M[c]]
        for i in range(len(M)):
            if i != c:
                m = M[i][c]
                M[i] = [(x - m * y) % q for x, y in zip(M[i], M[c])]
    return [M[i][n] for i in range(n)]


for rule in (0, 1):
    r = {
        x: 0
        for x in (
            'lanes share randomness',
            'planted in unchecked sibling',
            'P=0 in unchecked sibling',
            'P=0 late table',
            'P=A-tauG probe',
            'honest',
        )
    }
    for i, (e, f) in enumerate([(0, 3), (1, 2), (2, 5), (6, 11), (3, 15)]):
        s0, s1 = un(k), un(k)
        co = lambda ln: nz(m0, 8, np.random.default_rng([i, ln * rule]))
        r['lanes share randomness'] += solve(
            np.concatenate([A[0, e, 0], 0 * G - A[1, e, 0]]), s0 @ A[0, e, 0] + co(0) - s1 @ A[1, e, 0] - co(1)
        ) == [int(x) for x in (*s0, *s1)]
        j = f.bit_length() - 1
        nd = Wt(e, f)
        b0 = 2**j
        r['planted in unchecked sibling'] += hands(rule, f, b0, nd, nd, [e]) and bool(
            (dec(climb(o, e, nd, nd)[j + 1][1][-1] - climb(o, f, nd, nd)[j + 1][1][-1]) == o.s).all()
        )
        fk, w = zero(f, j)
        sv = {**real, (j, 0): fk}
        r['P=0 in unchecked sibling'] += hands(rule, f, b0, sv, real, []) and w
        r['P=0 late table'] += hands(rule, f, 0, sv, real, [], [(j, 0)]) and w
        N = dict(P=A[0, e, 0] - U(o.tau[e] >> (l - 1) & 1) * G)
        r['P=A-tauG probe'] += bool(
            (not rule or (N['P'] == real[j, 0]['P']).all()) and lab(o.c[e][0], N) == lab(o.s @ N['P'], N)
        )
        r['honest'] += hands(rule, f, 0, real, real, [], [(j, 0)])
    print('with rule' if rule else 'without rule', r)
