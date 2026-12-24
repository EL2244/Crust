# A toy of the replicated quorum (Section S7): one gate A*B = C over a prime field, in six rounds
# (columns, R, c', the padded factor, V, the opening). It models only when members release their
# next message, and has no tags, MACs, encryption, key shares, approvals or resets.
#
# The one product, the sum of a_T * B_U over pairs of parts, is split among members who hold both parts. Member j sends
# its terms under masks (c), a dummy sum with a2 in place of a (c2), and for the challenge x = H(view, j, c, c2) the
# values e_T = x a_T + a2_T and u_U = (sum of e_T paired with U) B_U + masks. All check that the u add up to x c + c2.
#
# Each attack alters one value. A "second view" is an altered run that still reaches the end.
# The attacks are repeated with one of four rules deleted:
#   y    holders recompute their parts' values
#   pf   members check the proofs of the product
#   eu   holders recompute their parts' e and u in those proofs
#   all  a round goes on only if all honest members accept (without it, any one suffices)
import hashlib, itertools, random, json

random.seed(1)
p = 2**61 - 1


def H(*a):
    return hashlib.sha256(json.dumps(a).encode()).hexdigest()


def F(*a):
    return int(H(*a), 16) % p


N, l, k = 12, 2, 1
d = k + l - 1  # rows A,B,C,a,Pi ; M0 ; one mask


def ev(c, x):
    return sum(v * pow(x, i, p) for i, v in enumerate(c)) % p


class G:  # 2f + 1 members S, parts P (the f-subsets), and a key k[T] known to the members outside T
    def __init__(s, f, mut=()):
        s.f = f
        s.S = list(range(2 * f + 1))
        s.P = list(itertools.combinations(s.S, f))
        s.k = {T: H('k', T, random.random()) for T in s.P}
        s.mut = mut
        A = sum(F(s.k[T], 'A') for T in s.P) % p
        B = sum(F(s.k[T], 'B') for T in s.P) % p
        s.cor = (A * B - sum(F(s.k[T], 'C') for T in s.P)) % p

    def hold(s, T):
        return [i for i in s.S if i not in T]

    def own(s, j):
        return [T for T in s.P if j not in T]

    # each pair of parts goes to the first member who holds both
    def pairs(s, j):
        return [(T, U) for T in s.P for U in s.P if min(set(s.hold(T)) & set(s.hold(U))) == j]

    def polys(s, T, rq):  # part T's share of the seven rows
        K = s.k[T]
        sym = [
            F(K, 'A'),
            F(K, 'B'),
            (F(K, 'C') + (s.cor if T == s.P[0] else 0)) % p,
            F(K, rq, 'a'),
            F(K, rq, 'Pi'),
            0,
            F(K, rq, 'mk'),
        ]
        return [[F(K, rq, r, i) for i in range(l)] + [sym[r]] for r in range(7)]

    def coins(s, v):  # the challenges of view v, hashed from the sums over parts
        rq = v[0]
        h = H(rq)
        cs = []
        sums = []
        for r, m in enumerate(v[1:]):
            ys = [m['y'][str(T)] for T in s.P]
            if r == 0:
                x = H(
                    [H(q, [sum(y[q][0][c] for y in ys) % p for c in range(7)], [y[q][1] for y in ys]) for q in range(N)]
                )
            else:
                x = [sum(t) % p for t in zip(*ys)]
                if r == 2:
                    x = [(x[0] + sum(m['pf'][str(j)]['c'] for j in s.S)) % p]
            sums.append(x)
            h = H(h, x)
            cs.append(h)
        return cs, sums

    def y(s, T, v):  # part T's value in the round after view v
        rq = v[0]
        r = len(v) - 1
        P = s.polys(T, rq)
        K = s.k[T]
        cs, su = s.coins(v)
        vh = H(v)
        if r == 0:
            return [
                [[(ev(P[c], q + 1) + F(rq, T, q, H(K, rq, q), c)) % p for c in range(7)], H(rq, T, q, H(K, rq, q))]
                for q in range(N)
            ]
        if r == 1:
            return [(P[6][i] + sum(F(cs[0], c) * P[c][i] for c in range(6))) % p for i in range(d + 1)]
        if r == 2:
            return [(P[4][d] - sum(F(K, vh, j, 'ka') for j in s.hold(T))) % p]
        if r == 3:
            return [(F(cs[2]) * P[0][d] + P[3][d]) % p]
        if r == 4:
            chi = F(cs[2])
            th = F(cs[3])
            w = [th * chi, su[3][0], -chi, th, 1, 1]
            return [sum(w[c] * P[c][i] for c in range(6)) % p for i in range(d + 1)]
        return [H(K, rq, q) for q in s.J(cs[4])]

    def J(s, h):
        return sorted(random.Random(h).sample(range(N), l))

    def e(s, T, j, v, x):
        return (x * s.polys(T, v[0])[3][d] + F(s.k[T], H(v), j, 'a2')) % p

    def u(s, U, j, v, x, e):
        return (
            sum(e[str(T)] for T, W in s.pairs(j) if W == U) * s.polys(U, v[0])[1][d]
            + x * F(s.k[U], H(v), j, 'ka')
            + F(s.k[U], H(v), j, 'k2')
        ) % p

    def proof(s, j, v, sh=0):  # member j's share of the product, shifted by sh, with its proof
        vh = H(v)
        Q = {T: s.polys(T, v[0]) for T in s.own(j)}
        c = (
            sum(Q[T][3][d] * Q[U][1][d] for T, U in s.pairs(j)) + sum(F(s.k[T], vh, j, 'ka') for T in s.own(j)) + sh
        ) % p
        c2 = (
            sum(F(s.k[T], vh, j, 'a2') * Q[U][1][d] for T, U in s.pairs(j))
            + sum(F(s.k[T], vh, j, 'k2') for T in s.own(j))
        ) % p
        x = F(vh, j, c, c2)
        e = {str(T): s.e(T, j, v, x) for T in s.own(j)}
        u = {str(U): s.u(U, j, v, x, e) for U in s.own(j)}
        return dict(c=c, c2=c2, e=e, u=u)

    def call(s, i, v):  # pure function; True = i releases its key shares on view v
        for r in range(1, len(v)):
            w = v[:r]
            m = v[r]
            for T in s.own(i):
                if m['K'][str(T)] != H(s.k[T], H(w)):
                    return False
                if 'y' not in s.mut and m['y'][str(T)] != s.y(T, w):
                    return False
            if r == 3 and 'pf' not in s.mut:
                for j in s.S:
                    f = m['pf'][str(j)]
                    x = F(H(w), j, f['c'], f['c2'])
                    if (sum(f['u'].values()) - x * f['c'] - f['c2']) % p:
                        return False
                    if 'eu' not in s.mut:
                        for T in s.own(i):
                            if j not in T and (
                                f['e'][str(T)] != s.e(T, j, w, x) or f['u'][str(T)] != s.u(T, j, w, x, f['e'])
                            ):
                                return False
        return True

    def run(s, rq, C, att=None):  # one session with corrupt set C; None if it is stopped
        v = [rq]
        hon = s.hold(C)
        for r in range(6):
            ok = [s.call(i, v) for i in hon]
            if not (any(ok) if 'all' in s.mut else all(ok)):
                return None
            m = dict(K={str(T): H(s.k[T], H(v)) for T in s.P}, y={str(T): s.y(T, v) for T in s.P})
            if r == 2:
                m['pf'] = {str(j): s.proof(j, v) for j in s.S}
            if att:
                att(s, r, v, m)
            v = v + [m]
        return v

    def ver(s, v):  # the verifier's equations on a finished view
        cs, su = s.coins(v[:6])
        chi = F(cs[2])
        th = F(cs[3])
        w = [th * chi, su[3][0], -chi, th, 1, 1]
        if (su[4][d] - su[2][0] - th * su[3][0]) % p:
            return False
        for n, q in enumerate(s.J(cs[4])):
            col = [
                sum(v[1]['y'][str(T)][q][0][c] - F(v[0], T, q, v[6]['y'][str(T)][n], c) for T in s.P) % p
                for c in range(7)
            ]
            if (ev(su[1], q + 1) - col[6] - sum(F(cs[0], c) * col[c] for c in range(6))) % p or (
                ev(su[4], q + 1) - sum(w[c] * col[c] for c in range(6))
            ) % p:
                return False
        return True


def atts(s, C):  # alter one part's value in one round, or shift a corrupt member's share of the product
    L = []
    for T in s.P:
        for r0 in range(5):

            def a(s, r, v, m, T=T, r0=r0):
                if r == r0:
                    y = m['y'][str(T)]
                    if r == 0:
                        y[3][1] = H('x')
                    else:
                        y[0] = (y[0] + 1) % p

            L.append(a)
    for j in C:
        for fix in [None] + s.own(j):

            def a(s, r, v, m, j=j, fix=fix):
                if r == 2:
                    f = s.proof(j, v, 1)
                    if fix is not None:
                        f['u'][str(fix)] = (f['u'][str(fix)] + F(H(v), j, f['c'], f['c2'])) % p
                    m['pf'][str(j)] = f

            L.append(a)
    return L


for f in (1, 2):
    for mut in [(), ('y',), ('pf',), ('eu',), ('all',)]:
        s = G(f, mut)
        tot = bad = 0
        hon = 0
        for C in (s.P if f == 1 else s.P[:2]):
            v = s.run('m', C)
            hon += s.ver(v)
            for a in atts(s, C):
                tot += 1
                bad += s.run('m', C, a) is not None
        print('f', f, 'deleted', mut, 'honest ok', hon, 'second views', bad, 'of', tot)
