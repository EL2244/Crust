# Greedy set B(U) for total degree a over F_2, on subspace chains U of A*, A = multilinear polynomials of degree <= a.
# usage: big|small m a T0 chains; 4 T0 < 2^(a+1) is the claim, other values are controls
import sys, random, itertools


def mons(m, a):
    return [s for s in range(2**m) if bin(s).count('1') <= a]


def setup(m, a):
    M = mons(m, a)
    e = [sum(1 << i for i, s in enumerate(M) if (w & s) == s) for w in range(2**m)]
    return M, e


def red(b, v):
    for x in b:
        if v ^ x < v:
            v ^= x
    return v


def add(b, v):
    v = red(b, v)
    if v:
        b = sorted(b + [v], reverse=True)
    return b


def span(b):
    o = [0]
    for x in b:
        o += [y ^ x for y in o]
    return o


pc = lambda x: bin(x).count('1')


class Big:  # elements of A* = F_2^cube / RM(m-a-1,m); unique sparse lifts
    def __init__(s, m, a, T0):
        s.m, s.a, s.T0 = m, a, T0
        N = 2**m
        s.N = N
        g = [sum(1 << w for w in range(N) if (w & t) == t) for t in mons(m, m - a - 1)]
        s.code = span(g)
        s.gb = []
        for x in g:
            s.gb = add(s.gb, x)

    def basis(s, vecs):
        b = list(s.gb)
        out = []
        for v in vecs:
            if red(b, v):
                out.append(v)
                b = add(b, v)
        return out

    def loc(s, vecs):
        U = s.basis(vecs)
        sp = []
        for u in span(U)[1:]:
            x = min((u ^ c for c in s.code), key=pc)
            if pc(x) <= 2 * s.T0:
                sp.append(x)
        seen = {0}
        st = [0]
        best = [0] * (s.N + 1)
        while st:
            Y = st.pop()
            for x in sp:
                Z = Y | x
                if Z not in seen and pc(Z) <= 2 * s.T0:
                    seen.add(Z)
                    st.append(Z)
        for Y in seen:
            if Y:
                h = (1 + sum(1 for x in sp if x & ~Y == 0)).bit_length() - 1
                lo = (Y & -Y).bit_length() - 1
                best[lo] = max(best[lo], 2 * h - pc(Y))
        for w in range(s.N - 1, -1, -1):
            best[w] = max(best[w], best[w + 1])
        marg = [best[w] - best[w + 1] for w in range(s.N)]
        return len(U), {w for w in range(s.N) if marg[w]}, {x.bit_length() - 1 for x in sp if pc(x) == 1}, max(marg)


class Small:  # brute force over all Y, m = 4
    def __init__(s, m, a, T0):
        s.m, s.a, s.T0 = m, a, T0
        s.N = 2**m
        s.M, s.e = setup(m, a)

    def img(s, v):
        o = 0
        for w in range(s.N):
            if v >> w & 1:
                o ^= s.e[w]
        return o

    def loc(s, vecs):
        b = []
        for v in vecs:
            b = add(b, s.img(v))
        best = [0] * (s.N + 1)

        def rec(w, lo, n, bY, bUY):
            if n:
                best[lo] = max(best[lo], 2 * (len(b) + len(bY) - len(bUY)) - n)
            if n == 2 * s.T0:
                return
            for x in range(w, s.N):
                rec(x + 1, x if n == 0 else lo, n + 1, add(bY, s.e[x]), add(bUY, s.e[x]))

        rec(0, 0, 0, [], b)
        for w in range(s.N - 1, -1, -1):
            best[w] = max(best[w], best[w + 1])
        marg = [best[w] - best[w + 1] for w in range(s.N)]
        return len(b), {w for w in range(s.N) if marg[w]}, {w for w in range(s.N) if not red(b, s.e[w])}, max(marg)


def run(cls, m, a, T0, trials):
    s = cls(m, a, T0)
    r = random.Random(2)
    st = dict(steps=0, notR=0, nonmono=0, jumpB=0, overdim=0, marg=0, jumpR=0, jumpR_gt2=0)
    for trial in range(trials):
        mode = r.choice(['tree', 'tree', 'star', 'w3', 'mix', 'dense'])
        pts = r.sample(range(s.N), min(s.N, T0 + r.randrange(0, 5)))
        vs = []
        for i in range(T0):
            k = {'tree': 2, 'star': 2, 'w3': 3, 'mix': r.randrange(1, 5), 'dense': r.choice([1, 2, s.N // 2])}[mode]
            if mode in ('tree', 'star'):
                v = (
                    (1 << pts[0])
                    if i == T0 - 1
                    else (1 << pts[i + 1]) | (1 << pts[0 if mode == 'star' else r.randrange(i + 1)])
                )
            elif k > len(pts):
                v = r.getrandbits(s.N)
            else:
                v = sum(1 << x for x in r.sample(pts, k))
            vs.append(v)
        if r.random() < 0.4:
            r.shuffle(vs)
        d0, B0, R0 = 0, set(), set()
        for i in range(1, T0 + 1):
            d, B, R, mg = s.loc(vs[:i])
            st['steps'] += 1
            st['notR'] += not R <= B
            st['nonmono'] += not B0 <= B
            st['overdim'] += len(B) > d
            st['marg'] = max(st['marg'], mg)
            if d > d0:
                st['jumpB'] = max(st['jumpB'], len(B - B0))
                st['jumpR'] = max(st['jumpR'], len(R - R0))
                st['jumpR_gt2'] += len(R - R0) > 2
            else:
                st['nonmono'] += B != B0
            d0, B0, R0 = d, B, R
    print(cls.__name__, 'm', m, 'a', a, 'T0', T0, '4T0<2^(a+1):', 4 * T0 < 2 ** (a + 1), st, flush=True)


if __name__ == '__main__':
    c, m, a, T0, trials = sys.argv[1:6]
    run({'big': Big, 'small': Small}[c], int(m), int(a), int(T0), int(trials))
