# L2 (invariance at unlocated points) for all labels, by duality. L2 holds for (q,q',qJ) iff (q eq_w, q' eq_w) lies in
# qN_b x q'N_b + diag(qJ V_{D-aJ}); qJ = 1 is well-definedness.
# usage: m a aJ D triples
import sys, random, itertools


def pm(f, g):
    o = set()
    for x in f:
        for y in g:
            o ^= {tuple(i + j for i, j in zip(x, y))}
    return o


def run(m, a, aJ, D, trials):
    cube = list(itertools.product((0, 1), repeat=m))
    mon = [e for e in itertools.product(range(D + 1), repeat=m) if sum(e) <= D]
    ix = {e: i for i, e in enumerate(mon)}
    L = len(mon)
    u = lambda i, k: tuple(k if j == i else 0 for j in range(m))

    def prod(fs):
        o = {(0,) * m}
        for f in fs:
            o = pm(o, f)
        return o

    Nb = [
        prod([({u(i, k)} if k < 2 else {u(i, k), u(i, k - 1)}) for i, k in enumerate(e)])
        for e in mon
        if sum(e) <= D - a and max(e) > 1
    ]
    vec = lambda f: sum(1 << ix[x] for x in f)
    r = random.Random(4)
    n = bad = 0
    val = lambda q, w: sum(all(y >= x for x, y in zip(e, w)) for e in q) % 2

    def rq(k, w):
        while 1:
            if r.random() < 0.5:
                q = {e for e in cube if sum(e) <= k and r.random() < 0.5}
            else:
                q = prod([{u(i, 1)} | ({u(i, 0)} if r.random() < 0.5 else set()) for i in r.sample(range(m), k)])
            if val(q, w):
                return q

    for trial in range(trials):
        w = r.choice(cube)
        eq = prod([{u(i, 1)} if x else {u(i, 0), u(i, 1)} for i, x in enumerate(w)])
        q, q2, qJ = rq(a, w), rq(a, w), rq(aJ, w)
        dJ = max(map(sum, qJ))
        B = {}
        gens = (
            [vec(pm(q, x)) for x in Nb]
            + [vec(pm(q2, x)) << L for x in Nb]
            + [vec(pm(qJ, {e})) * (1 + (1 << L)) for e in mon if sum(e) <= D - dJ]
        )

        def red(v):
            while v:
                h = v.bit_length()
                if h not in B:
                    return v
                v ^= B[h]
            return 0

        for g in gens:
            g = red(g)
            if g:
                B[g.bit_length()] = g
        n += 1
        bad += red(vec(pm(q, eq)) | (vec(pm(q2, eq)) << L)) != 0
    print('dual m', m, 'a', a, 'aJ', aJ, 'D', D, 'need', m + 2 * a + aJ, 'triples', n, 'bad', bad, flush=True)


if __name__ == '__main__':
    run(*map(int, sys.argv[1:5]), int(sys.argv[5]))
