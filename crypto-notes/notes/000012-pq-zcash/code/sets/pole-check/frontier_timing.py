# Exhaustive checks: the timing rule for era identifiers behind a frontier (anchor age in blocks or in epochs),
# the root count over two tiny fields, and the keying of node labels.
import itertools, os
from math import comb
from multiprocessing import Pool


def timing(a):
    E, Q, m, Ds, mut, rule = a
    Tm = E * (3 * Q + 1)
    ep = lambda t: t // E
    # oldest admissible anchor
    low = lambda t: max(0, t - m * E if rule == 'blocks' else (ep(t) - m + 1) * E)

    # one note born at block 0; F history monotone; returns unsafe if two spends accepted
    def Fs(t, cur):
        if t == Tm:
            yield cur
            return
        top = ep(t + 1) + (1 if mut == 'early' else 0)  # epochs < ep(t+1) are closed after block t
        for f in range(cur[-1] if cur else 0, top + 1):
            yield from Fs(t + 1, cur + [f])

    cnt = 0
    for F in Fs(0, []):
        f = lambda h: F[h - Ds] if h >= Ds else 0
        adm = lambda x: next((t for t in range(Tm) if F[t] > x), Tm)

        def opts(t):
            for h in range(low(t) if mut != 'oldanchor' else 0, t):
                xs = [ep(t)]
                if mut == 'fileanchor':
                    xs = [ep(h)]
                if mut == 'anyver_lo':
                    xs = range(ep(h), ep(t) + 1)
                if mut == 'anyver_hi':
                    xs = range(ep(t), ep(t) + 2)
                for x in xs:
                    if mut != 'span' and f(h) < Q * (x // Q - 1):
                        continue
                    yield h, x

        for t1 in range(1, Tm):
            for x1 in {x for _, x in opts(t1)}:
                for t2 in range(t1, Tm):
                    keep = f(low(t2)) + (1 if mut == 'drop' else 0)
                    for h, x2 in opts(t2):
                        cnt += 1
                        if x1 < f(h) and t1 <= adm(x1):
                            continue  # private part: key is in the tile
                        shown = {x2 // Q} | ({x2 // Q - 1} if f(h) < Q * (x2 // Q) and mut != 'noback' else set())
                        lo = f(h) + (1 if mut == 'skipf' else 0)
                        if max(lo, keep) <= x1 <= ep(t2) and x1 // Q in shown:
                            continue
                        return ('UNSAFE', cnt)
    return ('safe', cnt)


# root count of the difference of two hints over F_p[i]
def roots(p, h):
    mul = lambda a, b: ((a[0] * b[0] - a[1] * b[1]) % p, (a[0] * b[1] + a[1] * b[0]) % p)
    pts = []
    for a in range(p):
        for b in range(1, p):
            w = []
            for x in range(h):
                n = pow(((a - x) ** 2 + b * b) % p, p - 2, p)
                q = ((a - x) * n % p, -b * n % p)
                w += [q, mul(q, q)]
            pts.append(w)
    best = 0
    forge = set()
    for co in itertools.product(range(p), repeat=2 * h):
        if not any(co):
            continue
        z = [
            i
            for i, w in enumerate(pts)
            if sum(c * q[0] for c, q in zip(co, w)) % p == 0 and sum(c * q[1] for c, q in zip(co, w)) % p == 0
        ]
        best = max(best, len(z))
        if co[1] == 1 and not any(co[3::2]):
            forge |= set(z)
    return best, 2 * h - 1, len(pts), len(forge)


if __name__ == '__main__':
    with Pool(int(os.environ.get('JOBS', 1))) as P:
        for rule in ('blocks', 'epochs'):
            for mut in [
                None, 'early', 'oldanchor', 'fileanchor', 'anyver_lo', 'anyver_hi', 'span', 'drop', 'noback', 'skipf',
            ]:
                r = P.map(
                    timing,
                    [
                        (E, Q, m, Ds, mut, rule)
                        for E, Q in ((1, 1), (2, 1), (1, 2), (1, 3), (3, 1))
                        for m in (1, 2, 3)
                        for Ds in (0, 1, 2)
                    ],
                    1,
                )
                c = {}
                for x, _ in r:
                    c[x] = c.get(x, 0) + 1
                print(rule, mut, c, sum(n for _, n in r), flush=True)
    print('max roots, bound, points, points forgeable when known', roots(7, 3), roots(11, 2))
    nodes = []

    def Bk(a, w, k):
        if w == 0 or k == 0:
            return
        L = comb(w - 1 + k, k)
        nodes.append((a, a + L, w))
        Bk(a, w - 1, k)
        Bk(a + L, w, k - 1)

    Bk(0, 4, 5)
    cl = {b - 1: w for a, b, w in nodes}
    nodes += [(x, x + 1, cl.get(x, 5) - 1) for x in range(126) if cl.get(x, 5) >= 2]
    print(
        'nodes',
        len(nodes),
        'distinct (a,w)',
        len({(a, w) for a, b, w in nodes}),
        'slots distinct',
        all(
            len({w for a, b, w in nodes if a <= x < b}) == len([1 for a, b, w in nodes if a <= x < b])
            for x in range(126)
        ),
    )
