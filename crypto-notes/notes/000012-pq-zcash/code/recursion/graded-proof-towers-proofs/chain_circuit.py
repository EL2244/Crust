# Lemma 6: a reversible bucket step by binary search and a chain of swaps, for B <= 15, run on basis states.
# Prints the gates counted, the formula of Lemma 6, and the sorted-bucket formula (Lemma 5 of the short tower) that it
# replaces.
import random, sys


class M:
    def __init__(s):
        s.w = []
        s.n = 0
        s.mem = [{}, {}]

    def reg(s, k):
        a = list(range(len(s.w), len(s.w) + k))
        s.w += [0] * k
        return a

    def run(s, P):
        w = s.w
        for g in P:
            if g[0] == 'S':
                _, m, ad, r = g
                a = tuple(w[i] for i in ad)
                o = s.mem[m].get(a, [0] * len(r))
                s.mem[m][a] = [w[i] for i in r]
                for i, b in zip(r, o):
                    w[i] = b
                s.n += len(ad) + len(r)
            else:
                if all(w[i] for i in g[1:]):
                    w[g[0]] ^= 1
                assert len(g) <= 3
                s.n += 1


def inc(y, an):  # y += 1, low bit first
    P = [(an[0], y[0])] + [(an[i], an[i - 1], y[i]) for i in range(1, len(y) - 1)]
    Q = []
    for i in range(len(y) - 1, 0, -1):
        Q += [(y[i], an[i - 1]), P[i - 1]]
    return P + Q + [(y[0],)]


def addc(y, c, an):
    return [g for i in range(len(y)) if c >> i & 1 for g in (inc(y[i:], an) if i < len(y) - 1 else [(y[i],)])]


def take(m, K, B, W, a, idx=0):
    bk, nk, kr, pr = m.reg(a), m.reg(K), m.reg(K + 1), m.reg(W)
    y, ad, an = m.reg(5), m.reg(4), m.reg(K + 1)
    c, f, v, z = m.reg(1)[0], m.reg(1)[0], m.reg(1)[0], m.reg(1)[0]
    P = []
    # rank j lives at address B-1-j mod 16; y holds the complement of the rank; nk = key of x, kr = (key, flag) read
    # from the key array
    adr = [(ad[i], y[i]) for i in range(4)] + addc(ad, B, an)
    rd = adr + [('S', 0, bk + ad, kr)]
    maj = []
    prev = z
    # carry of key_x + not key = [key < key_x]
    for i in range(K):
        maj += [(kr[i],), (kr[i], nk[i]), (prev, nk[i]), (nk[i], prev, kr[i])]
        prev = nk[i]
    P += [(y[4],)]
    for i in (3, 2, 1, 0):  # probe rank (high bits | 2^i - 1): complement has bit i set, lower bits clear
        P += [(y[i],)] + rd + maj + [(c, prev, kr[K])] + maj[::-1] + rd[::-1] + [(y[i], c), (y[i],), (c, y[i]), (y[i],)]
    PR = P[:]
    eq = [g for i in range(K) for g in ((kr[i], nk[i]),)]
    nn = [(nk[i],) for i in range(K)]
    al = [(an[0], kr[K], kr[0])] + [(an[i], an[i - 1], kr[i]) for i in range(1, K)]
    P += (
        adr
        + [('S', 0, bk + ad, kr)]
        + nn
        + eq
        + al
        + [(f, an[K - 1])]
        + al[::-1]
        + eq
        + nn
        + [('S', 0, bk + ad, kr)]
        + adr[::-1]
    )
    for t in range(B):  # y = t - rank; address y if f and y >= 0, else 15
        pre = [(y[4],), (v, f, y[4]), (y[4],)] + [
            g for i in range(4) for g in ((y[i],), (ad[i], y[i], v), (y[i],), (ad[i],))
        ]
        P += inc(y, an) + pre + [('S', 0, bk + ad, kr), ('S', 1, bk + ad, pr)] + pre[::-1]
    P += [(kr[K], f)] + [(kr[i], f, nk[i]) for i in range(K)]
    if idx:
        P += addc(y, B, an)[::-1] + PR[::-1]  # an index access restores the counter and undoes the probes
    return P, bk, nk, pr, f


def test(K, B, W, a, n, idx=0):
    for it in range(n):
        m = M()
        P, bk, nk, pr, f = take(m, K, B, W, a, idx)
        rb = lambda k: [random.getrandbits(1) for _ in range(k)]
        b = rb(a)
        o = random.choice([0, 1, B - 1, random.randrange(B)])
        ks = random.sample(range(min(2**K, 2**60)), o + 1)
        ks = [k << max(K - 60, 0) for k in ks]
        bits = lambda k: [k >> i & 1 for i in range(K)]
        Z = {k: rb(W) for k in ks[1:]}
        x = ks[0]

        def io(Z):
            return [
                {
                    tuple(b + [(B - 1 - j) >> i & 1 for i in range(4)]): (bits(k) + [1] if h == 0 else Z[k])
                    for j, k in enumerate(sorted(Z))
                }
                for h in (0, 1)
            ]

        p0, p1 = random.getrandbits(1), random.getrandbits(1)
        y0, y1 = rb(W), rb(W)
        m.mem = io({**Z, x: y0} if p0 else Z)
        for r, s in ((bk, b), (nk, bits(x))):
            for i, u in zip(r, s):
                m.w[i] = u
        w0 = m.w[:]
        m.run(P)
        assert m.w[f] == p0 and [m.w[i] for i in pr] == (y0 if p0 else [0] * W)
        cl = lambda: [{k: u for k, u in h.items() if any(u)} for h in m.mem]
        nz = lambda T: [{k: u for k, u in h.items() if any(u)} for h in T]
        assert cl() == nz(io(Z)) and (
            not idx or all(u == v for i, (u, v) in enumerate(zip(m.w, w0)) if i != f and i not in set(pr))
        )
        m.w[f] = p1
        for i, u in zip(pr, y1 if p1 else [0] * W):
            m.w[i] = u
        m.run(P[::-1])
        assert m.w == w0 and cl() == nz(io({**Z, x: y1} if p1 else Z))
    f = 2 * B * (W + K + 1 + 2 * a + 64) + 104 * K + 20 * a + 700
    if idx:
        print(
            'index K',
            K,
            'B',
            B,
            'payload',
            W,
            'address',
            a,
            'runs',
            n,
            'gates per access',
            m.n // 2,
            '| formula of Lemma 6:',
            B * (W + K + 1 + 2 * a + 64) + 92 * K + 18 * a + 702,
        )
        return
    print(
        'K',
        K,
        'B',
        B,
        'payload',
        W,
        'address',
        a,
        'runs',
        n,
        'gates',
        m.n,
        '| formula of Lemma 6:',
        f,
        '| sorted-bucket formula:',
        B * (4 * (W + K + 1) + 16 * K + 20) + 2 * a + 16 * K,
    )


random.seed(1)
test(4, 7, 3, 2, 3000)
test(5, 15, 2, 1, 3000)
test(139, 12, 1537, 76, 40)
test(137, 11, 1287, 78, 40)
test(134, 9, 2937, 81, 40)
test(161, 15, 1333, 82, 40)
test(4, 7, 3, 2, 1000, 1)
test(5, 15, 2, 1, 1000, 1)
test(139, 12, 262, 76, 20, 1)
test(161, 15, 304, 82, 20, 1)
test(134, 9, 1336, 81, 5, 1)
