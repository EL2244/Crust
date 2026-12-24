# Kind tables of the three lower modes: K leaf pair (SHAKE128), B batch (one format, nodes classed by tree, height and
# index), C history proof (BLAKE3).
# A cell is x = (tag, data); cls: class; names: (class, digest) pairs it holds; read: the reader; link, fixed, nxt,
# true: placing of cells (K and B).
import struct, random, collections as co

M32 = (1 << 32) - 1
IV = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19]
P = lambda f, *a: struct.pack(f, *a)
W = lambda x, i: x[1][32 * i : 32 * i + 32]


class K:
    def __init__(s, sh):
        s.sh = sh  # start value -> (o0 = lanes before the tops, tops, height, blocks)

    def f(s, x):
        return x[0] >> 32 & 255, x[0] >> 40 & 4095, x[0] & M32

    def kind(s, x):
        return s.f(x)[0]

    def cls(s, x):
        k, j, i = s.f(x)
        if x[0] >> 52 != 0x9F0:
            return None
        return (
            (1, j)
            if k == 1
            else (2, j, i) if k == 2 else (3, j, i) if k == 3 and j and i < 1 << 30 and not any(W(x, 4)) else None
        )

    def tops(s, x, a):
        o, t, h, _ = a
        j = s.f(x)[1]
        return [((3, h, u), W(x, w)) for w in range(1, 5) for u in [(16 * j + 4 * w - 4 - o) // 4] if 0 <= u < t]

    def names(s, x):
        k, j, i = s.f(x)
        if k == 1:
            return [((1, j - 1), W(x, 0))][:j] + [n for a in s.sh.values() for n in s.tops(x, a)]
        if k == 2:
            return [((2, j - 1, i), W(x, 0))][:j]
        return (
            [((3, j - 1, 4 * i + w), W(x, w)) for w in range(4)]
            if j > 1
            else [((2, b - 1, 4 * i + w), W(x, w)) for w in range(4) for b in {a[3] for a in s.sh.values()}]
        )

    def read(s, z, look):
        ch = [z]
        while s.f(ch[-1])[1]:
            y = look((1, s.f(ch[-1])[1] - 1), W(ch[-1], 0), ch[-1])
            if not y:
                return 0
            ch.append(y)
        a = s.sh.get(W(ch[-1], 0))
        if not a:
            return 0
        st = [(n, x) for x in ch for n in s.tops(x, a)]
        while st:
            (c, v), f = st.pop()
            y = look(c, v, f)
            if y:
                st += [(n, y) for n in s.names(y) if n[0][0] == 3 or c[0] == 2 or n[0][1] == a[3] - 1]
        return 1

    def link(s, x):
        k, j, i = s.f(x)
        return ((1, j - 1), W(x, 0)) if k == 1 and j else None

    def fixed(s, x):
        k, j, i = s.f(x)
        return s.cls(x) if k > 1 else (1, 0, W(x, 0)) if j == 0 and W(x, 0) in s.sh else None

    def nxt(s, x, p):
        return (1, p[1] + 1, p[2])

    def true(s, x, p):
        return s.tops(x, s.sh[p[2]]) if p[0] == 1 else s.names(x)


TB = 0x71700001  # upper counter bits of the batch's slice


class B:
    def __init__(s, fd, n, dp, nb, rd):
        s.fd, s.n, s.dp, s.nb, s.rd = fd, n, dp, nb, rd
        s.iv = P('<8I', *IV[:7], IV[7] ^ n)

    def kind(s, x):
        return x[0] & 255, x[0] >> 8 & 255

    def key(s, x):
        a, b = struct.unpack('<2I', bytes(u ^ v for u, v in zip(x[1][24:32], s.fd[24:])))
        return (a, b) if x[1][:24] == s.fd[:24] else None

    def cls(s, x):
        k, b = s.kind(x)
        if x[0] >> 16 != TB:
            return None
        if (k, b) in ((1, 0), (1, 1), (2, 0)):
            return 'step'
        if k == 4 and b < 8 or k == 6 and b == 0:
            return (k, b)
        if k == 5 and b == 0 and s.key(x):
            a, i = s.key(x)
            l, h = a & 255, a >> 8
            return (5, l, h, i) if l < len(s.dp) and 0 < h <= s.dp[l] and i < 1 << s.dp[l] - h else None

    def roots(s, x):
        if s.kind(x) == (1, 1):
            return [((5, 0, s.dp[0], 0), W(x, 1))] if W(x, 0) == s.fd else []
        r = struct.unpack('<I', x[1][84:88])[0]
        return [((5, s.rd[r], s.dp[s.rd[r]], 0), W(x, 1))] if s.kind(x) == (2, 0) and r in s.rd else []

    def names(s, x):
        c = s.cls(x)
        k, b = s.kind(x)
        if c == 'step':
            return s.roots(x) + ([('step', W(x, 0))] if b == 0 else [((6, 0), W(x, 2))] if s.roots(x) else [])
        if k == 4:
            return [((4, b - 1), W(x, 0))][:b]
        if k == 6:
            return [(c, W(x, 0))]
        _, l, h, i = c
        return [((5, l, h - 1, 2 * i + w) if h > 1 else (4, s.nb[l] - 1), W(x, 1 + w)) for w in (0, 1)]

    def read(s, z, look):
        ch = [z]
        while s.kind(ch[-1])[1] == 0:
            y = look('step', W(ch[-1], 0), ch[-1])
            if not y or len(ch) > 1 << 14:
                return 0
            ch.append(y)
        y = ch[-1]
        if s.kind(y) != (1, 1) or W(y, 0) != s.fd:
            return 0
        v = W(y, 2)
        for i in range(s.n // 4):
            y = look((6, 0), v, y)
            if not y:
                return 0
            v = W(y, 0)
        if v != s.iv:
            return 0
        st = [(n, x, 0) for x in ch for n in s.roots(x)]
        while st:
            (c, v), f, p = st.pop()
            y = look(c, v, f)
            if y:
                st += [(n, y, (c[1], 2 * c[3] + w) if c[0] == 5 else p) for w, n in enumerate(s.names(y))]
                if c == (4, 0):
                    assert s.key(y) == p
        return 1

    def link(s, x):
        c = s.cls(x)
        k, b = s.kind(x)
        return (c, W(x, 0)) if k == 6 or c == 'step' and b == 0 else ((4, b - 1), W(x, 0)) if k == 4 and b else None

    def fixed(s, x):
        c = s.cls(x)
        k, b = s.kind(x)
        return (
            c
            if k == 5
            else (
                ('step', 0)
                if (k, b) == (1, 1) and W(x, 0) == s.fd
                else (
                    (6, 0, 1) if k == 6 and W(x, 0) == s.iv else (4, 0) + s.key(x) if c == (4, 0) and s.key(x) else None
                )
            )
        )

    def nxt(s, x, p):
        return ('step', p[1] + 1) if p[0] == 'step' else (6, 0, p[2] + 1) if p[0] == 6 else (4, p[1] + 1) + p[2:]

    def true(s, x, p):
        if p[0] == 'step':
            return s.roots(x) + [((6, 0, s.n // 4), W(x, 2))][p[1] :]
        if p[0] != 5:
            return []
        return s.names(x) if p[2] > 1 else [((4, s.nb[p[1]] - 1, p[1], 2 * p[3] + w), W(x, 1 + w)) for w in (0, 1)]


class C:
    def __init__(s, ct, t, d, nb, at):
        s.ct, s.t, s.d, s.nb, s.at = ct, t, d, nb, at

    def f(s, x):
        return x[0] >> 32 & 15, x[0] >> 36 & 15, x[0] >> 40 & 255, x[0] & M32

    # height left above node b
    def h(s, l, b):
        h = s.d[l] - 3 * (b // 2 + 1)
        return h if h >= 0 else 1 if h == -1 and b % 2 == 0 else None

    def cls(s, x):
        k, l, b, a = s.f(x)
        if x[0] >> 48 != s.ct:
            return None
        if k == 1:
            return (1, 0, 0, a) if l == b == 0 else None
        if l >= len(s.d) or a >> s.d[l] >= s.t[l]:
            return None
        if k == 4:
            return (4, l, b, a) if b < s.nb[l] else None
        if k == 5 and s.h(l, b) is not None:
            y = a % (1 << s.d[l]) >> s.h(l, b)
            return (5, l, b, a) if y == 0 or y in (1, 5) and b % 2 == 0 and 3 * (b // 2 + 1) <= s.d[l] else None

    def top(s, l, u):
        d = s.d[l]
        c = d % 3 > 0
        return (5, l, 2 * (d // 3) - (d % 3 < 2), (u >> c << d) + (u & c))

    def names(s, x):
        k, l, b, a = s.cls(x)
        if k == 1:
            return [((1, 0, 0, a - 1), W(x, 0))][:a] + [
                (s.top(l, u), W(x, 1 + w))
                for l in range(len(s.d))
                for w in (0, 1)
                for u in [2 * (a - s.at[l]) + w]
                if 0 <= u < s.t[l] << (s.d[l] % 3 > 0)
            ]
        if k == 4:
            return [((4, l, b - 1, a), W(x, 0))][:b]
        h = s.h(l, b)
        y = a % (1 << s.d[l]) >> h
        dn = (5, l, b - 1) if b else (4, l, s.nb[l] - 1)
        g = (0, 1, 5) if b % 2 else (0, 1) if 3 * (b // 2 + 1) > s.d[l] else {0: (0, 1, 2), 1: (4, 5, 6), 5: (3, 7)}[y]
        return [(dn + (a + (e - y << h),), W(x, w)) for w, e in enumerate(g)]


rb = random.randbytes
if __name__ == '__main__':
    random.seed(1)
    # history proof: windows in which one node names one class, over all depths d = 3..14 on one constant
    for tag in ('b counts nodes', 'height in b'):
        N = co.defaultdict(set)
        for d in range(3, 15):
            m = C(1, [1 << 15 - d], [d], [3], [0])
            for bb in range(10):
                for a in range(1 << 15):
                    x = (1 << 48 | 5 << 32 | bb << 40 | a, bytes(32) + b'1' * 32 + b'2' * 32)
                    if m.cls(x):
                        t = lambda u: (
                            u if tag[0] == 'b' else 64 + m.h(0, u) if 3 * (u // 2 + 1) > d else 2 * m.h(0, u) + u % 2
                        )
                        for c, v in m.names(x):
                            N[t(bb), a, c[0], t(c[2]) if c[0] == 5 else 0, c[3]].add(v[0])
        print(tag, 'windows a class', dict(co.Counter(map(len, N.values()))))
    print(
        'batch parity rule fails',
        sum(
            bin(i ^ 2 * i + a).count('1') % 2 != a
            for i in list(range(1 << 16)) + [random.getrandbits(31) for _ in range(1 << 16)]
            for a in (0, 1)
        ),
    )
