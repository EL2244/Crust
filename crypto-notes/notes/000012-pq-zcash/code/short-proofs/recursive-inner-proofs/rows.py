# The rows of the history proofs H (sv = 0) and Sv (sv = 1) for a constant quad PK and a start key K0. term = (table,
# position, component, coefficient, word, view, mask or bit, line)
def kmul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        b >>= 1
        if a >> 64:
            a ^= 1 << 64 | 27
    return r


def kinv(a):
    r = 1
    for i in range(63):
        a = kmul(a, a)
        r = kmul(r, a)
    return r


# fmt: off
g, lo, hi, tt, pv, o, pk, pn, pl, pc, ww, sel, fl, id_, st, en = (
    240, 244, 248, 252, 256, 260, 264, 268, 269, 270, 271, 272, 273, 274, 275, 276,
)
# fmt: on
key = [284, 285, 282, 283]
S = 288
bw = 408
out, nk = 404, 472
live, ct, sa = 24, 25, 26
IV = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A]


def rows(sv, PK, K0):
    T = []
    r4 = lambda w, n=4: list(range(w, w + n))

    def W(t, l, q, j, ws, ln=0, m=255, c=1):
        T.extend((t, l + 16 * q, j + i, c, w, 0, m, ln) for i, w in enumerate(ws))

    def b(t, l, q, j, w, *z):
        T.extend((t, l + 16 * q, j, 1, w, 1, x, 0) for x in z)

    def cs(l, q, j, *c):
        T.extend(('B', l + 16 * q, j + i, x, -1, 0, 255, 0) for i, x in enumerate(c) if x)

    x = lambda i, n=4: [-2 - i - h for h in range(n)]  # statement words: hist 0-3, free 4-5, port j at 6+6j
    for l in range(14):
        for a in range(4 * (l < 13)):
            b('A', l, a, 0, sel, 4 * l + a)
            W('B', l, a, 0, r4(16 * l + 16 + 4 * a))
        b('A', l, 4, 0, fl, l)
        W('B', l, 4, 0, r4(tt))
        b('C', l, 6, 0, fl, l, *[live] * (l < 1))
        b('C', l, 6, 0, sel, *range(max(0, 4 * l - 4), min(52, 4 * l + 4)))
    b('A', 14, 0, 0, fl, ct)
    W('B', 14, 0, 0, r4(o))
    b('A', 14, 1, 0, fl, sa)
    W('B', 14, 1, 0, x(0))
    for j in range(8):
        b('A', j, 5, 0, id_, j)
        cs(j, 5, 4, 1)
        b('B', j, 5, 4, fl, live)
        b('A', 8 + j, 5, 0, en, j)
        W('B', 8 + j, 5, 4 * sv, x(10 + 6 * j, 1), c=1 << 24)
        W('B', 8 + j, 5, 4 * sv, [pc], m=0x38)
        W('B', j + 8 * sv, 5, 0, x(6 + 6 * j))
        W('B', j + 8 * sv, 5, 0, r4(out) if sv else key)
        b('A', j, 7, 0, st, j)
        cs(j, 7, 0, 1, 1)
        b('B', j, 7, 0, id_, j)
        b('B', j, 7, 1, fl, sa)
    for a in range(3):
        b('A', 8 + a, 7, 0, fl, 16 + a)
        W('B', 8 + a, 7, 0, r4(lo, 8))
        W('B', 8 + a, 7, 0, r4(4 * a, 8))
    for a in range(4):
        b('A', 12 + a, 7, 0, fl, 20 + a)
        W('B', 12 + a, 7, 0, r4(tt))
        W('B', 12 + a, 7, 0, r4(224 + 4 * a))
    b('A', 11, 7, 0, fl, live)
    cs(11, 7, 0, *PK, 0xAB05 << 48, 0xAB04 << 48, 0xAC << 56)
    W('C', 11, 7, 0, r4(pk, 6))
    W('C', 11, 7, 6, [pc], m=0x80)
    W('C', 11, 7, 7, [ww])
    W('C', 11, 7, 7, [pc], m=7, c=1 | 1 << 32)
    b('A', 15, 6, 0, fl, live)
    cs(15, 6, 1, 40 | 27 << 32 if sv else 32 | 10 << 32, IV[2] | IV[3] << 32, IV[0] | IV[1] << 32)
    W('C', 15, 6, 0, [280, 281, 286, 287])
    for j, z in enumerate(([16, 17, 18], [20, 21, 22, 23], [ct, sa], [], [])):
        b('C', 15, 0, j, fl, live, *z)
    b('C', 15, 0, 3, bw + 3, 63)
    b('C', 15, 0, 4, bw + 7, 63)
    W('C', 15, 1, 0, r4(pv))
    W('C', 15, 1, 0, r4(o), 1)
    for w, ln in ((id_, 0), (en, 0), (id_, 1), (st, 1)):
        W('C', 15, 1, 4, [w], ln)
    W('C', 15, 2, 0, [st], 2)
    W('C', 15, 3, 0, r4(out if sv else g))
    W('C', 15, 3, 0, [396, 397])
    W('C', 15, 3, 0, [399, 398])
    W('C', 15, 3, 2, [402, 403], m=0x33, c=1 << 16)
    W('C', 15, 3, 2, [402, 403], m=0xCC, c=kinv(1 << 16))
    if sv:
        W('B', 14, 0, 4, key)
        W('B', 14, 0, 4, r4(nk))
        W('B', 14, 1, 4, key)
        cs(14, 1, 4, *K0)
        W('C', 15, 4, 0, r4(out))
        W('C', 15, 4, 0, r4(nk), 1)
    # adders: (number i, p, q); an operand is a set of (half word h = 2 word + half, rotation right); sum i is half word
    # 2 S + i
    H = lambda w, k: {(2 * w + k % 4, 0)}
    rot = lambda u, r: {(h, (s + r) % 32) for h, s in u}
    B = [H(282, i) for i in range(4)]
    D = [H(280, i) for i in range(4)]
    sc = list(range(16))
    A = []
    for u in range(29):
        e = u // 2 % 2
        if u and u % 4 == 0:
            sc = [sc[i] for i in (2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8)]
        for k in range(4):
            p = H(S + 4 * u - 4, k) if u < 28 else set()
            j = sc[8 * e + 2 * k + u % 2]
            i = 256 + 4 * u + k if sv else 232 + u // 4
            if u < 28 and (sv or j == 0):
                A.append(
                    (
                        i,
                        p,
                        (
                            {(2 * ww + u // 4 % 2, 0)}
                            if not sv
                            else {(2 * g + j, 0)} if j < 8 else {(2 * ww, 0)} if j == 8 else set()
                        ),
                    )
                )
                p = {(2 * S + i, 0)}
            m, n = (k + e) % 4, (k + 3 * e) % 4
            A.append((8 * u + k, p, B[m]))
            D[n] = rot(D[n] ^ H(S + 4 * u, k), 8 if u & 1 else 16)
            A.append((8 * u + 4 + k, H(S + 4 * u - 2, k + 2 * (1 - u % 2)) if u < 28 else set(), D[n]))
            B[m] = rot(B[m] ^ H(S + 4 * u + 2, k), 7 if u & 1 else 12)
    if not sv:
        A.append((239, set(), set()))
    IN = [r4(pv if l == 14 else pk) + r4(16 * l, 16) + [pl if l == 0 else pc if l == 14 else pn] for l in range(15)]
    return T, A, IN


if __name__ == '__main__':
    for sv in (0, 1):
        T, A, IN = rows(sv, [1, 2, 3, 4], [5, 6, 7, 8])
        print('Sv' if sv else 'H', 'terms', len(T), 'adders', len(A), 'calls with inputs', len(IN))
