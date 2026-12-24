# Least byte b >= 2 with z^16+z^3+z+b irreducible over the AES field (the constant BC).
def m(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        if a & 256:
            a ^= 0x11B
        b >>= 1
    return r


T = [[m(a, b) for b in range(256)] for a in range(256)]
inv = [0] + [T[a].index(1) for a in range(1, 256)]


def mod(a, f):
    a = a[:]
    while a and a[-1] == 0:
        a.pop()
    while len(a) >= len(f):
        c = T[a[-1]][inv[f[-1]]]
        o = len(a) - len(f)
        for i, x in enumerate(f):
            a[o + i] ^= T[c][x]
        while a and a[-1] == 0:
            a.pop()
    return a


def sq(a, f):
    r = [0] * (2 * len(a))
    for i, x in enumerate(a):
        r[2 * i] = T[x][x]
    return mod(r, f)


for b in range(2, 256):
    f = [b, 1, 0, 1] + [0] * 12 + [1]
    x = [0, 1]
    ok = True
    for k in range(8):
        for _ in range(8):
            x = sq(x, f)
        g = x + [0] * (2 - len(x))
        g[1] ^= 1
        h = f
        g = mod(g, f)
        while g:
            h, g = g, mod(h, g)
        if len(h) > 1:
            ok = False
            break
    if ok:
        print('least constant term:', b)
        break
