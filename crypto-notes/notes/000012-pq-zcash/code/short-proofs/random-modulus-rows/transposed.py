# identity check: values at t <= 63 points from values on a coset of 1,024, in 7K to 9K products (over GF(2^16), Cantor
# basis)
import random

random.seed(1)
E = [0] * 131070
L = [0] * 65536
x = 1
for i in range(65535):
    E[i] = E[i + 65535] = x
    L[x] = i
    x <<= 1
    if x >> 16:
        x ^= 0x1100B
cnt = 0


def mul(a, b):
    global cnt
    cnt += 1
    return E[L[a] + L[b]] if a and b else 0


inv = lambda a: E[65535 - L[a]]
rt = {mul(a, a) ^ a: a for a in range(65536)}
be = [1]
for i in range(15):
    be.append(rt[be[-1]])


def w(i):
    r = 0
    for b in range(16):
        if i >> b & 1:
            r ^= be[b]
    return r  # s_b(w(i)) = w(i>>b)


def fft(f, o, n):
    for b in range(n - 1, -1, -1):
        h = 1 << b
        for j in range(0, 1 << n, 2 * h):
            s = w((o + j) >> b)
            for i in range(j, j + h):
                f[i] ^= mul(s, f[i + h])
                f[i + h] ^= f[i]


def ifft(f, o, n):
    for b in range(n):
        h = 1 << b
        for j in range(0, 1 << n, 2 * h):
            s = w((o + j) >> b)
            for i in range(j, j + h):
                f[i + h] ^= f[i]
                f[i] ^= mul(s, f[i + h])


def fftT(f, o, n):
    for b in range(n):
        h = 1 << b
        for j in range(0, 1 << n, 2 * h):
            s = w((o + j) >> b)
            for i in range(j, j + h):
                f[i] ^= f[i + h]
                f[i + h] ^= mul(s, f[i])


def ifftT(f, o, n):
    for b in range(n - 1, -1, -1):
        h = 1 << b
        for j in range(0, 1 << n, 2 * h):
            s = w((o + j) >> b)
            for i in range(j, j + h):
                f[i + h] ^= mul(s, f[i])
                f[i] ^= f[i + h]


def ev(f, i, n):
    f = f[:]
    for b in range(n - 1, -1, -1):
        s = w(i >> b)
        f = [f[j] ^ mul(s, f[j + (1 << b)]) for j in range(1 << b)]
    return f[0]


def setup(P, o):
    Z = []
    for c in range(64):
        z = 1
        for p in P:
            z = mul(z, w(p ^ (o + c)))
        Z.append(z)
    co = Z[:]
    ifft(co, o, 6)
    I = []
    for j in range(0, 1024, 64):
        g = co[:]
        fft(g, o + j, 6)
        I += [inv(a) for a in g]
    return Z, I


def at(v, P, o, Z, I):
    m = [0] * 64
    for j in range(0, 1024, 64):
        g = [mul(v[j + i], I[j + i]) for i in range(64)]
        fftT(g, o + j, 6)
        m = [a ^ b for a, b in zip(m, g)]
    ifftT(m, o, 6)
    r = [mul(a, b) for a, b in zip(m, Z)]
    ifft(r, o, 6)
    return [mul(ev(r, p, 6), mul(w((p ^ o) >> 10), inv(w((p ^ o) >> 6)))) for p in P]


bad = n = 0
for it in range(12):
    t = random.choice((40, 60, 62))
    st = random.sample(range(64), t + 2)
    P = [s * 1024 + random.randrange(1024) for s in st[:t]]
    o0, o1 = st[t] * 1024, st[t + 1] * 1024
    S0, S1 = setup(P, o0), setup(P, o1)
    f = [random.randrange(65536) for _ in range(1024)]
    v = f[:]
    fft(v, o0, 10)
    cnt = 0
    a = at(v, P, o0, *S0)
    c1 = cnt
    for p, y in zip(P, a):
        n += 1
        bad += y != ev(f, p, 10)
    # hi of a polynomial of degree < 2,048 from its values on two cosets
    F = [random.randrange(65536) for _ in range(2048)]
    u = []
    for o in (o0, o1):
        g = [F[i] ^ mul(w(o >> 10), F[1024 + i]) for i in range(1024)]
        fft(g, o, 10)
        u.append(g)
    k = inv(w((o0 ^ o1) >> 10))
    for p, y0, y1 in zip(P, at(u[0], P, o0, *S0), at(u[1], P, o1, *S1)):
        n += 1
        bad += mul(k, y0 ^ y1) != ev(F[1024:], p, 10)
    print('trial', it + 1, 't', t, 'products', c1, 'direct', 1023 * t)
print('checks', n, 'failures', bad)
assert bad == 0
