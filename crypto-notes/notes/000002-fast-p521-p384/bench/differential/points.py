"""points.py BITS > FILE: 600 points whose y has an edge form, as raw bytes (x, y); x is a root of the cubic."""
import random, sys
bits = int(sys.argv[1])
p = 2**521 - 1 if bits == 521 else 2**384 - 2**128 - 2**96 + 2**32 - 1
b = 0x051953eb9618e1c9a1f929a21a0b68540eea2da725b99b315f3b8b489918ef109e156193951ec7e937b1652c0bd3bb1bf073573df883d2c34f1ef451fd46b503f00 if bits == 521 else 0xb3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef


def mul(u, v, c):  # modulo x^3 = 3x + c
    r = [0] * 5
    for i in range(3):
        for j in range(3): r[i + j] += u[i] * v[j]
    r[2] += 3 * r[4]; r[1] += c * r[4] + 3 * r[3]; r[0] += c * r[3]
    return [r[0] % p, r[1] % p, r[2] % p]


def power(u, e, c):
    r = [1, 0, 0]
    for k in bin(e)[2:]:
        r = mul(r, r, c)
        if k == '1': r = mul(r, u, c)
    return r


def trim(a):
    while a and a[-1] == 0: a.pop()
    return a


def gcd(a, d):
    a, d = trim(a[:]), trim(d[:])
    while d:
        i = pow(d[-1], -1, p)
        while len(a) >= len(d):
            q = a[-1] * i % p
            for k in range(len(d)): a[len(a) - len(d) + k] = (a[len(a) - len(d) + k] - q * d[k]) % p
            trim(a)
        a, d = d, a
    return a


def root(y):
    c = (y * y - b) % p; f = [-c % p, p - 3, 0, 1]
    h = power([0, 1, 0], p, c); h[1] = (h[1] - 1) % p
    g = gcd(f, h) if any(h) else f
    while len(g) == 4:
        h = power([random.randrange(p), 1, 0], (p - 1) // 2, c); h[0] = (h[0] - 1) % p
        t = gcd(f, h) if any(h) else f
        if len(t) == 2: g = t
    return -g[0] * pow(g[1], -1, p) % p if len(g) == 2 else None


def edgy():
    k = random.randrange(6)
    if k == 0: y = random.randrange(1, 300)
    elif k == 1: y = 2**random.randrange(bits) + random.randrange(-3, 4)
    elif k == 2:
        w = random.choice([24, 26, 29, 32, 48, 52, 58, 64]); y = 0
        for i in range(0, bits, w): y |= random.choice([0, 0, 1, 2**w - 1, 2**w - 1, 2**w - 2, 2**(w - 1), 2**(w - 1) - 1, random.getrandbits(w)]) << i
        y &= 2**bits - 1
    elif k == 3:
        y = i = 0
        while i < bits:
            r = random.randrange(1, 90); y |= random.randrange(2) * (2**r - 1) << i; i += r
        y &= 2**bits - 1
    elif k == 4: y = random.randrange(-20, 20) * pow(random.randrange(1, 20), -1, p)
    else: y = edgy() * pow(2, random.choice([-1, 1, -2, 2, -64, 64, -384, 384, -16, 16]), p)
    return (y if random.randrange(2) else -y) % p


size = (bits + 7) // 8
for seed in (1, 2, 3, 4):
    random.seed(bits + seed)
    n = 0
    while n < 150:
        y = edgy()
        x = root(y)
        if x is not None:
            assert (x**3 - 3 * x + b - y * y) % p == 0
            sys.stdout.buffer.write(x.to_bytes(size, 'big') + y.to_bytes(size, 'big'))
            n += 1
