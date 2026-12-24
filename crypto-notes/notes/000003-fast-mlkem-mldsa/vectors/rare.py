#!/usr/bin/env python3
"""rare.py > rare_dsa.txt: finds inputs for two rare cases of ML-DSA by counting, and computes their outputs after FIPS 204 (some minutes)."""
from hashlib import shake_128, shake_256
from itertools import count

Q = 8380417
SETS = {44: (4, 4, 2, 39, 17, 88, 80, 32), 65: (6, 5, 4, 49, 19, 32, 55, 48), 87: (8, 7, 2, 60, 19, 32, 75, 64)}
H = lambda data, n: shake_256(data).digest(n)
number = lambda x, n: x.to_bytes(n, 'little')
pack = lambda f, bits: number(sum(x << bits * i for i, x in enumerate(f)), 32 * bits)
unpack = lambda b, bits: [int.from_bytes(b, 'little') >> bits * i & (1 << bits) - 1 for i in range(256)]
centred = lambda x, m=Q: (x + (m - 1) // 2) % m - (m - 1) // 2
wide = lambda f: int.from_bytes(b''.join(number(x % Q, 8) for x in f), 'little')  # f at X = 2^64


def dot(fs, gs):
    """The sum of the products modulo X^256 + 1, of polynomials given by wide."""
    b = number(sum(f * g for f, g in zip(fs, gs)), 4096)
    c = [int.from_bytes(b[i:i + 8], 'little') for i in range(0, 4096, 8)]
    return [(c[i] - c[i + 256]) % Q for i in range(256)]


def entry(seed):  # Algorithms 30 and 42
    b = shake_128(seed).digest(1680)
    w = [x for i in range(0, 1680, 3) if (x := int.from_bytes(b[i:i + 3], 'little') & 0x7fffff) < Q][:256]
    m, n = 256, 1
    while n < 256:
        for start in range(0, 256, 2 * n):
            m -= 1
            z = -pow(1753, int(f'{m:08b}'[::-1], 2), Q)
            for j in range(start, start + n):
                w[j], w[j + n] = (w[j] + w[j + n]) % Q, z * (w[j] - w[j + n]) % Q
        n *= 2
    return wide(x * pow(256, -1, Q) for x in w)


def short(seed, eta, size=544):  # Algorithm 31 on size bytes
    halves = (x for b in H(seed, size) for x in (b & 15, b >> 4))
    return [2 - x % 5 if eta == 2 else 4 - x for x in halves if x < (15 if eta == 2 else 9)][:256]


def split(r, g):  # Algorithm 36
    low = centred(r, 2 * g)
    return (0, low - 1) if r - low == Q - 1 else ((r - low) // (2 * g), low)


def ball(c, tau):  # Algorithm 29
    b, f = iter(H(c, 544)), [0] * 256
    signs = int.from_bytes(bytes(next(b) for _ in range(8)), 'little')
    for i in range(256 - tau, 256):
        j = next(x for x in b if x <= i)
        f[i], f[j] = f[j], 1 - 2 * (signs >> i + tau - 256 & 1)
    return f


class Key:
    def __init__(self, name, seed):  # Algorithm 6
        k, l, eta, *_ = self.set = SETS[name]
        h = H(seed + bytes([k, l]), 128)
        rho, self.K = h[:32], h[96:]
        self.A = [[entry(rho + bytes([j, i])) for j in range(l)] for i in range(k)]
        s = [short(h[32:96] + number(i, 2), eta) for i in range(l + k)]
        self.s1, self.s2 = list(map(wide, s[:l])), list(map(wide, s[l:]))
        t = [dot(row + [e], self.s1 + [1]) for row, e in zip(self.A, self.s2)]
        t0 = [[centred(x, 8192) for x in f] for f in t]
        self.t0 = list(map(wide, t0))
        self.pk = rho + b''.join(pack([x - y >> 13 for x, y in zip(f, g)], 10) for f, g in zip(t, t0))
        self.tr = H(self.pk, 64)
        self.sk = rho + self.K + self.tr + b''.join(pack([eta - x for x in f], eta // 2 + 2) for f in s) + \
            b''.join(pack([4096 - x for x in f], 13) for f in t0)

    def sign(self, message):
        """Algorithm 7 with an empty context and rnd = 0; also the numbers of hints of the attempts that reach them."""
        k, l, eta, tau, bits, part, omega, size = self.set
        g, seen = (Q - 1) // part, []
        mu = H(self.tr + bytes(2) + message, 64)
        seed = H(self.K + bytes(32) + mu, 64)
        for kappa in count(0, l):
            y = [[2 ** bits - x for x in unpack(H(seed + number(kappa + j, 2), 32 * (bits + 1)), bits + 1)] for j in range(l)]
            w = [dot(row, map(wide, y)) for row in self.A]
            tilde = H(mu + b''.join(pack([split(x, g)[0] for x in f], 6 if part == 88 else 4) for f in w), size)
            c = [wide(ball(tilde, tau))]
            z = [[a + centred(b) for a, b in zip(f, dot(c, [s]))] for f, s in zip(y, self.s1)]
            if max(abs(x) for f in z for x in f) >= 2 ** bits - tau * eta:
                continue
            r = [[(a - b) % Q for a, b in zip(f, dot(c, [s]))] for f, s in zip(w, self.s2)]
            if max(abs(split(x, g)[1]) for f in r for x in f) >= g - tau * eta:
                continue
            ct = [dot(c, [t]) for t in self.t0]
            hints = [[i for i in range(256) if split(f[i], g)[0] != split((f[i] + e[i]) % Q, g)[0]] for f, e in zip(r, ct)]
            seen.append(sum(map(len, hints)))
            if max(abs(centred(x)) for f in ct for x in f) < g and seen[-1] <= omega:
                ends = [sum(map(len, hints[:i + 1])) for i in range(k)]
                return seen, tilde + b''.join(pack([2 ** bits - x for x in f], bits + 1) for f in z) + \
                    bytes(sum(hints, [])).ljust(omega, b'\0') + bytes(ends)


def late(n):
    """The entries of s, for ML-DSA-65 and the seed n, that two blocks do not fill."""
    h = H(number(n, 32) + bytes([6, 5]), 96)[32:]
    return [i for i in range(11) if len(short(h + number(i, 2), 4, 272)) < 256]


if __name__ == '__main__':
    seeds = (n for n in count() if late(n))  # the first two, and the first for s1
    for n in next(seeds), next(seeds), next(n for n in seeds if min(late(n)) < 5):
        key = Key(65, number(n, 32))
        print('dsa-keygen', 65, number(n, 32).hex(), key.pk.hex(), key.sk.hex())
    for name in SETS:
        key = Key(name, number(7, 32))
        wanted = {key.set[6], key.set[6] + 1}
        for n in count():
            seen, signature = key.sign(number(n, 4))
            if wanted & set(seen):
                print('dsa-sign', name, 1, 'seed', number(7, 32).hex(), key.pk.hex(), 'pure', number(n, 4).hex(), '-', '00' * 32, signature.hex())
                wanted -= set(seen)
            if not wanted:
                break
