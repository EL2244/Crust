#!/usr/bin/env python3
"""Numbers and small plays for proofs/graupel-release.md.

Run: python3 code/calc/graupel/release_trapdoor.py
Part 1 computes the constants of Lemmas D and 1 to 4. Part 2 checks the Fourier bound of Lemma 1 exactly on a ring of degree 2.
Part 3 plants a trapdoor and decodes, at the true modulus, widths and bounds, in the ring of the opening key with X of degree 16.
Part 4 writes a chosen value into the stream of a half and reads it back.
"""
import math
import random
from itertools import product

import numpy as np
from mpmath import mp, mpf, log, sqrt, exp, pi

mp.prec = 1400
PRIMES = [232798721, 234572801, 232207361, 231024641, 236346881, 236938241]
Q, N, P = math.prod(PRIMES), 15360, 769
lg = lambda x: float(log(mpf(x)) / log(2))
two = lambda x: mpf(2) ** mpf(str(x))


def below(name, x, bound):
    print(f"{name}: 2^{lg(x):.2f} < 2^{lg(bound):.2f}", "ok" if x < bound else "FAIL")


print("== Part 1: constants")
print(f"Q has {lg(Q):.2f} bits; each prime is 1 modulo 512 * 77:", all(p % (512 * 77) == 1 for p in PRIMES))
root_disc = 256 * mpf(7) ** (mpf(5) / 6) * mpf(11) ** (mpf(9) / 10)
print(f"root of the discriminant over 16: {float(root_disc / 16):.2f} < 701", "ok" if root_disc / 16 < 701 else "FAIL")
# The chain: 27 draws from a table for D_64, masses of 640 bits, cut at 1,920, weights 12^i.
S0, CUT, BITS, LEN = 64, 1920, 640, 27
g = lambda k: exp(-mpf(k) ** 2 / (2 * S0 * S0))
z_cut = 1 + 2 * sum(g(k) for k in range(1, CUT + 1))
z_all = z_cut + 2 * sum(g(k) for k in range(CUT + 1, 3 * CUT))
table = z_all / z_cut - 1 + 2 * CUT * two(-BITS) * z_all
sm = lambda s: 2 * sum(exp(-2 * pi ** 2 * s * s * k * k) for k in range(1, 6))
norms = [sqrt(sum(mpf(144) ** j for j in range(i + 1))) for i in range(LEN)]
joins = sum(sm(S0 * norms[i] / norms[i + 1]) for i in range(LEN - 1))
sigma = S0 * norms[-1]
print(f"sigma = 2^{lg(sigma):.3f}; least width of a join {float(S0 * norms[0] / norms[1]):.2f}; all joins 2^{lg(joins):.1f}")
below("excess of the table", table, two("-620.76"))
below("excess of one value, from that figure", (1 + two("-620.76")) ** LEN * exp(joins) - 1, two(-616))
tau = lambda b: b * exp((1 - mpf(b) ** 2) / 2)


def regularity(sig):
    s = Q / (2 * pi * sig)
    return 4 * ((64 * tau(4)) ** N + (64 * (2804 * s) ** 2 / Q) ** N)


below("Lemma 1 at 2^99", regularity(two(99)), two(-43000))
below("Lemma 1 at the chain's width", regularity(sigma), two(-43000))
drop = 1 - mpf(min(PRIMES)) / 2 ** 28
caps = 2 * 6 * N * drop ** 255
below("255 dropped reads in a row, in twelve streams", caps, two(-707))
delta = two(-43000) + 2 * N * two(-616) + two(-707)
below("one seed", delta, two("-601.09"))
below("all 2^256 seeds", two(256) * delta, two("-345.09"))
below("finite samplers and caps in hop 2", 4096 * 12 * 1024 * two(-400) + two(16 - 1000), two(-373))
below("the return to exact draws", 128 * 32 * 12 * 1024 * two(-400), two(-374))
below("the sum for epsilon_td", 2 * two("-345.09") + two(-373), two(-344))
below("the room under 2^-294", 128 * two(-381) + two(-373) + two(-374), two(-294))
below("the room under 2^-130.7", two("-130.71") + two(-374), two("-130.7"))
rmax = CUT * (12 ** LEN - 1) // 11
below("a coefficient of r", rmax, two("104.3"))
err = 42200 + 1232 * rmax * sqrt(N) * (42200 + sqrt(N))
below("the error in Lemma 3, against eta/2", err, mpf(Q // 3) / 2)
q, Q29 = 8380417, 935925761
below("Lemma D, step 1", mpf(42202) * q / Q, mpf(1) / 2)
below("Lemma D, step 3", mpf(42200 + 2 ** 27) * P ** 4 / Q, mpf(1) / 2)
print("Lemma D, residues:", 2 * 42200 < Q29, 2 ** 29 < P ** 4, 2 * 9380 * 284.2 < PRIMES[0])
below("Gamma in Game 5", mpf("207.4") * 479661 + two("13.5"), two(28))
below("Gamma after the ideal key generation", mpf("4.231") * 5280 ** 2 + 11900 + 28, two(28))
below("bytes of r_0 and r_1", 2 * N * 14, two(19))
print(f"a seed takes {2 * N * LEN} draws from the table, 2^{lg(2 * N * LEN):.1f}, on 2^{lg(2 * N * LEN * BITS // 8):.1f} bytes")
print(f"with a scan of the table for each draw: 2^{lg(2 * N * LEN * CUT * BITS):.1f} bit operations")
print("control, width 2^90: the bound of Lemma 1 is void:", regularity(two(90)) > 1)

print("== Part 2: Z[zeta_3] in the basis zeta, zeta^2, modulo 91 = 7 * 13")
M = 91
pts = np.array(list(product(range(M), repeat=2)), dtype=np.int64)
index = lambda y0, y1: (y0 % M) * M + y1 % M
# zeta * zeta = zeta^2, zeta * zeta^2 = 1 = -zeta - zeta^2, zeta^2 * zeta^2 = zeta. Rows of the matrix of the product by a:
times = lambda a: ((-a[1], a[1] - a[0]), (a[0] - a[1], -a[0]))
# y stands for the element of the dual with pairing <y, x>. It lies in the prime above (p, w) exactly if its pairing with the idempotent there is 0 modulo p.
places = [(p, w) for p in (7, 13) for w in range(2, p) if pow(w, 3, p) == 1]
support = []
for p, w in places:
    e = next(e for e in product(range(p), repeat=2) if (e[0] * w + e[1] * w * w) % p == 1 and (e[0] * w * w + e[1] * w) % p == 0)
    support.append((pts @ np.array(e)) % p != 0)
support = np.stack(support, axis=1)
y0, y1 = pts[:, 0], pts[:, 1]
for sig in (4.0, 12.0):
    s = M / (2 * math.pi * sig)
    line = np.array([sum(math.exp(-(y - k * M) ** 2 / (2 * s * s)) for k in range(-9, 10)) for y in range(M)])
    rho = line[y0] * line[y1]                       # rho(y + M Z^2)
    phi = rho / rho[0]
    bound = 0.0
    for keep in product((False, True), repeat=4):   # the ideal that is the product of the primes outside keep
        if any(keep):
            whole = rho[~(support & ~np.array(keep)).any(axis=1)].sum()
            bound += whole * (whole - 1) / math.prod(p for (p, _), k in zip(places, keep) if k)
    mass = np.array([sum(math.exp(-(y + k * M) ** 2 / (2 * sig * sig)) for k in range(-9, 10)) for y in range(M)])
    mass /= mass.sum()
    law = mass[y0] * mass[y1]
    f0 = np.fft.fft2(law.reshape(M, M))
    eps = dist = 0.0
    for a in pts:
        (m00, m01), (m10, m11) = times(a)
        eps += (phi * phi[index(m00 * y0 + m10 * y1, m01 * y0 + m11 * y1)])[1:].sum()
        img = np.bincount(index(m00 * y0 + m01 * y1, m10 * y0 + m11 * y1), weights=law, minlength=M * M)
        dist += np.abs(np.fft.ifft2(f0 * np.fft.fft2(img.reshape(M, M))).real - 1 / M ** 2).sum() / 2
    eps, dist = eps / len(pts), dist / len(pts)
    print(f"width {sig}: distance {dist:.3e} <= mean of eps {eps:.3e} <= sum over ideals {bound:.3e}", "ok" if dist <= eps <= bound else "FAIL")

print("== Part 3: plant and decode, X of degree 16")
D = 16
E7, E11 = [pow(3, b, 7) for b in range(6)], [pow(2, c, 11) for c in range(10)]
SLOT, COUNT = 40, 13 * 21 * 2 * D                    # bytes of a slot; slots of a product
OFF = 1 << (8 * SLOT - 1)
OFFS = int.from_bytes(OFF.to_bytes(SLOT, "little") * COUNT, "little")


def pack(w):
    parts = [bytearray(SLOT * COUNT), bytearray(SLOT * COUNT)]
    for k, x in enumerate(w):
        at = SLOT * ((E7[k // D // 10] * 21 + E11[k // D % 10]) * 2 * D + k % D)
        parts[x < 0][at:at + SLOT] = abs(x).to_bytes(SLOT, "little")
    return int.from_bytes(parts[0], "little") - int.from_bytes(parts[1], "little")


def mul(u, v):
    """Product in Z[X, zeta_7, zeta_11]/(X^16 + 1), on lists indexed by 16 (10 b + c) + i, by one product of integers."""
    raw, full = (pack(u) * pack(v) + OFFS).to_bytes(SLOT * COUNT, "little"), {}
    for k in range(COUNT):
        x = int.from_bytes(raw[SLOT * k:SLOT * k + SLOT], "little") - OFF
        i, a, b = k % (2 * D), k // (2 * D) // 21 % 7, k // (2 * D) % 21 % 11
        full[a, b, i % D] = full.get((a, b, i % D), 0) + (x if i < D else -x)
    at = lambda a, b, i: full.get((a, b, i), 0)
    return [at(a, b, i) - at(0, b, i) - at(a, 0, i) + at(0, 0, i) for a in E7 for b in E11 for i in range(D)]


rng = random.Random(1)
n = 60 * D
one = [int(k % D == 0) for k in range(n)]
u = [rng.randrange(-9, 10) for _ in range(n)]
print("the unit has 1 at X^0 of each component:", mul(one, u) == u)
G = Q // 3
centre = lambda x: (x + Q // 2) % Q - Q // 2


def decode(b0, b1, r1):
    y = [centre(x + w) for x, w in zip(b1, mul(r1, b0))]
    return [min((-1, 0, 1), key=lambda t: abs(centre(x + G * t))) for x in y]


def error(size):
    e = [rng.choice((-1, 1)) * (size // math.isqrt(n + 1) - 1) for _ in range(n)]
    assert sum(x * x for x in e) <= size * size
    return e


def play(key, size):
    c0 = [rng.randrange(Q) for _ in range(n)]
    r0, r1 = ([rng.choice((-1, 1)) * rmax for _ in range(n)] for _ in range(2))
    c1 = [(G * o - a - b) % Q for o, a, b in zip(one, r0, mul(c0, r1))]
    b0, b1 = ([(e - y) % Q for e, y in zip(error(size), mul(c, key))] for c in (c0, c1))
    return decode(b0, b1, r1) == key


tern = lambda: [rng.choice((-1, 0, 0, 1)) for _ in range(n)]
print("ternary keys, errors of norm 42,200, r at its largest size: decoded", sum(play(tern(), 42200) for _ in range(4)), "of 4")
print("control, errors of norm 2^62: decoded", sum(play(tern(), 2 ** 62) for _ in range(2)), "of 2")

print("== Part 4: a stream that decodes to a chosen half")


def uniform(words, p, count):
    out, i = [], 0
    while len(out) < count:
        x, run = 0, 0
        while run < 256:
            x, i = words[i] % 2 ** 28, i + 1
            if x < p:
                break
            run, x = run + 1, 0
        out.append(x)
    return out


def write(words, p, values):
    words, i = list(words), 0
    for v in values:
        run = 0
        while words[i] % 2 ** 28 >= p and run < 255:
            i, run = i + 1, run + 1
        words[i] = words[i] - words[i] % 2 ** 28 + v
        i += 1
    return words


p = PRIMES[3]
want = [rng.randrange(p) for _ in range(2000)]
plain = [rng.getrandbits(32) for _ in range(4000)]
stuck = plain[:50] + [2 ** 28 - 1] * 300 + plain[50:]
print("read back:", uniform(write(plain, p, want), p, 2000) == want, "; with 300 dropped reads in a row:", uniform(write(stuck, p, want), p, 2000) == want)
