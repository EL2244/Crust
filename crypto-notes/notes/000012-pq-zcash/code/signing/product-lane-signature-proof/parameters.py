# Parameters of the product lane and of the stand-alone proof, and a test of the hint lemma on all pairs.
# Probabilities are exact rationals where possible, and are printed as base-2 logarithms.
from fractions import Fraction as Fr
from math import comb, log2, ceil, prod

def lg(x):
    x = Fr(x)
    def lb(n): s = max(0, n.bit_length() - 60); return s + log2(n >> s)
    return lb(x.numerator) - lb(x.denominator)

def is_prime(n):   # Miller-Rabin with the first twelve primes as bases, exact below 3.1e23
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    if n in small: return True
    if n < 2 or any(n % p == 0 for p in small): return False
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in small:
        x = pow(a, d, n)
        if x != 1 and all(pow(x, 2**i, n) != n - 1 for i in range(s)): return False
    return True

print("-- constants")
# The prime factors of the orders of GF(2^n)*, which are needed to test that an element is a generator.
f64 = [3, 5, 17, 257, 641, 65537, 6700417]
for n, ps in ((64, f64), (128, f64 + [274177, 67280421310721]), (192, f64 + [3, 7, 13, 97, 193, 241, 673, 22253377, 18446744069414584321])):
    print("factors of 2^%d - 1:" % n, prod(ps) == 2**n - 1 and all(map(is_prime, ps)))
q = 8380417
print("q prime:", is_prime(q), "| q - 1 = 2^13*3*11*31:", 2**13 * 3 * 11 * 31 == q - 1, "| 10 primitive:",
      all(pow(10, (q - 1) // p, q) != 1 for p in (2, 3, 11, 31)), "| 1753^256 = -1:", pow(1753, 256, q) == q - 1)
def kmul(a, b):
    r = 0
    while b:
        if b & 1: r ^= a
        b >>= 1; a <<= 1
        if a >> 64: a ^= 1 << 64 | 0x1b
    return r
# y^2 + Xy + 1 is irreducible over K when the trace of 1/X^2, which equals the trace of 1/X, is 1.
x = (1 << 64 | 0x1b) >> 1; assert kmul(x, 2) == 1; trace = 0
for _ in range(64): trace ^= x; x = kmul(x, x)
print("y^2 + Xy + 1 irreducible:", trace == 1)

print("-- ring check: product constraints, coefficients with two encodings, ANDs for unique encodings, calls to hash the key (public; hidden)")
rows = {}
for name, k, l in (("65", 6, 5), ("87", 8, 7)):
    public = 64 + 256 * l + 448 + 256 * k + 512 * (2 if l + k // 2 > 8 else 1) + 256 * k
    hidden = 64 + 448 * (l + 1) + 256 * k + 256 * k * (6 * (l + 1) // 9 + 1)
    rows[name, "public"], rows[name, "hidden"] = public, hidden
    n = l + 1
    print(name, public, hidden, "| %.1f %.1f" % (256 * k * 8191 / q, 256 * k * n * 8191 / q), "|", 22 * 4 * k, 22 * 4 * k * n, "|", 23 * 4 * k // 8, 23 * 4 * k * n // 8)
print("bound on the exponent of a last constraint: %.2f" % log2(8 * 2**23 * 64 * q + (2**26 + 40) * q + 2**27 * q))
assert all((y < q) == (not (y >> 13 == 1023 and y & 8191)) for y in list(range(q - 20000, 2**23)) + list(range(0, 2**23, 4099)))

print("-- lane, with n_a = 2, at the shapes of Section H; the zone has room for", 2 * (256 - 97), "W-pads")
for name, kind, checks, nu in (("65", "public", 1, 10), ("87", "public", 1, 9), ("87", "public", 1, 10), ("87", "public", 1, 11), ("65", "public", 2, 10), ("87", "public", 2, 10), ("87", "public", 2, 11),
                               ("65", "hidden", 1, 11), ("87", "hidden", 1, 11), ("87", "hidden", 2, 11), ("87", "hidden", 2, 12)):
    e = (64 + checks * (rows[name, kind] - 64) - 1).bit_length()
    e1, e2 = max(0, e - nu - 2), min(e, nu + 2)
    elements, wpads = 5 * e + 10 + 8 * (4 + e1) + 6 * e2 + 9, 18 + 5 * e + 8 * (4 + e1) + 6 * e2
    free = 256 - (97 + (wpads + 1) // 2) + 64 - (99 - 4 * nu - 4)   # columns of I_p outside I_w; 13 are needed
    print(name, kind, "checks", checks, "e", e, "nu", nu, "| calls", 2 * e + 4 + 3 * (4 + e1) + 2 * e2 + 3, "bytes", 24 * elements, "W-pads", wpads, "t*", 99 - 4 * nu - 4, "free columns", free)

print("-- stand-alone proof")
pi64, pi42 = (Fr(-(-2**b // q), 2**b)**6 for b in (64, 42))
print("largest probability of a challenge in E: %.3f %.3f" % (lg(pi64), lg(pi42)))
pads = 1 + 4 * (8 * 2 + 11 * 3 + 3 + 1) + (15 * 2 + 3) + sum(2 * n + 3 for n in range(1, 17)) + 13 * 5
messages = 1 + 4 * (8 * 2 + 11 * 3 + 2 + 1) + (15 * 2 + 2) + sum(2 * n + 2 for n in range(1, 17)) + 13 * 5 + 64 + 6 * 2 + 2
print("pads in F", pads, "| messages in F", messages)
grind = [9] + 4 * ([5] * 8 + [6] * 10 + [8, 5]) + [5] * 14 + [6, 6, 3, 5] + [5] * sum(n + 1 for n in range(1, 17)) + [7] * 13 + [11] + [5] * 7
def nonce_bytes(g):   # mean length of the least nonce, at seven bits to a byte
    return 1 + sum((1 - 2.0**-g)**(128**i) for i in (1, 2, 3))
for name, k, l, tau in (("65", 6, 5, 49), ("87", 8, 7, 60)):
    perms = (32 + 320 * k) // 136 + 1 + 1 + (64 + 128 * k) // 136 + 1 + 1
    nl = 40 * k + 80 * l + 84 * k + 16 * k + 8 + 46 + 3
    nw = nl + 4 + (150 * perms - 8) + (15 * tau - 8) + 16   # M, the segments' outputs but mu, the sampler but its first state, carries
    R = (nw + 192 + 127) // 128
    d = [Fr(1)] + [Fr(0)] * 63   # distribution of the number of skipped bytes, up to 63
    for e in range(tau):
        s, acc, new = Fr(tau - 1 - e, 256), Fr(0), []
        for u in range(64): acc = acc * s + d[u]; new.append(acc * (1 - s))
        d = new
    print(name, "permutations", perms, "segments", 6 * perms, "n_l", nl, "bits of linear words", 64 * nl, "n_w", nw, "R", R, "masks", 128 * R - nw,
          "sampler constraints", 402 * tau + 504, "64 skips %.1f" % lg(1 - sum(d)))
    print("  after grinding: (r_E, s_E) %.1f, round over E %.1f, beta %.1f" % (lg((254 + k) * pi64 / 8), lg(2 * pi42), lg(3 * pi42)))
    for t, dd in ((14, 13), (16, 12), (12, 15)):
        kappa, w, n, rho = 128 + t + 1 + 12 + (2 * pads + 2 + R - 1) // R, R + 2, t << dd, 2
        def pin(rho): return Fr(w, 2**64)**rho * Fr(comb(n, kappa + 2 * rho - 1), comb(kappa + 2 * rho - 3, kappa + rho - 1))
        while pin(rho) > Fr(1, 2**132): rho += 1
        A = kappa + 3 * (rho - 1); last = Fr(A - 1, n)**t; g = ceil(132 + lg(last))
        fixed = 96 + 8 * (kappa + rho - 1) + 16 * (messages + kappa) + 376 + t * (8 * (R + 3) + 32 * dd)
        nonces = sum(map(nonce_bytes, grind + [g])); chain = 1 + -(-(R + 3 - 12) // 8)
        print("  t, d", t, dd, "| kappa", kappa, "rho", rho, "A*", A, "g_q", g, "| seed %.1f, step 9 %.1f, bits an opening %.1f" % (lg(pin(rho)), lg(last) - g, -lg(last) / t),
              "| bytes %d + %.0f for %d nonces = %.0f" % (fixed, nonces, len(grind) + 1, fixed + nonces), "| calls for the tree: verifier", t * (chain + dd) + t // 2, "prover", n * (chain + 1))
print("rounds in F after grinding:", ", ".join("%d/2^128 with %d bits: %.1f" % (a, g, log2(a) - 128 - g) for a, g in ((19, 9), (2, 5), (3, 6), (3, 8), (2, 6), (4, 6), (5, 7), (128, 11), (1, 5))))
print("bias of 108 coordinates reduced from 64 bits: %.1f" % lg(108 * Fr((2**64 % q) * (q - 2**64 % q), q * 2**64)))

print("-- queries at which the bounds of Lemma 7 reach 1")
def solve(f):
    lo, hi = 0, 200
    for _ in range(80):
        m = (lo + hi) / 2
        lo, hi = (lo, m) if f(2**m) > 1 else (m, hi)
    return lo
for e in (128, 132):
    print("round error 2^-%d: classical %.1f, quantum %.1f" % (e, solve(lambda Q: Q * 2.**-e + Q * Q / 2.**257), solve(lambda Q: 10 * Q * Q * (2.**-e + Q / 2.**256))))

print("-- hint lemma, on all pairs (r, h)")
g = (q - 1) // 32
def use_hint(h, r):
    r0 = r % (2 * g)
    if r0 > g: r0 -= 2 * g
    if r - r0 == q - 1: r1 = 0; r0 -= 1
    else: r1 = (r - r0) // (2 * g)
    return r1 if h == 0 else (r1 + 1) % 16 if r0 > 0 else (r1 - 1) % 16
inv16, bad, exceptions = pow(16, -1, q), 0, []
for E in range(-q + 1, q + 1):
    r, h, eps = E * inv16 % q, int(abs(E) > 16 * g), -(-E // 16)
    bad += use_hint(h, r) != -E % 16
    if not -2 * g < eps <= 2 * g or int(not -g < eps <= g) != h: exceptions.append((r, h))
print("mismatches", bad, "| exceptions", exceptions, "| (0, 1), (q - 2 gamma, 1), (q - gamma, 0):", sorted(exceptions) == [(0, 1), (q - 2 * g, 1), (q - g, 0)])
