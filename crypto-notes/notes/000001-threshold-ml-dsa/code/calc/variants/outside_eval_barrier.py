"""What a false evaluator reads, for section 3 of proofs/outside-evaluator.md.

Run:  python3 outside_eval_barrier.py

Each attack runs on our own forms at 17 of 25, with all signers honest, on shares, pads, noise and rounding at the printed sizes.
It runs twice. With the test on bytes (an ML-DSA-87 signature of an honest evaluator on inputs and digests) it must fail, and
with this test dropped it must give the key. Evaluation is ideal: an output is a fresh encryption of the value in the clear.
Part 1: the generic signer, in dimension 4. Part 2: the opening of v in Graupel, in the ring of the opening key.
Part 3: verdicts of checked openings and of a lock, in dimension 8. Part 4: counts. OpenSSL is the stock verifier.
"""
import hashlib
import random
import sys
from itertools import combinations
from math import ceil, cosh, erfc, exp, factorial, gcd, log2, prod, sqrt

import numpy as np
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA87PrivateKey
from sympy import nextprime

import _dispersed as D
import _fips204 as F

N, T, L, q = 25, 17, 26473, F.Q
S = list(range(1, T + 1))
failed = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        failed.append(name)


def H(*a, n=64): return hashlib.shake_256(repr(a).encode()).digest(n)
def rng(*a): return random.Random(H(*a))
def dot(a, b): return sum(x * y for x, y in zip(a, b))
def centre(x, m): return (x + m // 2) % m - m // 2
def weight(i, m): return prod(j for j in S if j != i) * pow(prod(j - i for j in S if j != i), -1, m) % m


def deal(key, m, r):
    low = [[r.randrange(m) for _ in key] for _ in range(T - 1)]
    return {i: [(x + sum(c[d] * i ** (e + 1) for e, c in enumerate(low))) % m for d, x in enumerate(key)] for i in S}


def pads(pair, i, m, n, *label):
    """Party i's pad: n values modulo m that cancel in the sum over S."""
    size, out = (m.bit_length() + 71) // 8, [0] * n
    for j in S:
        if j != i:
            raw = H(pair[min(i, j), max(i, j)], label, n=size * n)
            sign = 1 if i < j else -1
            out = [x + sign * int.from_bytes(raw[k * size:(k + 1) * size], "little") for k, x in enumerate(out)]
    return [x % m for x in out]


class Voucher:
    """An honest evaluator's key. It signs only strings on what the honest evaluation gave."""
    def __init__(s): s.sk = MLDSA87PrivateKey.generate(); s.vk = s.sk.public_key()
    def sign(s, *string): return s.sk.sign(H(*string))

    def passes(s, sig, *string):
        try:
            s.vk.verify(sig, H(*string))
            return True
        except Exception:
            return False


def signing_key(seed):
    pk, sk = D.keygen(seed)
    return pk, sk, [int(x) for x in F.centre(F.intt(sk[2])).flat]


def forges(pk, sk, s1):
    """A signature on a message that nobody approved, from pk and s1."""
    if max(map(abs, s1)) > 4:
        return False
    s1, A = np.array(s1).reshape(F.L, 256), sk[0]      # A follows from pk
    bits = np.unpackbits(np.frombuffer(pk[32:], np.uint8), bitorder="little").reshape(-1, 10).astype(np.int64)
    t1 = (bits @ (1 << np.arange(10))).reshape(F.K, 256)
    rest = F.centre(F.intt(F.mat(A, F.ntt(s1))) - (t1 << F.D))
    msg = b"never approved"
    return D.verify(pk, msg, D.sign((A, bytes(32), F.ntt(s1), F.ntt(0 * rest), F.ntt(rest)), F.message_rep(pk, msg), bytes(32)))


# ---- 1. The generic signer ----
class Generic:
    def __init__(w, form, seed):
        w.form, r, bound, fact = form, rng("generic", seed), 2 ** 20, factorial(N)
        lam, w.unit, w.err = (1, 1, 1) if form == "named" else ((2 * N) ** N, fact, fact ** 2)
        w.bound, w.flood = bound, 2 ** 192 * N * L * lam * bound
        w.step = 1 if form == "long" else 2 * w.flood
        w.P = int(nextprime(4 * (w.err * bound + N * lam * w.flood * (1 if form == "long" else 2)) + 2))
        w.pk, w.sk, w.s1 = signing_key(r.randbytes(32))
        w.bits = [(4 - x) >> t & 1 for x in w.s1 for t in range(4)]
        w.key, w.master, w.name = [r.randrange(w.P) for _ in range(3)] + [1], r.randbytes(32), r.randbytes(64)
        w.share, w.zero = deal(w.key, w.P, r), deal([0] * 4, w.P, r)
        w.pair = {(i, j): r.randbytes(32) for i in S for j in S if i < j}
        w.coins, w.voucher = {i: r.randbytes(32) for i in S}, Voucher()

    def enc(w, x, bound, r):
        a = [r.randrange(w.P) for _ in range(3)]
        return a + [(x + w.err * r.randint(-bound, bound) - dot(a, w.key)) % w.P]

    def column(w, n, t):
        """Column t of the last block of the public ciphertext of bit n of s1: it decrypts to the bit times 2^t."""
        return w.enc(w.bits[n] << t, 19, rng("column", w.name, n, t))

    def evaluate(w, mu):
        sig, r = D.sign(w.sk, mu, H(w.master, mu, n=32)), rng("evaluate", w.name, mu)
        cts = [w.enc((w.P + 1) // 2 * (sig[n >> 3] >> (n & 7) & 1 if n < L - 1 else 0), w.bound // 2, r) for n in range(L)]
        return cts, w.voucher.sign("evaluated", w.name, mu, H(cts))

    def partial(w, i, msg, cts, sig, tested):
        mu, h, P = F.message_rep(w.pk, msg), H(cts), w.P
        if tested and not w.voucher.passes(sig, "evaluated", w.name, mu, h):
            return None
        r, k = rng(w.coins[i], i, msg, h), w.share[i]
        if w.form == "named":
            lam = weight(i, P)
            out = [(lam * dot(c, k) + m + r.randint(-w.flood, w.flood)) % P for c, m in zip(cts, pads(w.pair, i, P, L, msg, h))]
        else:
            g, back = rng("G", msg, h), pow(w.unit, -1, P) if w.form == "short" else 1
            mask = [dot([g.randrange(P) for _ in range(4)], w.zero[i]) for _ in cts] if w.form == "short" else [0] * L
            out = [(dot(c, k) + m + w.unit * r.randint(-w.flood, w.flood)) * back % P for c, m in zip(cts, mask)]
        return [(x + w.step // 2) // w.step * w.step for x in out]

    def combine(w, answers):
        c = {i: 1 if w.form == "named" else weight(i, w.P) * (w.unit if w.form == "short" else 1) for i in S}
        sums = [sum(c[i] * answers[i][n] for i in S) % w.P for n in range(L)]
        bits = [int(w.P < 4 * x < 3 * w.P) for x in sums]
        sig = bytes(sum(b << t for t, b in enumerate(bits[n:n + 8])) for n in range(0, L - 1, 8))
        return sig, [centre(x - b * ((w.P + 1) // 2), w.P) for x, b in zip(sums, bits)]

    def attack(w, tested):
        msg = b"approved"
        cts, sig = w.evaluate(F.message_rep(w.pk, msg))
        cts = [list(c) for c in cts]
        add = lambda n, v: cts.__setitem__(n, [(x + y) % w.P for x, y in zip(cts[n], v)])
        if w.form == "named":      # 50 B_sm, less half of it
            R = 50 * w.flood
            for n in range(len(w.bits)):
                for t in range(R.bit_length()):
                    if R >> t & 1:
                        add(n, w.column(n, t))
                add(n, [0, 0, 0, -(R // 2)])
        else:      # 80 bits in a position, under N!
            for n in range(len(w.bits)):
                add(n // 80, w.column(n, n % 80))
        answers = {i: w.partial(i, msg, cts, sig, tested) for i in S}
        if None in answers.values():
            return None
        out, rest = w.combine(answers)
        if w.form == "named":
            bits = [int(x > 0) for x in rest[:len(w.bits)]]
        else:
            bits = [rest[n // 80] % w.unit >> n % 80 & 1 for n in range(len(w.bits))]
        s1 = [4 - sum(b << t for t, b in enumerate(bits[n:n + 4])) for n in range(0, len(bits), 4)]
        return D.verify(w.pk, msg, out), s1 == w.s1, forges(w.pk, w.sk, s1)


print("1. The generic signer: one request, no corrupt signer")
for form in ("long", "short", "named"):
    w = Generic(form, 1)
    print(f"   {form}: P/B' has {ceil(log2(w.P / w.bound))} bits")
    if form == "named":
        cts, sig = w.evaluate(F.message_rep(w.pk, b"approved"))
        out, rest = w.combine({i: w.partial(i, b"approved", cts, sig, True) for i in S})
        check("an honest run under the test signs", D.verify(w.pk, b"approved", out))
        spread = sqrt(sum((x / w.flood) ** 2 for x in rest) / L)
        print(f"   noise of the sum {spread:.2f} B_sm, margin {w.P / 4 / w.flood:.0f} B_sm")
        check("noise 3.4 B_sm, margin 50 B_sm", round(spread, 1) == 3.4 and round(w.P / 4 / w.flood) == 50)
    check(f"{form}: the signature is valid, s1 shows and a forgery passes", w.attack(False) == (True, True, True))
    check(f"{form}: under the test all signers refuse", w.attack(True) is None)
check("501, 502 and 219 bits are the printed ratios", [ceil(log2(x.P / x.bound) - 1e-9) for x in (Generic(f, 2) for f in ("long", "short", "named"))] == [501, 502, 219])


def shared(s):
    """The bits of the gcd of the N! lambda_i. For each prime, take the least power over the set."""
    total = 0
    for p, power in VALUE.items():
        whole = sum(power[j] for j in s)
        total += log2(p) * min(FACT[p] + whole - power[i] - sum(power[abs(j - i)] for j in s if j != i) for i in s)
    return total


VALUE = {p: [0] + [next(e for e in range(9) if j % p ** (e + 1)) for j in range(1, N + 1)] for p in (2, 3, 5, 7, 11, 13, 17, 19, 23)}
FACT = {p: sum(v) for p, v in VALUE.items()}
worst = [1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 15, 16, 20, 22, 24, 25]
check("the count by primes agrees with the gcd", abs(shared(worst) - log2(gcd(*(factorial(N) * prod(j for j in worst if j != i) // prod(j - i for j in worst if j != i) for i in worst)))) < 1e-6)
pairs = {p: np.array([[v[abs(j - i)] for j in range(1, N + 1)] for i in range(1, N + 1)], np.int16) for p, v in VALUE.items()}
member = np.ones((1081575, N), np.int16)
for n, out in enumerate(combinations(range(N), N - T)):
    member[n, out] = 0
bits = sum(log2(p) * np.where(member == 1, FACT[p] + (member @ np.array(v[1:], np.int16))[:, None] - np.array(v[1:], np.int16) - member @ pairs[p], 999).min(1) for p, v in VALUE.items())
print(f"   N! has {log2(factorial(N)):.1f} bits; over all {len(bits):,} sets of 17 among 25 the least gcd of the N! lambda_i has {bits.min():.1f} bits")
check("83 bits for the set 1 to 17, and 55 or more for each set", int(shared(S)) == 83 and int(bits.min()) == 55 and abs(bits.min() - shared(worst)) < 1e-6)
del member, bits

# ---- 2. Graupel: the opening of v, at full size ----
PRIMES = [232798721, 234572801, 232207361, 231024641, 236346881, 236938241]
P, Q = 769, prod(PRIMES)
P4, MV, SIGMA = P ** 4, 2 ** 8 * 769 ** 4, 2.00172
col = np.array(PRIMES, np.int64).reshape(6, 1, 1, 1)
CRT = [Q // p * pow(Q // p, -1, p) for p in PRIMES]
TWIST = np.exp(1j * np.pi * np.arange(256) / 256)
# An element lies in an array [prime, power of zeta_7, power of zeta_11, power of X], and is reduced when the powers 0 are empty.


def reduced(a):
    a = a - a[:, :1]
    return (a - a[:, :, :1]) % col


def residues(x): return np.array([x % p for p in PRIMES], np.int64).reshape(6, 1, 1, 1)
def shift(a, t): return np.concatenate((a[..., t:], -a[..., :t]), -1)      # times X^-t


def times_short(a, s):
    """The product with a short element, by transforms in floating point, which are exact at these sizes."""
    fa, fs, out = np.fft.fft(a * TWIST), np.fft.fft(s * TWIST), 0
    for e in range(1, 7):
        for f in range(1, 11):
            out = out + np.roll(fa, (e, f), (1, 2)) * fs[e, f]
    return reduced(np.rint((np.fft.ifft(out) / TWIST).real).astype(np.int64))


def pairing(a, at=(1, 1)):
    """The array whose inner product with y is the coefficient of a y at X^0 and these powers of zeta_7 and zeta_11. Value 0 has (1, 1)."""
    a = np.concatenate((a[..., :1], -a[..., :0:-1]), -1)
    for axis, r, e in ((1, 7, at[0]), (2, 11, at[1])):
        a = np.take(a, (e - np.arange(r)) % r, axis) - np.take(a, -np.arange(r) % r, axis)
    return a % col


def value0(phi, y): return sum(int(x) * c for x, c in zip((phi * y % col).sum((1, 2, 3)), CRT)) % Q
def noisy(y, m, sigma, r): return (y * m * 2 ** 55 // Q + int(r.gauss(0, sigma) * 2 ** 55) + 2 ** 54 >> 55) % m


class Graupel:
    def __init__(w, seed):
        g, r = np.random.default_rng(seed), rng("graupel", seed)
        w.pk, w.sk, w.s1 = signing_key(r.randbytes(32))
        inner = np.zeros((7, 11, 256), np.int64)
        inner[1:, 1:] = 1
        uniform = lambda: np.stack([g.integers(0, p, (7, 11, 256)) * inner for p in PRIMES])
        w.ok = g.choice([-1, 0, 0, 1], (7, 11, 256)) * inner
        low = [uniform() for _ in range(T - 1)]
        w.share = {}
        for i in S:
            x = 0
            for c in low[::-1]:
                x = (x + c) * i % col
            w.share[i] = (x + w.ok) % col
        payload = np.zeros((7, 11, 256), np.int64)
        for j in range(5):
            payload[1, 2 ** j % 11] = w.s1[256 * j:256 * j + 256]
        half = uniform()
        error = np.rint(g.normal(0, 4.53, (7, 11, 256))).astype(np.int64) * inner
        w.row = ((payload * residues((Q + q // 2) // q) + error - times_short(half, w.ok)) % col, half)
        w.pair = {(i, j): r.randbytes(32) for i in S for j in S if i < j}
        w.coins, w.voucher, w.uniform = {i: r.randbytes(32) for i in S}, Voucher(), uniform

    def true_value(w, j):
        """An honest answer for attempt j. Only value 0 of the first half is filled in."""
        v, half = rng("v", j).randrange(P4), w.uniform()
        first = np.zeros_like(half)
        first[:, 1:2, 1:2, :1] = residues((Q * v + P4 // 2) // P4 - value0(pairing(half), w.ok % col))
        return v, (first, half), w.voucher.sign("value", j, digest((first, half)))

    def r2(w, i, j, ct, phi, h, sig, tested, at):
        if not (0 < at[0] < 7 and 0 < at[1] < 11) or tested and not w.voucher.passes(sig, "value", j, h):
            return None
        y = weight(i, Q) * value0(phi, w.share[i]) + (sum(int(x) * c for x, c in zip(ct[0][:, at[0], at[1], 0], CRT)) if i == S[0] else 0)
        return (noisy(y % Q, MV, SIGMA, rng(w.coins[i], j, at, h)) + pads(w.pair, i, MV, 1, j, at, h)[0]) % MV

    def opened(w, j, ct, sig, tested, at=(1, 1)):
        phi, h = pairing(ct[1], at), digest(ct)      # each signer forms these from the same bytes
        sent = [w.r2(i, j, ct, phi, h, sig, tested, at) for i in S]
        return None if None in sent else sum(sent) % MV

    def chosen(w, j, t, count):
        """The signing-key row times an integer element that brings sum 9^e s1[j][t + e] to value 0."""
        out = []
        for half in w.row:
            x = sum(shift(half, t + e) * 9 ** e % col for e in range(count))
            if j:
                x = -sum(np.roll(x, m, 2) for m in range(1, 11 - 2 ** j % 11 + 1))
            out.append(reduced(x))
        return tuple(out)

    def attack(w, tested):
        s1, runs = [], 0
        for j in range(5):
            for t in range(0, 256, 7):
                count, runs = min(7, 256 - t), runs + 1
                x = w.opened(runs, w.chosen(j, t, count), tested and w.true_value(runs)[2], tested)      # the true voucher of this attempt
                if x is None:
                    return None
                s1 += nines(x, count)
        return runs, s1 == w.s1, forges(w.pk, w.sk, s1)

    def attack_checked(w, tested):
        """Rounds 2 and 3 of the checked form open v and two ciphertexts at 21 components each, before the check of round 4."""
        s1 = [[] for _ in range(5)]
        for run in range(12):      # two ciphertexts an attempt; components 10 b + c lie at the powers 3^b and 2^c
            sig = tested and w.true_value(("keys", run))[2]
            ct = tuple(reduced(sum(np.roll(shift(half, 21 * run + 7 * b + e), 3 ** b % 7 - 1, 1) * 9 ** e % col for b in range(3) for e in range(7))) for half in w.row)
            for b in range(3):
                for c in range(5):
                    x = w.opened(("keys", run), ct, sig, tested, (3 ** b % 7, 2 ** c % 11))
                    if x is None:
                        return None
                    s1[c] += nines(x, 7)
        s1 = [x for j in range(5) for x in s1[j] + nines(w.opened(j, w.chosen(j, 252, 4), tested and w.true_value(j)[2], tested), 4)]
        return s1 == w.s1, forges(w.pk, w.sk, s1)


def nines(x, count):
    x = centre((x * q + MV // 2) // MV, q) + 9 ** count // 2
    return [x // 9 ** e % 9 - 4 for e in range(count)]


def digest(ct): return hashlib.sha3_512(ct[0].tobytes() + ct[1].tobytes()).digest()


print("\n2. Graupel: a chosen ciphertext of v, degree 15,360, no corrupt signer")
w = Graupel(1)
a = w.uniform()
check("the pairing gives value 0 of the product", value0(pairing(a), w.ok % col) == sum(int(x) * c for x, c in zip(times_short(a, w.ok)[:, 1, 1, 0], CRT)) % Q)
v, ct, sig = w.true_value(7)
check("an honest answer under the test opens v", (w.opened(7, ct, sig, True) + 128 >> 8) % P4 == v)
got = w.attack(False)
print(f"   attempts: {got[0]}, at seven coefficients each and polynomial by polynomial")
check("185 attempts give s1 and a forgery passes", got == (185, True, True))
check("under the test all signers refuse", w.attack(True) is None)
check("checked form: six attempts give s1 before the first check, and a forgery passes", w.attack_checked(False) == (True, True))
check("checked form: under the test all signers refuse", w.attack_checked(True) is None)

# ---- 3. Verdicts ----
DIM = 8


class Lwe:
    """Ciphertexts are vectors modulo Q under a ternary key, shared among 17. row[n] stands for one coefficient of the signing-key row."""
    def __init__(w, seed):
        w.r = r = rng("lwe", seed)
        w.pk, w.sk, w.s1 = signing_key(r.randbytes(32))
        w.ok = [r.choice((-1, 0, 0, 1)) for _ in range(DIM)]
        w.share = {i: [x * weight(i, Q) % Q for x in s] for i, s in deal(w.ok, Q, r).items()}
        w.pair = {(i, j): r.randbytes(32) for i in S for j in S if i < j}
        w.voucher, w.run = Voucher(), 0
        w.row = [w.enc((Q + q // 2) // q * x, 4.53) for x in w.s1]
        w.strand = [w.enc(Q * (40 * x % P4) // P4, Q / 2 ** 104.3) for x in w.s1[:64]]      # 40 s / P^4, as strands on a public nonce give it
        w.g = [r.choice((-1, 0, 0, 1)) for _ in range(16)]
        w.gsw = [[[w.enc(x * k << 28 * d, 4.53) for d in range(6)] for k in [1] + w.ok] for x in w.g]

    def enc(w, x, sigma):
        a = [w.r.randrange(Q) for _ in range(DIM)]
        return [(x + round(w.r.gauss(0, sigma)) - dot(a, w.ok)) % Q] + a

    def sh(w, i, c): return (dot(c[1:], w.share[i]) + (c[0] if i == S[0] else 0)) % Q

    def open(w, values, m, sigma, h):
        """All signers send noisy padded shares, and the sum comes back."""
        sent = [[(noisy(y, m, sigma, w.r) + p) % m for y, p in zip(values(i), pads(w.pair, i, m, len(values(i)), w.run, h))] for i in S]
        return [sum(x) % m for x in zip(*sent)]

    def checked(w, change, tested):
        """Rounds 2 to 4 of the checked form. It gives the verdict, which is all that the attack reads."""
        w.run += 1
        v, alpha = w.r.randrange(P4), [w.r.randrange(-9000, 9000) for _ in range(21)]
        cts = [w.enc(Q * (x % P4) // P4, Q / 2 ** 89) for x in [v] + alpha + [x * v for x in alpha]]
        sig = w.voucher.sign("value", w.run, H(cts)) if tested else b""
        cts[0] = change(cts[0])
        if tested and not w.voucher.passes(sig, "value", w.run, H(cts)):
            return False
        held = {i: [w.sh(i, c) for c in cts] for i in S}
        sums = [(x + 128 >> 8) % P4 for x in w.open(held.get, MV, SIGMA, H(cts))]
        return all((x * sums[0] - y) % P4 == 0 for x, y in zip(sums[1:22], sums[22:]))

    def lock(w, change, tested):
        """The last term of the lock on 34 coordinates of three bits. It gives True if all strings decode."""
        w.run += 1
        b = w.r.random() < 0.5048
        ct = w.enc(Q * (1 - b) // P, Q / 2 ** 118.46)
        sig = w.voucher.sign("verdict", w.run, H(ct)) if tested else b""
        ct = change(ct)
        if tested and not w.voucher.passes(sig, "verdict", w.run, H(ct)):
            return False
        digits = [(x >> 28 * d & 2 ** 28 - 1, k, d) for k, x in enumerate(ct) for d in range(6)]
        outs = [[sum(x * rows[k][d][e] for x, k, d in digits) % Q for e in range(DIM + 1)] for rows in w.gsw]
        B = [[w.r.randrange(P) - 384 for _ in w.g] for _ in range(2 * T)]
        strings = [w.r.randrange(8) for _ in B]
        held = {}
        for n, i in enumerate(S):
            y = [w.sh(i, c) for c in outs]
            held[i] = [(dot(line, y) + (Q * strings[l] // 8 if l // 2 == n else 0)) % Q for l, line in enumerate(B)]
        return [(x + 128) % 2048 >> 8 for x in w.open(held.get, 2048, 4.250945, H(ct))] == strings

    def search(w, form, count, tested, cap=10 ** 9):
        """For each coefficient, try the nine values in turn until a run passes."""
        w.run, w.failed, found = 0, 0, []
        for n in range(count):
            for step in range(cap):
                a = step % 9 - 4
                if form == "checked":
                    if step == 8:
                        break
                    delta = [w.row[n][0] - (Q + q // 2) // q * a] + w.row[n][1:]
                else:
                    delta = [P ** 3 * x for x in [w.strand[n][0] - Q * (40 * a % P4) // P4] + w.strand[n][1:]]
                if getattr(w, form)(lambda c: [(x + y) % Q for x, y in zip(c, delta)], tested):
                    break
                w.failed += 1
            else:
                a = None
            found.append(a)
        return w.run, found


print("\n3. Verdicts, no corrupt signer")
w = Lwe(1)
check("honest runs under the test: the check passes 20 of 20", all(w.checked(lambda c: c, True) for _ in range(20)))
rate = sum(w.lock(lambda c: c, False) for _ in range(400)) / 400
check("honest runs: the lock opens about half the time", 0.42 < rate < 0.59)
runs, s1 = w.search("checked", 1280, False)
mean = 1280 * 44 / 9
print(f"   checked openings: {runs:,} sessions, {mean:,.0f} expected, 10,240 at most; {w.failed:,} fail and end a batch, {1280 * 36 / 9:,.0f} expected")
check("the verdicts give s1 and a forgery passes", s1 == w.s1 and forges(w.pk, w.sk, s1) and abs(runs / mean - 1) < 0.05 and abs(w.failed / 5120 - 1) < 0.05)
runs, s1 = w.search("checked", 40, True)
check("under the test each of 320 sessions is refused, whatever the key", runs == 320 and s1 == [4] * 40 != w.s1[:40])
runs, s1 = w.search("lock", 64, False)
each = 9 / 0.5048 - 4
print(f"   lock: {runs} attempts for 64 coefficients, {64 * each:,.0f} expected; {1280 * each:,.0f} for s1")
check("the verdicts give all 64, and 17,700 attempts are expected for s1", s1 == w.s1[:64] and abs(runs / (64 * each) - 1) < 0.3 and round(1280 * each, -2) == 17700)
runs, s1 = w.search("lock", 8, True, cap=45)
check("under the test no lock opens in 360 attempts", runs == 360 and s1 == [None] * 8)
check("a rejected attempt does not open on a false value", all((1 + 40 * d) % P for d in range(-8, 9)))

# ---- 4. Counts ----
print("\n4. Counts")
check("seven digits in base 9 fit under q, and eight do not", 9 ** 7 < q < 9 ** 8)
lock, ahead, checked = ceil(1280 / 7), 128 + ceil(1280 / 7), ceil(1280 / (7 + 2 * 15 * 7))
print(f"   lock form: {lock} attempts, {ceil(lock / 48)} requests of 56 with eight true attempts each, of which one signs with chance {1 - (1 - 0.5048 * 0.995) ** 8:.3f}; strands ahead {ahead}; checked form {checked}")
check("183 attempts, 4 requests, 311 and 6", (lock, ceil(lock / 48), ahead, checked) == (183, 4, 311, 6))
tail = 2 * L * exp(-25 ** 2 / (2 * T * 2 / 3))      # 34 uniform terms on [-B_sm, B_sm], which are sub-Gaussian at their variance
print(f"   named format: a shift of 25 B_sm fails at some position with chance under 2^{log2(tail):.1f}")
check("under 2^-24", tail < 2 ** -24)
beta = P ** 3 * (2 ** -104.3 + 2 ** -118.55) + 1 / Q * P ** 3
print(f"   a shift of the verdict has error 2^{log2(beta):.1f}, which moves a coordinate of the lock by 2^{log2(2 ** 11 * 384 * 729 * beta):.1f} units")
check("2^-75 and 2^-46", beta < 2 ** -75 and 2 ** 11 * 384 * 729 * beta < 2 ** -46)


print("\nall checks hold" if not failed else f"\nFAILED: {len(failed)}")
sys.exit(bool(failed))
