"""One false ciphertext of the nonce in Graupel, for section 3.1 of proofs/outside-evaluator.md.

Run:  python3 outside_eval_nonce.py

The evaluator adds integer elements times the public signing-key row to the four parts of one ciphertext of x, so that ReadOut gains
floor(q/9) s1 on the five polynomials y of one attempt and nothing elsewhere. Ring, primes, errors and read-out weights are those of
specs/graupel.md. The nonce, the dithers and the challenge are drawn in the clear, and the attempt is taken as released.
The control leaves the shift out. OpenSSL is the stock verifier.
"""
import random
import runpy
import sys
from math import erfc, log2, prod, sqrt
from pathlib import Path

import numpy as np

import _dispersed as D
import _fips204 as F

REFERENCE = Path(__file__).resolve().parents[2] / "graupel" / "core" / "reference"      # the reference code of Appendix A, in this tree
sys.path.append(str(REFERENCE))
weights = runpy.run_path(str(REFERENCE / "appendix.py"), run_name="appendix")["Weights"]
q, failed = F.Q, []
PRIMES = [232798721, 234572801, 232207361, 231024641, 236346881, 236938241]
Q, col = prod(PRIMES), np.array(PRIMES, np.int64).reshape(6, 1, 1, 1)
CRT = [Q // p * pow(Q // p, -1, p) for p in PRIMES]
TWIST = np.exp(1j * np.pi * np.arange(256) / 256)
E7, E11 = [pow(3, b, 7) for b in range(6)], [pow(2, c, 11) for c in range(10)]
STEP, NONCE, DITHER = q // 9, 86354.6, 7887.62


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        failed.append(name)


def reduced(a):
    a = a - a[..., :1, :, :]
    return a - a[..., :, :1, :]


def place(k, j):
    if k < 6:
        return 2 * (k // 3) + j % 2, 6 * (k % 3) + j // 2
    return [(1, 5), (1, 11), (1, 17), (0, 18), (1, 18), (0, 19), (1, 19), (2, 18), (3, 18), (2, 19), (3, 19)][j]


def product(t, s):
    """The components of the product of the basis elements t and s."""
    a = np.zeros((7, 11, 1), np.int64)
    a[(E7[t // 10] + E7[s // 10]) % 7, (E11[t % 10] + E11[s % 10]) % 11, 0] = 1
    a = reduced(a)
    return [int(a[E7[r // 10], E11[r % 10], 0]) for r in range(60)]


def solve(rows, rhs):
    A, pivots, r = np.array([x + [y] for x, y in zip(rows, rhs)], np.int64), [], 0
    for c in range(A.shape[1] - 1):
        hit = np.nonzero(A[r:, c])[0]
        if len(hit):
            A[[r, r + hit[0]]] = A[[r + hit[0], r]]
            A[r] = A[r] * pow(int(A[r, c]), -1, q) % q
            m = A[:, c].copy()
            m[r] = 0
            A = (A - np.outer(m, A[r]) % q) % q
            pivots.append(c)
            r += 1
            if r == len(A):
                break
    x = [0] * (A.shape[1] - 1)
    for i, c in enumerate(pivots):
        x[c] = (int(A[i, -1]) + q // 2) % q - q // 2
    return r, x


def times_short(a, s):
    fa, fs, out = np.fft.fft(a * TWIST), np.fft.fft(s * TWIST), 0
    for e in range(1, 7):
        for f in range(1, 11):
            out = out + np.roll(fa, (e, f), (1, 2)) * fs[e, f]
    return reduced(np.rint((np.fft.ifft(out) / TWIST).real).astype(np.int64)) % col


read = [(k, j) for k in range(7) for j in range(11) if place(k, j)[0] // 2 == 0]      # the polynomials in the first ciphertext
W = {p: [int(x) for x in weights(*p)] for p in read}
table = {(t, s): product(t, s) for t in range(60) for s in range(5)}
rows = [[sum(W[p][60 * a + r] * x for r, x in enumerate(table[t, s]) if x) % q for a in range(4) for t in range(60)] for p in read for s in range(5)]
rank, beta = solve(rows, [STEP if p == (0, s) else 0 for p in read for s in range(5)])
check("200 conditions modulo q in 240 unknowns have full rank", (len(rows), rank) == (200, 200))


def run(seed, honest, shift=True):
    g, r = np.random.default_rng(seed), random.Random(seed)
    pk, sk = D.keygen(r.randbytes(32))
    s1 = np.array(F.centre(F.intt(sk[2]))).reshape(5, 256)
    inner = np.zeros((7, 11, 256), np.int64)
    inner[1:, 1:] = 1
    ok, half, payload = g.choice([-1, 0, 0, 1], (7, 11, 256)) * inner, np.stack([g.integers(0, p, (7, 11, 256)) * inner for p in PRIMES]), 0 * inner
    for j in range(5):
        payload[1, E11[j]] = s1[j]
    error = np.rint(g.normal(0, 4.53, (7, 11, 256))).astype(np.int64) * inner
    scale = np.array([(Q + q // 2) // q % p for p in PRIMES], np.int64).reshape(6, 1, 1, 1)
    row, phases = ((payload * scale + error - times_short(half, ok)) % col, half), []
    for a in range(4):      # the part that the evaluator adds, and the phase to which all shares of it sum
        ct = [reduced(sum(np.roll(h, (E7[t // 10], E11[t % 10]), (1, 2)) * (shift * beta[60 * a + t] % col) % col for t in range(60)) % col) % col for h in row]
        phases.append((ct[0] + times_short(ct[1], ok)) % col)

    def readout(p):
        acc = sum(phases[a][:, E7[t // 10], E11[t % 10]] * (W[p][60 * a + t] % col[:, 0, 0].astype(object)).astype(np.int64) % col[:, 0, 0] for a in range(4) for t in range(60)) % col[:, 0, 0]
        return [sum(int(acc[i, n]) * CRT[i] for i in range(6)) % Q for n in range(256)]

    others = max(min(x, Q - x) for p in read if p[0] or p[1] > 4 for x in readout(p))
    c = np.zeros(256, np.int64)
    c[g.choice(256, 49, replace=False)] = g.choice([-1, 1], 49)
    got = []
    for j in range(5):
        cs = np.rint((np.fft.ifft(np.fft.fft(c * TWIST) * np.fft.fft(s1[j] * TWIST)) / TWIST).real).astype(np.int64)
        z = [(x * q // Q + round(r.gauss(0, NONCE)) + sum(round(r.gauss(0, DITHER)) for _ in range(honest)) + int(y)) % q for x, y in zip(readout((0, j)), cs)]
        got.append([((2 * v + STEP) // (2 * STEP) + 4) % 9 - 4 for v in z])
    got, A = np.array(got), sk[0]      # A follows from pk
    t1 = (np.unpackbits(np.frombuffer(pk[32:], np.uint8), bitorder="little").reshape(-1, 10).astype(np.int64) @ (1 << np.arange(10))).reshape(F.K, 256)
    rest, msg = F.centre(F.intt(F.mat(A, F.ntt(got))) - (t1 << F.D)), b"never approved"
    wrong = int((got != s1).sum())
    return wrong, others, not wrong and D.verify(pk, msg, D.sign((A, bytes(32), F.ntt(got), F.ntt(0 * rest), F.ntt(rest)), F.message_rep(pk, msg), bytes(32)))


for seed, honest in ((1, 17), (2, 17), (3, 17), (4, 1)):
    wrong, others, forged = run(seed, honest)
    check(f"{honest} honest: one response gives s1, a forgery passes, and the other 35 polynomials move by under 2^-110 Q", forged and log2(others / Q) < -110)
wrong, _, forged = run(5, 17, False)
check("control: with no shift most coefficients come out wrong", wrong > 1000 and not forged)
dev = sqrt(NONCE ** 2 + 17 * DITHER ** 2)
half = (STEP / 2 - 198) / dev
print(f"   half a step is {half:.1f} deviations, so the reading fails with chance {1280 * erfc(half / sqrt(2)):.0e}")
check("5.0 deviations and 6e-4", round(half, 1) == 5.0 and round(1280 * erfc(half / sqrt(2)), 4) == 0.0006)
print("\nall checks hold" if not failed else f"\nFAILED: {len(failed)}")
sys.exit(bool(failed))
