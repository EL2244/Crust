#!/usr/bin/env python3
# python3 calc/seeds/vote_mask_residues.py
# A mask that is not smooth modulo its multiplier shows the share (ideas/seeds/self-contained-votes.md).  About three minutes.
"""
Sizes are those of a vote that carries its own proof, for 25 parties at block size 430: u has 4,096 ternary coefficients and passes the test on flat embeddings, the share has 15 elements modulo Q,
V has 12 digits for each, and challenges are uniform among the elements of R_64 under three bounds (TAU, L1 and OP below).  An honest party draws masks y, puts z = y + c u, and keeps an attempt by a coin and a test of the norm.
The hash is ideal, so c is a fresh draw.  The other parts of a vote are left out, and so are the tests on low parts, which read z only through uniform matrices.  Tables and coins use floats.
The rule: each level x' + k x'' of a convolution takes the largest k with 2.66 k sqrt(1 + k^2) at most its deviation.  The variant takes k = 20 twice, over a base of deviation 7.3.
The adversary reads c and z of each vote, the public matrix B and the key V.  It climbs the sum of cos(2 pi (z - c x)/k) over ternary x, block by block, and then reads the share from V - B x.
"""
import sys, os
sys.dont_write_bytecode = True
sys.path = [p for p in sys.path if os.path.abspath(p or ".") != os.path.dirname(os.path.abspath(__file__))]  # numbers.py beside this file would hide the standard module
import random
from math import exp, pi, sqrt
import numpy as np

NU, NK, D, Q = 16, 15, 12, 332214800941923570157644893
SR, FLAT, BZ, TAU, L1, OP = 2912.077, 539.274, 195691.599, 71, 52, 14.5
MR = exp(9.9/(SR/FLAT) + (FLAT/SR)**2/2)
W64 = np.exp(1j*pi*np.outer(2*np.arange(64) + 1, np.arange(64))/64)
IDX = np.arange(64)[:, None] - np.arange(64)[None, :]

COUNT = [[1]*(TAU + 1)]                                                    # COUNT[n][s]: vectors of Z^n with squared norm at most s
for _ in range(64): COUNT.append([sum(COUNT[-1][s - v*v] for v in range(-8, 9) if v*v <= s) for s in range(TAU + 1)])
def challenge(g):
    while True:
        t, s, c = g.randrange(COUNT[64][TAU]), TAU, []
        for n in range(63, -1, -1):
            for v in (0, -1, 1, -2, 2, -3, 3, -4, 4, -5, 5, -6, 6, -7, 7, -8, 8):
                if t < COUNT[n][s - v*v]: break
                t -= COUNT[n][s - v*v]
            c.append(v); s -= v*v
        c = np.array(c)
        if np.abs(c).sum() <= L1 and np.abs(W64 @ c).max() <= OP: return c
rot = lambda c: np.where(IDX < 0, -1, 1)*c[IDX % 64]                       # the matrix of the product by c in R_64

class Gauss:
    def __init__(s, sigma, steps=None):
        if steps is None:
            steps, t = [], sigma
            while t > 8: steps.append(max(k for k in range(1, 100) if 2.66*k*sqrt(1 + k*k) <= t)); t /= sqrt(1 + steps[-1]**2)
        s.steps, s.base = steps, sigma/np.prod([sqrt(1 + k*k) for k in steps])
        s.at = np.arange(-int(12*s.base) - 1, int(12*s.base) + 2); p = np.exp(-s.at**2/(2*s.base**2)); s.cum = np.cumsum(p/p.sum())[:-1]
    def draw(s, r, n):
        x = s.at[np.searchsorted(s.cum, r.random((2**len(s.steps), n)))]
        for k in reversed(s.steps): x = x[0::2] + k*x[1::2]
        return x[0]

def mul(a, b):                                                             # in R_256 modulo Q
    pk = lambda v: int.from_bytes(b''.join((int(x) % Q).to_bytes(24, 'little') for x in v), 'little')
    C = (pk(a)*pk(b)).to_bytes(512*24, 'little'); c = [int.from_bytes(C[24*i:24*i + 24], 'little') for i in range(512)]
    return [(c[i] - c[i + 256]) % Q for i in range(256)]
def row(B, u): return [sum(t) % Q for t in zip(*(mul(b, x) for b, x in zip(B, u)))]
def matrix(seed, i): g = random.Random("B %d %d" % (seed, i)); return [[g.randrange(Q) for _ in range(256)] for _ in range(NU)]
elements = lambda X: X.T.reshape(NU, 4, 64).transpose(0, 2, 1).reshape(NU, 256)      # column 4l + j of X is component j of element l

def party(seed, mask, votes):
    """The share, the short key, the public key V and the pairs (c, z) of the kept attempts."""
    g, r, n = random.Random(seed), np.random.default_rng(seed), 256*NU
    while True:
        U = r.integers(-1, 2, (64, 4*NU))
        if (np.abs(W64 @ U)**2).sum(1).max() <= 2/3*n*(1 + 4/sqrt(n/64)): break
    k, err = [[g.randrange(Q) for _ in range(256)] for _ in range(NK)], Gauss(1.0)
    V = [[(256**j*a + b + int(e)) % Q for a, b, e in zip(k[l], row(matrix(seed, l*D + j), elements(U)), err.draw(r, 256))] for l in range(NK) for j in range(D)]
    out, tries = [], 0
    while len(out) < votes:
        tries += 1; c = challenge(g); v = rot(c) @ U; z = mask.draw(r, n).reshape(64, 4*NU) + v
        if r.random() < exp(((v*v).sum() - 2*(z*v).sum())/(2*SR*SR))/MR and (z*z).sum() <= BZ*BZ: out.append((c, z))
    return k, U, V, out, tries/votes

def climb(pairs, k, r):
    """A ternary x for each of the 64 blocks, and its mean cosine."""
    th = 2*pi/k; A = np.concatenate([rot(c) for c, _ in pairs]).astype(np.float32); Z = np.concatenate([z % k for _, z in pairs]).astype(np.float32); m = len(A)
    turn = {s: np.exp(-1j*th*s*A).astype(np.complex64) for s in (-1, 1)}; best, score = np.zeros((64, 4*NU), int), np.full(4*NU, -1.0); sure = 8/sqrt(2*m)
    for start in range(4):
        todo = np.flatnonzero(score < sure)
        if not len(todo): break
        Zt = Z[:, todo]; X = (0.3*r.standard_normal((64, len(todo)))*(start > 0)).astype(np.float32)
        for _ in range(40):
            R = th*(Zt - A @ X); X = np.clip(X + A.T @ np.sin(R)/(th*m*np.maximum(np.cos(R).mean(0), 0.03)), -1, 1)
        X = np.rint(X).astype(int)
        for _ in range(30):
            E = np.exp(1j*th*(Zt - A @ X.astype(np.float32))).astype(np.complex64); now = E.real.sum(0)
            gain = np.stack([np.where(np.abs(X + s) <= 1, (turn[s].T @ E).real - now, -1) for s in (-1, 1)]).reshape(128, -1); at = gain.argmax(0); up = gain.max(0) > 1e-3
            if not up.any(): break
            X[at[up] % 64, np.flatnonzero(up)] += 2*(at[up]//64) - 1
        s = np.cos(th*(Zt - A @ X.astype(np.float32))).mean(0); win = s > score[todo]; best[:, todo[win]], score[todo[win]] = X[:, win], s[win]
    return best

def read(seed, V, X):
    """The share from rows 0 and 1 of each element of V - B x, which hold k + e and 256 k + e'."""
    out = []
    for l in range(NK):
        a, b = ([(v - w) % Q for v, w in zip(V[l*D + j], row(matrix(seed, l*D + j), elements(X)))] for j in (0, 1))
        out.append([(p - (((256*p - q + Q//2) % Q - Q//2) + 128)//256) % Q for p, q in zip(a, b)])
    return out

if __name__ == "__main__":
    rough, smooth = Gauss(SR, [20, 20]), Gauss(SR)
    for name, s in (("variant", rough), ("rule", smooth)):
        y = s.draw(np.random.default_rng(0), 10**6); print("%s: multipliers %s over a base of %.2f; deviation %.0f; mean of cos(2 pi y/%d) %.3f" % (name, s.steps, s.base, y.std(), s.steps[0], abs(np.cos(2*pi*y/s.steps[0]).mean())))
    def attack(seed, V, pairs, m, U, k):                                   # U and k serve the verdict only
        X = climb(pairs, m, np.random.default_rng(seed)); n = (X == U).all(0).sum()
        return ("none" if n == 0 else "under half" if n < 32 else "over half" if n < 64 else "all") + " of the 64 blocks of u", read(seed, V, X) == k
    for seed in (1, 2, 3):
        k, U, V, pairs, tries = party(seed, rough, 1000); got = [attack(seed, V, pairs[:n], 20, U, k) for n in (250, 500, 1000)]
        assert got[2][1]; print("variant, key %d, %.1f attempts a vote: " % (seed, tries) + "; ".join("%d votes give %s, and the share: %s" % (n, *g) for n, g in zip((250, 500, 1000), got)), flush=True)
    k, U, V, pairs, tries = party(1, smooth, 2000)
    for m in (20, smooth.steps[0]):
        g = attack(1, V, pairs, m, U, k); assert not g[1]; print("control, the rule, modulo %d: 2000 votes give %s, and the share: %s" % (m, *g), flush=True)
