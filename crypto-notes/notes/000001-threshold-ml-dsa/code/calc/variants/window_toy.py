"""The capped window on an ideal rounding: a model at full size under a stock ML-DSA-65 verifier, with controls.

Run: python3 window_toy.py
"""
import sys
from math import erfc, sqrt

import numpy as np
from cryptography.hazmat.primitives.asymmetric import mldsa

from _fips204 import *
from _ntt_layers import intt, ntt

rng = np.random.default_rng(1)
G, N, F, KAP = 2 * G2, 5, 2, 256                      # five makers, two corrupt; the cut lies in [-KAP, KAP]
gauss = lambda s, shape: np.rint(rng.normal(0, s, shape)).astype(np.int64)
times = lambda ch, x: centre(intt(ch * ntt(x) % Q))
def dgauss(a, n):
    x = np.arange(-int(5 * a), int(5 * a) + 1); w = np.exp(-x * x / (2 * a * a))
    return rng.choice(x, n, p=w / w.sum())

class Key:
    def __init__(self, law):
        self.rho = rng.bytes(32); self.A = expand_a(self.rho)
        self.s1 = gauss(64, (L, 256))
        self.s2 = rng.integers(-4, 5, (K, 256)) if law == "stock" else dgauss(law, (K, 256))
        self.t = (self.mv(self.s1) + self.s2) % Q
        self.t1, self.t0 = power2round(self.t); self.pk = pk_encode(self.rho, self.t1)
        co = rng.integers(0, Q, (F, L, 256))          # Shamir shares of degree F
        self.sh = [(self.s1 + sum(co[d] * pow(i, d + 1, Q) for d in range(F))) % Q for i in range(1, N + 1)]
    def mv(self, x): return intt(mat(self.A, ntt(x)))

def lag(S, i):
    r = 1
    for j in S:
        if j != i: r = r * j * pow(j - i, -1, Q) % Q
    return r

def attempt(k, mu, m, S, cut=None):
    y = gauss(120000 / sqrt(N), (N, L, 256)); yp = gauss(600, (N, K, 256)); u = rng.integers(0, 16, (K, 256))
    a0 = rng.integers(-KAP, KAP + 1, (K, 256)) if cut is None else cut
    X = (16 * ((k.mv(y.sum(0)) + yp.sum(0)) % Q) + u + 8 * G) % (16 * Q)
    w1 = ((X - a0) // Q) % 16; Nn = (X - a0) % Q + a0
    ct = challenge(mu, w1); c = sample_in_ball(ct); ch = ntt(c)
    psi = (Nn - 16 * times(ch, k.s2)) % Q
    ok = psi.min() >= KAP + 16 * m and psi.max() < Q - KAP - 16 * m
    hand = rng.integers(0, Q, (len(S), L, 256)); hand[0] = (sum(y[j - 1] for j in range(1, N + 1) if j not in S) - hand[1:].sum(0)) % Q
    mask = rng.integers(0, Q, (len(S), L, 256)); mask[0] = -mask[1:].sum(0) % Q
    z = centre(sum(y[i - 1] + hand[n] + mask[n] + times(ch, lag(S, i) * k.sh[i - 1] % Q) for n, i in enumerate(S)))
    sim = ((16 * ((k.mv(z) - times(ch, k.t) + yp.sum(0)) % Q) + u + 8 * G) % (16 * Q)) // Q      # the simulator's w1: no key is read
    return ok, w1, ct, c, ch, psi, z, sim, y, a0

def finish(k, msg, w1, ct, ch, z):
    if abs(z).max() >= G1 - BETA: return None
    h = high_bits(k.mv(z) - times(ch, k.t1 << D)) != w1
    if h.sum() > OMEGA: return None
    try: mldsa.MLDSA65PublicKey.from_public_bytes(k.pk).verify(sig_encode(ct, z, h), msg); return True
    except Exception: return False

def run(law, m, count, test=True):
    k = Key(law); st = dict(attempts=0, released=0, signed=0, refused_by_verifier=0, false_lifts=0, signed_on_false_lifts=0); side = []; lk = []
    for i in range(count):
        msg = b"m%d" % i; mu = message_rep(k.pk, msg)
        while True:
            st["attempts"] += 1
            ok, w1, ct, c, ch, psi, z, sim, y, a0 = attempt(k, mu, m, [1, 2, 3])
            if test and not ok: continue
            st["released"] += 1
            bad = sim != w1; st["false_lifts"] += int(bad.sum())
            e = times(ch, k.s2); side += [(1 if (w1[p] - sim[p]) % 16 == 1 else -1) * np.sign(e[p]) for p in zip(*np.nonzero(bad)) if abs(a0[p]) < 16 * abs(e[p])]
            lk.append(np.var(z - y[:F].sum(0) - times(ch, k.s1)))
            r = finish(k, msg, w1, ct, ch, z)
            if r is None: continue
            st["signed" if r else "refused_by_verifier"] += 1; st["signed_on_false_lifts"] += int(r and bad.any())
            break
    return st, side, sqrt(np.mean(lk))

if __name__ == "__main__":
    checks = []
    def show(name, good, text): checks.append(good); print("ok  " if good else "FAIL", name + ":", text, flush=True)
    want = lambda m: (1 - (32 * m + 2 * KAP) / Q) ** 1536
    for law, m in (("stock", 196), (2.71, 122)):
        st, _, hid = run(law, m, 150)
        show("s2 %s, margin %d" % (law, m), st["signed"] == 150 and st["false_lifts"] == 0 and abs(st["released"] / st["attempts"] / want(m) - 1) < 0.2,
             "%s; window %.3f (formula %.3f); noise left after two pieces %.0f (formula %.0f)" % (st, st["released"] / st["attempts"], want(m), hid, 120000 * sqrt(0.6)))
    st, side, _ = run("stock", 196, 300, test=False)
    show("control, no test: the verifier accepts, and lifts are false", st["signed"] == 300 and st["false_lifts"] > 4, str(st))
    KAP = 0
    st, side, _ = run("stock", 0, 600)
    show("control, no margin: false lifts show the sign of c s2, and the verifier accepts", len(side) > 10 and min(side) == 1 and st["signed_on_false_lifts"] > 10 and not st["refused_by_verifier"], "%s; all on the side of c s2: %s" % (st, min(side) == 1))
    # the rate of false lifts at a short margin, and what a coordinator gains by dropping attempts
    a, m, n = 2.71, 20, 2500
    k = Key(a); mu = message_rep(k.pk, b"x"); rows = []
    for _ in range(n):
        ok, w1, ct, c, ch, psi, z, sim, y, a0 = attempt(k, mu, m, [1, 2, 3])
        if ok: rows.append((int((sim != w1).sum()), int((np.minimum(psi, Q - 1 - psi) < 16 * (m + 10)).sum())))
    rows = np.array(rows); se = 7 * k.s2.std()
    deep = lambda lo, hi: 3072 * 16 / Q * sum(0.5 * erfc((d - 0.5) / se / sqrt(2)) for d in range(lo, hi))      # false lifts at the depths lo to hi - 1, for a passing attempt
    form, near = deep(m + 1, 400), rows[rows[:, 1] > 0, 0]; allr, picked, part = rows[:, 0].mean(), near.mean(), near.sum() / rows[:, 0].sum()
    gain = (deep(m + 1, m + 11) / (1 - (1 - 320 / Q) ** 1536) + deep(m + 11, 400)) / form
    show("false lifts at margin 20", abs(allr / form - 1) < 0.5, "%d in %d passing attempts, %.4f each (formula %.4f)" % (rows[:, 0].sum(), len(rows), allr, form))
    show("a coordinator that keeps only attempts with a place within 10 of the margin raises the rate", picked > 4 * allr, "%d in %d attempts, %.4f each, which is %.1f +- %.1f times the rate (formula %.1f)"
         % (near.sum(), len(near), picked, picked / allr, sqrt(part * (1 - part) / rows[:, 0].sum()) * len(rows) / len(near), gain))
    print("%d of %d checks hold" % (sum(checks), len(checks))); sys.exit(0 if all(checks) else 1)
