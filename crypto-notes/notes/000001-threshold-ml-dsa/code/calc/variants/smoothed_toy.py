"""The smoothed rounding: a model at full size under a stock ML-DSA-65 verifier, with the leak measured and controls.

Run: python3 smoothed_toy.py
"""
import hashlib
import sys
from math import pi, sqrt

import numpy as np
from cryptography.hazmat.primitives.asymmetric import mldsa
from scipy.special import log_ndtr, ndtr

from _fips204 import *
from _ntt_layers import intt, ntt

rng = np.random.default_rng(5); G = 2 * G2; checks = []
def show(name, ok, text=""): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name + ":", text, flush=True)
gauss = lambda s, shape: np.rint(rng.normal(0, s, shape)).astype(np.int64)
times = lambda ch, x: centre(intt(ch * ntt(x) % Q))
P = 2**20 - 3                                                                    # shares, pads and masks lie modulo this prime
def turn(c, x):
    """c times x over the integers."""
    return sum(c[j] * np.concatenate([-x[..., 256 - j:], x[..., :256 - j]], -1) for j in np.flatnonzero(c))
def lag(S, i):
    r = 1
    for j in S:
        if j != i: r = r * j * pow(j - i, -1, P) % P
    return r
def index(W, b, shift=True, half=True):
    """The nearest of 2^(b + 4) points. The first maker rounds down, which centres the cuts of the sum."""
    I = ((W % Q << (b + 4)) + (Q // 2 if shift else 0)) // Q
    if half: I[0] = (W[0] % Q << (b + 4)) // Q
    return I
def top(W, b, shift=True, half=True):
    """Each maker enters an index of b + 4 bits. The engine gives the top four bits of their sum."""
    return (index(W, b, shift, half).sum(0) + (1 << (b - 1))) % (1 << (b + 4)) >> b
def cut(N, b, half, n=1 << 22):
    """Mean and second moment, in steps, of the place of the adder's cuts beside the 16 cuts of the verifier."""
    r = np.random.default_rng(11); kap = Q / 2**(b + 4); R = int(4 * kap); u = r.integers(-R, R, n); k = r.integers(0, 16, n)
    x = (k * G + G2 + 1 + u) % Q; W = r.integers(0, Q, (N, n)); W[-1] = (x - W[:-1].sum(0)) % Q
    d = (high_bits(x) == (k + 1) % 16).astype(float) - (top(W, b, half=half) == (k + 1) % 16)
    return 2 * R * d.mean() / kap, 2 * R * (2 * u * d).mean() / kap**2
def sign_run(N, T, b, sy, sn, ss, count, shift=True):
    rho = rng.bytes(32); A = expand_a(rho); mv = lambda x: intt(mat(A, ntt(x)))
    s1, s2 = gauss(64, (N, L, 256)).sum(0), gauss(ss, (N, K, 256)).sum(0); t = (mv(s1) + s2) % Q; t1, t0 = power2round(t); pk = pk_encode(rho, t1)
    co = rng.integers(0, P, (T - 1, L, 256)); sh = [(s1 + sum(co[d] * pow(i, d + 1, P) % P for d in range(T - 1))) % P for i in range(1, N + 1)]
    S = list(range(1, T + 1)); att = good = 0; hints = []
    for m in range(count):
        msg = b"m%d" % m; mu = message_rep(pk, msg)
        for _ in range(40):
            att += 1; y = gauss(sy / sqrt(N), (N, L, 256)); W = mv(y) + gauss(sn / sqrt(N), (N, K, 256))
            w1 = top(W, b, shift); ct = challenge(mu, w1); c = sample_in_ball(ct); ch = ntt(c)
            hand = rng.integers(0, P, (T, L, 256)); hand[0] = (y[T:].sum(0) - hand[1:].sum(0)) % P
            mask = rng.integers(0, P, (T, L, 256)); mask[0] = -mask[1:].sum(0) % P
            z = centre(sum((y[i - 1] + hand[k] + mask[k] + turn(c, lag(S, i) * sh[i - 1] % P)) % P for k, i in enumerate(S)), P)
            h = high_bits(mv(z) - times(ch, t1 << D)) != w1; hints.append(h.sum())
            if abs(z).max() >= G1 - BETA or h.sum() > OMEGA: continue
            try: mldsa.MLDSA65PublicKey.from_public_bytes(pk).verify(sig_encode(ct, z, h), msg); good += 1; break
            except Exception: pass
    return good, att, np.median(hints)

w = np.exp(1j * np.pi * np.arange(256) / 256); ev = lambda x: np.fft.fft(x * w); back = lambda X: np.real(np.fft.ifft(X) / w)
def balls(n):
    c = np.zeros((n, 256)); idx = np.argsort(rng.random((n, 256)), 1)[:, :49]; np.put_along_axis(c, idx, rng.choice([-1., 1.], (n, 49)), 1); return c
def leak(N, F, b, sn, ss, sigs, view):
    """One polynomial. The attacker holds F pieces, sees v = w - y' - c s2 and the top bits (or w), and estimates s2 by its score."""
    s = rng.normal(0, ss, 256); S = ev(s); num = np.zeros(256, complex); den = np.zeros(256); kap = Q / 2**(b + 4); h = N - F
    sig = sqrt(h * sn * sn / N + (h - 1) * kap * kap / 12)                       # honest offsets hide too
    info = {"top": 1.8064 / (G * sig), "open": N / (h * sn * sn)}[view]
    for _ in range(sigs // 2048):
        c = balls(2048); C = ev(c); e = np.rint(back(C * S)).astype(np.int64)
        W = rng.integers(0, Q, (N, 2048, 256)); n = gauss(sn / sqrt(N), (h, 2048, 256)).sum(0)
        v = (W[F:].sum(0) - n - e) % Q                                            # what z shows of the honest sum
        if view == "open": score = centre(W[F:].sum(0) - v) * info
        else:
            w1 = top(W, b); x = v / kap + index(W, b)[:F].sum(0) + (1 << (b - 1)) + 0.5
            cell = np.floor(x / 2**b); fr = (x - cell * 2**b) * kap; up = fr > G / 2; d = np.where(up, 2**b * kap - fr, fr) / sig
            cross = (w1 - cell.astype(np.int64)) % 16 != 0; ph = np.exp(-d * d / 2) / sqrt(2 * pi)
            score = np.where(up, 1, -1) * np.where(cross, np.exp(-d * d / 2 - log_ndtr(-d)) / sqrt(2 * pi), -ph / ndtr(d)) / sig
        num += (np.conj(C) * ev(score)).sum(0); den += (abs(C)**2).sum(0) * info
    est = back(num / den); return float(est @ s / (s @ s)), float(np.var(est - s) * 49 * sigs * info), info

def simulate(sig, ss, sigs, look, gam=0.5):
    """Crossings are drawn from a copy of s2 by the rule. An estimator on the output must see the true key, as in the real run."""
    s = rng.normal(0, ss, 256); S = ev(s); info = 1.8064 / (G * sig); mean = 2 * 2.0801 / (G * sig) * 49 * sigs
    P0 = 1.6 * mean; P = P0 * np.eye(256); V = P0 * s + rng.normal(0, sqrt(P0), 256); Pi = np.eye(256) / P0
    num = np.zeros(256, complex); den = np.zeros(256); k = np.arange(256)
    for i in range(sigs):
        c = balls(1)[0]; C = ev(c); fr = rng.random(256) * G; up = fr > G / 2; t = np.where(up, G - fr, fr) / sig; sg = np.where(up, 1., -1.)
        tau = np.where(t <= 1, t, np.sqrt(1 + gam * gam * np.maximum(t * t - 1, 0))); r = np.where(t <= 1, 1, t / np.maximum(tau, 1e-9)); p = np.exp((tau * tau - t * t) / 2) / r
        u = rng.random(256); seen = (u < p) & look; cross = (u >= p) & (u < p + ndtr(-t) - p * ndtr(-tau))
        if not look: cross = u < ndtr(-t)
        J = np.nonzero(seen)[0]
        if len(J):
            M = np.where(k[None] <= J[:, None], 1, -1) * c[(J[:, None] - k[None]) % 256]; g2 = (sig / r[J])**2; A = M @ Pi
            h = rng.multivariate_normal(A @ V, np.diag(g2) - A @ M.T, method="cholesky")
            V -= M.T @ (h / g2); P -= M.T @ (M / g2[:, None]); Pi += A.T @ np.linalg.solve(np.diag(g2) - A @ M.T, A)
            cross[J] = sg[J] * h > tau[J] * np.sqrt(g2)
        score = sg * np.where(cross, np.exp(-t * t / 2 - log_ndtr(-t)) / sqrt(2 * pi), -np.exp(-t * t / 2) / sqrt(2 * pi) / ndtr(t)) / sig
        num += np.conj(C) * ev(score); den += abs(C)**2 * info
    est = back(num / den); U = P0 * np.eye(256) - P; e = V - P @ s
    return float(est @ s / (s @ s)), float(np.var(est - s) * 49 * sigs * info), np.trace(U) / 256 / mean, np.linalg.eigvalsh(U)[-1] / mean, float(e @ np.linalg.solve(P, e) / 256)

def split(bind, n=40):
    """Three parties on pair seeds, the dealer corrupt. One signer approves m1 only and the other m2 only. The dealer holds piece B and swaps the challenge in its term."""
    rho = rng.bytes(32); A = expand_a(rho); mv = lambda x: intt(mat(A, ntt(x))); seed = rng.bytes(32); won = 0
    s1, s2 = gauss(64, (3, L, 256)), gauss(20, (3, K, 256)); t1, t0 = power2round((mv(s1.sum(0)) + s2.sum(0)) % Q); pk = pk_encode(rho, t1)
    mac = lambda k, m, body: hashlib.shake_256(seed + bytes([k]) + (m if bind else b"") + body).digest(32)
    for k in range(n):
        m1, m2 = b"one %d" % k, b"two %d" % k
        y = gauss(100000 / sqrt(3), (3, L, 256)); w1 = top(mv(y) + gauss(11314 / sqrt(3), (3, K, 256)), 7)
        if mac(k, m1, b"first") != mac(k, m2, b"first"): continue               # the second signer tests the MAC of the first
        ct1, ct2 = (challenge(message_rep(pk, m), w1) for m in (m1, m2)); c1, c2 = ntt(sample_in_ball(ct1)), ntt(sample_in_ball(ct2))
        z = y[1] + times(c2, s1[1]) + y[0] + y[2] + times(c1, s1[0] + s1[2]) - times(c2, s1[1]) + times(c1, s1[1])
        h = high_bits(mv(z) - times(c1, t1 << D)) != w1
        if abs(z).max() >= G1 - BETA or h.sum() > OMEGA: continue
        try: mldsa.MLDSA65PublicKey.from_public_bytes(pk).verify(sig_encode(ct1, z, h), m1); won += 1
        except Exception: pass
    return won

if __name__ == "__main__":
    for N, b in ((3, 6), (5, 7)):
        m, s = cut(N, b, True); show(f"{N} makers: the cuts are centred, at {N - 1}/12 where the table charges {N}/12", abs(m) < .02 and abs(12 * s - N + 1) < .1, f"mean {m:+.2f}, second moment {12 * s:.1f}/12")
        m, s = cut(N, b, False); show("control: they are not if nobody rounds down", m < -.45 and s > (N + 1) / 12, f"mean {m:+.2f}, second moment {12 * s:.1f}/12")
    for N, T, b, sy, sn, want in ((3, 2, 6, 100000, 10700, .875), (5, 3, 7, 120000, 11100, .87), (25, 13, 8, 120000, 11000, .87)):
        g, a, hm = sign_run(N, T, b, sy, sn, 20, 150); show(f"{T} of {N} sign for the stock verifier", g == 150 and abs(g / a - want) < .08, f"150 messages in {a} attempts, {hm:.0f} hints in the median")
    g, a, hm = sign_run(25, 13, 8, 120000, 11000, 20, 10, shift=False); show("control: 13 of 25 with all indices rounded down, the hints overflow", g < 3 and hm > OMEGA, f"{g} of 10 signed in {a} attempts, {hm:.0f} hints")
    for name, args in (("three parties, one piece hidden", (3, 2, 6, 10700, 60, 1 << 16)), ("five makers, three hidden", (5, 2, 7, 11100, 60, 1 << 16))):
        sl, var, info = leak(*args, "top"); show("leak of the top bits, " + name, abs(sl - 1) < .2 and abs(var - 1) < .25, f"slope {sl:.2f}, error over the Fisher bound {var:.2f}, width {info**-.5:,.0f}")
        sl, var, i2 = leak(*args[:5], 1 << 13, "open"); show("control: w open", abs(sl - 1) < .2 and i2 / info > 15, f"slope {sl:.2f}, width {i2**-.5:,.0f}, {i2/info:.0f} times the information")
    sl, var, info = leak(3, 2, 6, 900, 60, 1 << 14, "top"); show("control: narrow noise leaks more", info**-.5 < 13000 and abs(sl - 1) < .2, f"slope {sl:.2f}, width {info**-.5:,.0f}")
    for look in (True, False):
        sl, var, used, top_, res = simulate(3000.0, 60.0, 1 << 14, look)
        if look: show("the simulator, from one noisy copy", abs(sl - 1) < .15 and abs(res - 1) < .2 and abs(used - 1) < .03, f"slope {sl:.2f}, error over the Fisher bound {var:.2f}, precision used over its mean {used:.3f}, largest eigenvalue over the mean {top_:.3f}, rest of the copy {res:.2f}")
        else: show("control: a simulator that never looks", abs(sl) < .15, f"slope {sl:.2f}")
    a, b = split(True), split(False); show("three parties on two messages", a == 0, f"{a} of 40 forged when the MAC reads the message"); show("control: the MAC does not read the message", b > 25, f"{b} of 40 forged")
    print(f"{sum(checks)} of {len(checks)} checks hold"); sys.exit(0 if all(checks) else 1)
