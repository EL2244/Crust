"""Learning t0 from signatures: the number Q0 of extra signatures (Lemmas 4, 8, 10, 11 and the streaming solver).

Run: python3 ladder-t0-counts.py   (about two minutes)
Prints log2 of the least Q0 for a last term of 2^-128, 2^-192, 2^-256 in each setting. The values of chi come from ladder-t0-chi.py."""
from mpmath import mp, mpf, binomial, log, exp, loggamma, factorial, besseli, ceil, floor
from _t0_params import P, q
mp.dps = 60
JOBS = {44: [(128, "0.170")], 65: [(128, "0.354"), (192, "0.337"), (256, "0.322"), (192, "0.6"), (192, "0.99")], 87: [(128, "0.288"), (192, "0.271"), (256, "0.256")]}
def run(name):
    p = P(name); W, om, tau = p.W, p.omega, p.tau
    p0 = mpf(p.nmax) / W; o0 = p0 / (1 - p0); lone = (1 - mpf(2) / W) ** 255; l2 = lambda x: float(log(x, 2)); r2 = lambda x: float(ceil(100 * x) / 100)
    up = lambda x, k: float(ceil(x * 10 ** k) / 10 ** k); down = lambda x, k: float(floor(x * 10 ** k) / 10 ** k)
    a0 = (mpf(2 * (p.g1 - p.beta) - 1) / (2 * p.g1)) ** (256 * p.l) * (mpf((q - 1) // (2 * p.g2) * W) / q) ** p.n
    row = 512 / (W * (1 - p0)) * (1 + mpf(2) ** -10); both = log(2 * p.k)
    lnC = lambda n, r: loggamma(n + 1) - loggamma(r + 1) - loggamma(n - r + 1)
    def R(O):
        s, t = mpf(0), mpf(1)
        for i in range(om): t *= mpf(om - i) / O; s += t
        return s / (1 + s)
    hbar = lambda O: min(min(z ** -om * ((1 + z * o0) / (1 + o0)) ** (O / o0) for z in [mpf(i) / 400 for i in range(20, 400)]), 1)
    def cone(N, r, rw, cut):      # the terms rise with r while N * rw > 256, so r + 1 times the last bounds the sum
        assert N * rw > 300; return log(r + 1) + lnC(N, r) + r * log(rw) + (N - r) * log(1 - cut)
    def least(f, bits):
        lo, hi = 19.0, 45.0
        for _ in range(16):
            m = (lo + hi) / 2
            if f(mpf(2) ** m) <= -bits * log(2): hi = m
            else: lo = m
        return r2(hi)
    jobs = [(b, mpf(c)) for b, c in JOBS[name]]; BITS = (128, 192, 256)
    print("ML-DSA-%d" % name, "B", p.B, "W", W, "a0 %.5f p0 %.5f  1 + Omax/omega %.3f  1/R(Omax) %.3f  W*row %.1f" % (a0, p0, 1 + (p.n - 1) * o0 / om, 1 / R(p.n * o0), W * row))
    K = int(ceil((1 + (p.n - 1) * o0 / om) * mpf("1.02"))); plain = lambda N: both + cone(512 * N, 255, 1, 0) + (N - 255) * log(1 - mpf(1) / (2 * K * W))
    print("every H, plainest union bound, K =", K, [least(plain, b) for b in BITS])
    for L, al in ((p.Lmax, "0.99"), (p.Lmax, "0.5"), (2 ** 64, "0.5")):
        v, O = max((R(O) * (mpf(al) - L * a0 * hbar(O)), O) for O in range(60, 700, 5)); cut = (v * lone - mpf(2) ** -11) / W
        print("every H, L", L, "ans", al, "O*", O, "W*cut %.4f" % (W * cut), [least(lambda N: both + cone(N, 255, row, cut), b) for b in BITS])
    ball = binomial(256, tau) * 2 ** tau; TH = [min(binomial(256, i) * mpf(3) ** i / ball, 1) for i in range(256)]
    ell = lambda r: 1 if r == 0 else 0 if r == 1 else binomial(r, r // 2) / mpf(2) ** r
    E = {s: sum(binomial(s, r) * binomial(256 - s, tau - r) / binomial(256, tau) * ell(r) for r in range(min(s, tau) + 1)) for s in range(1, 257)}
    cx = lambda F: min(sum((j - a) * exp(-F) * F ** j / factorial(j) for j in range(a + 1, 400)) / (om - a) for a in range(om - 25, om))
    peak, F0 = min((max(cx(mpf(F)), exp(-(1 - p0) * F) * besseli(0, (1 - p0) * F)), F) for F in range(om - 22, om - 6)); den = peak + mpf(p.n) / W
    print("log2 challenges %.2f" % l2(ball), "e_s", {s: round(float(E[s]), 3) for s in (1, 2, 45, 256)}, "peak %.6f at mean %d, with the coupling %.6f" % (up(peak, 6), F0, up(den, 6)))
    def rom(N, chi):
        cap = sum(min(chi, t) for t in TH); ts = []
        for s in range(1, 257):
            om_s = max(256 * chi - min(256 * E[s], cap), 256 * (1 - E[s]) - min(256, tau * s) * (1 - chi))
            ts.append(lnC(256, s) + both + cone(N, s - 1, row, (om_s * lone / (chi + den) - mpf(2) ** -10) / W))
        m = max(ts); rom.at = ts.index(m) + 1; return m + log(sum(exp(t - m) for t in ts))
    h = (tau + 1) // 2; kl = binomial(tau, tau // 2) / mpf(2) ** tau; er = (binomial(h, h // 2) + binomial(h, h // 2 + 1)) / mpf(2) ** h
    for b, chi in jobs:
        n = least(lambda N: rom(N, chi), b); rom(mpf(2) ** n, chi); at = rom.at
        g = lone * (max(0, chi - kl) + max(0, chi - er)) / tau / (chi + den) - mpf(2) ** -14
        g = mpf(down(g, 4)); st = lambda g: r2(l2((b + 34 + l2(p.k)) * log(2) * W / g))   # fixed point costs a hundredth of g
        print("random oracles: bits", b, "chi", float(chi), "Q0", n, "worst s", at, "| last term at 10^7: %.1f, at 2^24: %.1f, at 2^25: %.1f" % tuple(rom(N, chi) / log(2) for N in (mpf(10) ** 7, mpf(2) ** 24, mpf(2) ** 25)),
              "| streaming g %.4f Q0" % g, st(g * mpf("0.99")) if g > 0 else None, "at g = 1:", st(1), "| a0 chi %.4f, log2 (1 - a0 chi)^814, ^Lmax: %.1f %.1f" % (down(a0 * chi, 4), l2((1 - a0 * chi) ** 814), l2((1 - a0 * chi) ** p.Lmax)))
    print("t0 +- X^j stays feasible (heuristic, typical key) below", [down(l2((b * log(2) + log(512 * p.k)) * W / tau), 2) for b in BITS])
    print("small discs: Kleitman %.4f, Erdos %.4f" % (up(kl, 4), up(er, 4)))
    if name == 65:
        KL = lambda x, y: x * log(x / y) + (1 - x) * log((1 - x) / (1 - y)); Q = mpf(10) ** 7
        print("at Q0 = 10^7: over 20 Q0 attempts 2^%.0f, over 2^15 rows 2^%.0f" % (-20 * Q * KL(mpf(1) / 20, mpf("0.0629")) / log(2), -Q * KL(2 ** 15 / Q, row) / log(2)))
        d = 257; rounds = d * ceil(log(512 * Q / d) / (log(2) - mpf(2 * d) / (9 * d - 1)))
        print("Clarkson: %d good rounds suffice, log2 of three times that %.1f, cut off with 2^%.0f; 9 d^2 = 2^%.1f" % (rounds, l2(3 * rounds), -3 * rounds / 18 / log(2), l2(9 * d * d)))
        lean = lambda N: log(12) + 255 * log(256 * N + 1) + (N - 255) * log(1 - mpf(1) / 25000000)
        print("the form in Lean: least Q0", [least(lean, b) for b in BITS])
    print("control, no cut: log2 of the bound %+.0f" % ((both + cone(mpf(2) ** 33, 255, row, mpf(0))) / log(2)))
for name in (44, 65, 87): run(name)
